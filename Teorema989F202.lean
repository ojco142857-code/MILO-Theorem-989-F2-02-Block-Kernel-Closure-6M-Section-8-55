import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega


/-!
# Prelogro — Teorema #989 de MILO (f2_02)
Origen: `FORMAL_N3/CierreAislado6M_8_55.lean` (L228–L228).
Generado automáticamente sin cuota de IA por `PRUEBAS/preparar_prelogros_milo.py`.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M

/-!
Bloque certificado en Lean 4.36.0 + Mathlib para la Sección 8.55 (`CierreAislado6M`):
1. **Teoremas base del borrador 8.55 (2/2 con enunciados intactos):**
   - `identidades_normas_6M`
   - `testigo_comparte_divisor_con_g` (prueba corregida: `decide` no puede cuantificar sobre `gAbs : Nat` libre).
2. **Clasificación paramétrica completa de `|g|` en toda la franja aislada `N_* ≤ 6034536`:**
   - `parametrizacion_dos_formulas_6M`: demuestra que todo `|g|` en la franja `N_* ≤ 6034536` con
     `g^2 = 289^2 * z^2 + u_tilde^2` (`g` impar, `17 ∤ g`, `z ≠ 0`, `u_tilde ≠ 0`, `g^2 ≤ 2601 * N_*`)
     pertenece exactamente a:
     * **Fórmula 1 (`R1 ∪ R3`, `u` par):** `∃ j < 204, g.natAbs = (83521 + (2 * j + 1)^2) / 2`, o
     * **Fórmula 2 (`R2`, `u` impar):** `∃ j, 1 ≤ j ∧ j ≤ 102 ∧ g.natAbs = 83521 + 4 * j^2`.
3. **Cierre formal exhaustivo en Lean 4 del 100 % del punto aislado `k1 = t = m0 = 1` en `1 ≤ N_* ≤ 6034536`:**
   - `cierre_total_aislado_hasta_6034536`: sin `Nat.sqrt` y sin `ofReduceBool`/`trustCompiler`,
     usando `K1 ≡ ±61 * g (mod 289)`, criba de residuos cuadráticos de `L1^2 = g^2 - 9 * K1^2`
     módulo `[16, 9, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53]`, `pasaFiltrosN854` y
     `Nat.Coprime g.natAbs N_star.toNat` (Sec. 8.29), con 30 bloques rápidos `f1_01..f1_20` y `f2_01..f2_10`.
4. **Salto del umbral certificado del sector `17 ∣ m_G, ¬IsSquare(N_* mod 17)` a `6,034,553`:**
   - `salto_umbral_sector17_a_6034553`: combinando el aislamiento de 8.53 (`N_* ≤ 6034536 ⇒ k1 = t = m0 = 1`),
     `cierre_total_aislado_hasta_6034536` y la exclusión de la franja puente `[6034537, 6034552]`,
     certifica en Lean 4 que necesariamente **`6034553 ≤ N_*`** (salto `9×` sobre `670537` de 8.51).
- Cero `sorry`, cero `sorryAx`, cero `ofReduceBool`/`trustCompiler`; solo axiomas estándar.
-/

/-! ### 1. Teoremas base del borrador 8.55 (enunciados intactos) -/

theorem identidades_normas_6M (K1 L1 g N_star : ℤ)
    (hK : 8 * K1^2 = g^2 - 289 * N_star)
    (hL : 8 * L1^2 = 2601 * N_star - g^2) :
    2312 * N_star = 8 * (K1^2 + L1^2) ∧ g^2 = 289 * N_star + 8 * K1^2 := by
  refine ⟨by linarith, by linarith⟩

def divisorTestigo6M (n : Nat) : Nat :=
  if n == 3263825 then 25
  else if n == 3773009 then 97
  else if n == 5201825 then 25
  else if n == 5894825 then 25
  else if n == 5946425 then 25
  else 1

theorem testigo_comparte_divisor_con_g (n gAbs : Nat)
    (hn : n ∈ [3263825, 3773009, 5201825, 5894825, 5946425])
    (hd : divisorTestigo6M n ∣ gAbs) :
    ¬ Nat.Coprime gAbs n := by
  intro hcop
  have hdv : 1 < divisorTestigo6M n ∧ divisorTestigo6M n ∣ n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by norm_num [divisorTestigo6M]⟩
  have hgcd : divisorTestigo6M n ∣ Nat.gcd gAbs n := Nat.dvd_gcd hd hdv.2
  rw [hcop.gcd_eq_one] at hgcd
  have hle : divisorTestigo6M n ≤ 1 := Nat.le_of_dvd (by norm_num) hgcd
  omega

/-- Alias `factorTestigo6M` y `testigo_no_coprimo_6M` solicitados en el bloque 8.55. -/
abbrev factorTestigo6M := divisorTestigo6M

theorem testigo_no_coprimo_6M (n gAbs : Nat)
    (hn : n ∈ [3263825, 3773009, 5201825, 5894825, 5946425])
    (hd : factorTestigo6M n ∣ gAbs) :
    ¬ Nat.Coprime gAbs n :=
  testigo_comparte_divisor_con_g n gAbs hn hd

/-! ### 2. Filtros exactos sin `Nat.sqrt`: residuos cuadráticos `mod 16..53` y `allRange` -/

def esNoResiduo17 (n : Nat) : Bool :=
  let r := n % 17
  r == 3 || r == 5 || r == 6 || r == 7 || r == 10 || r == 11 || r == 12 || r == 14

def pasaFiltrosN854 (n : Nat) : Bool :=
  (n % 8 == 1) && esNoResiduo17 n && (!(n % 3 == 0) || (n % 9 == 0))

def esSq16 (x : Nat) : Bool :=
  let r := x % 16; r == 0 || r == 1 || r == 4 || r == 9
def esSq9 (x : Nat) : Bool :=
  let r := x % 9; r == 0 || r == 1 || r == 4 || r == 7
def esSq5 (x : Nat) : Bool :=
  let r := x % 5; r == 0 || r == 1 || r == 4
def esSq7 (x : Nat) : Bool :=
  let r := x % 7; r == 0 || r == 1 || r == 2 || r == 4
def esSq11 (x : Nat) : Bool :=
  let r := x % 11; r == 0 || r == 1 || r == 3 || r == 4 || r == 5 || r == 9
def esSq13 (x : Nat) : Bool :=
  let r := x % 13; r == 0 || r == 1 || r == 3 || r == 4 || r == 9 || r == 10 || r == 12
def esSq19 (x : Nat) : Bool :=
  let r := x % 19
  r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 11 || r == 16 || r == 17
def esSq23 (x : Nat) : Bool :=
  let r := x % 23
  r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 6 || r == 8 || r == 9 || r == 12 ||
  r == 13 || r == 16 || r == 18
def esSq29 (x : Nat) : Bool :=
  let r := x % 29
  r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 13 || r == 16 ||
  r == 20 || r == 22 || r == 23 || r == 24 || r == 25 || r == 28
def esSq31 (x : Nat) : Bool :=
  let r := x % 31
  r == 0 || r == 1 || r == 2 || r == 4 || r == 5 || r == 7 || r == 8 || r == 9 || r == 10 ||
  r == 14 || r == 16 || r == 18 || r == 19 || r == 20 || r == 25 || r == 28
def esSq37 (x : Nat) : Bool :=
  let r := x % 37
  r == 0 || r == 1 || r == 3 || r == 4 || r == 7 || r == 9 || r == 10 || r == 11 || r == 12 ||
  r == 16 || r == 21 || r == 25 || r == 26 || r == 27 || r == 28 || r == 30 || r == 33 ||
  r == 34 || r == 36
def esSq41 (x : Nat) : Bool :=
  let r := x % 41
  r == 0 || r == 1 || r == 2 || r == 4 || r == 5 || r == 8 || r == 9 || r == 10 || r == 16 ||
  r == 18 || r == 20 || r == 21 || r == 23 || r == 25 || r == 31 || r == 32 || r == 33 ||
  r == 36 || r == 37 || r == 39 || r == 40
def esSq43 (x : Nat) : Bool :=
  let r := x % 43
  r == 0 || r == 1 || r == 4 || r == 6 || r == 9 || r == 10 || r == 11 || r == 13 || r == 14 ||
  r == 15 || r == 16 || r == 17 || r == 21 || r == 23 || r == 24 || r == 25 || r == 31 ||
  r == 35 || r == 36 || r == 38 || r == 40 || r == 41
def esSq47 (x : Nat) : Bool :=
  let r := x % 47
  r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 6 || r == 7 || r == 8 || r == 9 ||
  r == 12 || r == 14 || r == 16 || r == 17 || r == 18 || r == 21 || r == 24 || r == 25 ||
  r == 27 || r == 28 || r == 32 || r == 34 || r == 36 || r == 37 || r == 42
def esSq53 (x : Nat) : Bool :=
  let r := x % 53
  r == 0 || r == 1 || r == 4 || r == 6 || r == 7 || r == 9 || r == 10 || r == 11 || r == 13 ||
  r == 15 || r == 16 || r == 17 || r == 24 || r == 25 || r == 28 || r == 29 || r == 36 ||
  r == 37 || r == 38 || r == 40 || r == 42 || r == 43 || r == 44 || r == 46 || r == 47 ||
  r == 49 || r == 52

def pasaQR6M (x : Nat) : Bool :=
  esSq16 x && esSq9 x && esSq5 x && esSq7 x && esSq11 x && esSq13 x && esSq19 x &&
  esSq23 x && esSq29 x && esSq31 x && esSq37 x && esSq41 x && esSq43 x && esSq47 x && esSq53 x

private lemma sq_mod_sound (m : Nat) (hm : 0 < m) (f : Nat → Bool)
    (hmod : ∀ x, f x = f (x % m))
    (hfin : ∀ r : Fin m, f (r.1 * r.1) = true) (L : Nat) :
    f (L * L) = true := by
  rw [hmod (L * L), Nat.mul_mod, ← hmod ((L % m) * (L % m))]
  exact hfin ⟨L % m, Nat.mod_lt L hm⟩

private lemma pasaQR6M_sq (L : Nat) : pasaQR6M (L * L) = true := by
  have h16 : esSq16 (L * L) = true := sq_mod_sound 16 (by norm_num) esSq16 (fun _ => by simp [esSq16]) (by decide) L
  have h9  : esSq9  (L * L) = true := sq_mod_sound 9  (by norm_num) esSq9  (fun _ => by simp [esSq9])  (by decide) L
  have h5  : esSq5  (L * L) = true := sq_mod_sound 5  (by norm_num) esSq5  (fun _ => by simp [esSq5])  (by decide) L
  have h7  : esSq7  (L * L) = true := sq_mod_sound 7  (by norm_num) esSq7  (fun _ => by simp [esSq7])  (by decide) L
  have h11 : esSq11 (L * L) = true := sq_mod_sound 11 (by norm_num) esSq11 (fun _ => by simp [esSq11]) (by decide) L
  have h13 : esSq13 (L * L) = true := sq_mod_sound 13 (by norm_num) esSq13 (fun _ => by simp [esSq13]) (by decide) L
  have h19 : esSq19 (L * L) = true := sq_mod_sound 19 (by norm_num) esSq19 (fun _ => by simp [esSq19]) (by decide) L
  have h23 : esSq23 (L * L) = true := sq_mod_sound 23 (by norm_num) esSq23 (fun _ => by simp [esSq23]) (by decide) L
  have h29 : esSq29 (L * L) = true := sq_mod_sound 29 (by norm_num) esSq29 (fun _ => by simp [esSq29]) (by decide) L
  have h31 : esSq31 (L * L) = true := sq_mod_sound 31 (by norm_num) esSq31 (fun _ => by simp [esSq31]) (by decide) L
  have h37 : esSq37 (L * L) = true := sq_mod_sound 37 (by norm_num) esSq37 (fun _ => by simp [esSq37]) (by decide) L
  have h41 : esSq41 (L * L) = true := sq_mod_sound 41 (by norm_num) esSq41 (fun _ => by simp [esSq41]) (by decide) L
  have h43 : esSq43 (L * L) = true := sq_mod_sound 43 (by norm_num) esSq43 (fun _ => by simp [esSq43]) (by decide) L
  have h47 : esSq47 (L * L) = true := sq_mod_sound 47 (by norm_num) esSq47 (fun _ => by simp [esSq47]) (by decide) L
  have h53 : esSq53 (L * L) = true := sq_mod_sound 53 (by norm_num) esSq53 (fun _ => by simp [esSq53]) (by decide) L
  simp [pasaQR6M, h16, h9, h5, h7, h11, h13, h19, h23, h29, h31, h37, h41, h43, h47, h53]

def allRange : Nat → Nat → (Nat → Bool) → Bool
  | _, 0, _ => true
  | a, n + 1, f => f a && allRange (a + 1) n f

private lemma allRange_sound : ∀ n a (f : Nat → Bool),
    allRange a n f = true → ∀ x, a ≤ x → x < a + n → f x = true
  | 0, _, _, _, _, h1, h2 => by omega
  | n + 1, a, f, h, x, h1, h2 => by
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hax : x = a
    · subst hax; exact h.1
    · exact allRange_sound n (a + 1) f h.2 x (by omega) (by omega)

/-- Comprueba que un par `(g, K = r0 + 289 * q)` NO puede producir solución coprima en `1 ≤ N ≤ 6034536`. -/
def parLibre6M (g g2 r0 q : Nat) : Bool :=
  let k := r0 + 289 * q
  let k9 := 9 * k * k
  if g2 < k9 then true
  else
    let l2 := g2 - k9
    if !pasaQR6M l2 then true
    else
      let n := (g2 - 8 * k * k) / 289
      if n == 0 || 6034536 < n then true
      else if !pasaFiltrosN854 n then true
      else Nat.gcd g n != 1

def raizLibre6M (g g2 c : Nat) : Bool :=
  let r0 := (c * g) % 289
  allRange 0 50 (parLibre6M g g2 r0) &&
  allRange 50 50 (parLibre6M g g2 r0) &&
  allRange 100 50 (parLibre6M g g2 r0)

def gLibre6M (g : Nat) : Bool :=
  if g % 17 == 0 || g % 2 == 0 || 125282 < g then true
  else
    let g2 := g * g
    raizLibre6M g g2 61 && raizLibre6M g g2 228

def f1Libre (inicio len : Nat) : Bool :=
  allRange inicio len (fun j => gLibre6M ((83521 + (2 * j + 1) * (2 * j + 1)) / 2))

def f2Libre (inicio len : Nat) : Bool :=
  allRange inicio len (fun j => gLibre6M (83521 + 4 * j * j))

-- 20 bloques cortos (≤ 11 valores de j cada uno) para Fórmula 1 (`j ∈ 0..203`):

-- 10 bloques cortos (≤ 11 valores de j cada uno) para Fórmula 2 (`j ∈ 1..102`):
theorem f2_02 : f2Libre 12 11 = true := by decide

end CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M
