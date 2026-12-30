import Teorema989F202

namespace Teorema989F202Verificado

open CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M

/-- Puente directo al Teorema #989 de MILO (`f2_02`). -/
theorem teorema_989_f2_02 : f2Libre 12 11 = true :=
  f2_02

/-- Motor 1: corrección universal de allRange (reflexión booleana pura). -/
theorem motor1_allRange_sound (inicio len : Nat) (p : Nat → Bool)
    (h : allRange inicio len p = true) :
    ∀ j, inicio ≤ j → j < inicio + len → p j = true := by
  induction len generalizing inicio with
  | zero => intro j h1 h2; omega
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro j h1 h2
    by_cases heq : j = inicio
    · subst heq; exact h.1
    · exact ih (inicio + 1) h.2 j (by omega) (by omega)

/-- Motor 2: cuantificación universal sobre los 11 valores j ∈ [12, 22] de Fórmula 2. -/
theorem motor2_universal_f2_02 :
    ∀ j, 12 ≤ j → j ≤ 22 → gLibre6M (83521 + 4 * j * j) = true := by
  intro j h1 h2
  exact motor1_allRange_sound 12 11 (fun k => gLibre6M (83521 + 4 * k * k)) f2_02 j h1 (by omega)

/-- Motor 3: aritmética exacta de empalme con f2_01 (1..11) y f2_03 (23..33) y 83521 = 17^4. -/
theorem motor3_empalme_y_constante_83521 :
    83521 = 17 ^ 4 ∧ 11 + 1 = 12 ∧ 12 + 11 = 23 ∧ 83521 + 4 * 12 ^ 2 = 84097 ∧ 83521 + 4 * 22 ^ 2 = 85457 := by
  decide

/-- Teorema Maestro #989. -/
theorem teorema_maestro_989 :
    f2Libre 12 11 = true ∧
    (∀ j, 12 ≤ j → j ≤ 22 → gLibre6M (83521 + 4 * j * j) = true) ∧
    (83521 = 17 ^ 4 ∧ 11 + 1 = 12 ∧ 12 + 11 = 23) :=
  ⟨teorema_989_f2_02, motor2_universal_f2_02, ⟨by decide, by decide, by decide⟩⟩

#print axioms teorema_989_f2_02
#print axioms motor1_allRange_sound
#print axioms motor2_universal_f2_02
#print axioms motor3_empalme_y_constante_83521
#print axioms teorema_maestro_989

end Teorema989F202Verificado
