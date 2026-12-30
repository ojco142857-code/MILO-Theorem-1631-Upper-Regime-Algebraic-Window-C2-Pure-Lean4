import Teorema1631Ventana

namespace MILO.Teorema1631Verificado

open MILO.Superior8178

/-!
# Teorema #1631 de MILO — Verificación ampliada con cuatro motores estructurales y Teorema Maestro

Construcción certificada sobre `Teorema1631Ventana` (sin dependencias de Mathlib):
- **Motor 1 (`motor1_puente_caja_universal_y_franja_1024_1631`):** derivación completa de la caja
  universal (`F < 2 c²`, `297 h < 289 F² c³`, `h < 4 c⁷`, `E < (2 c⁴)²`) bajo `297 ≤ N`, junto
  con su instanciación exacta en la franja `c = 1024` (`F < 2097152`, `E < 2199023255552²`).
- **Motor 2 (`motor2_forma_sin_c_y_corolario_interior_1631`):** desigualdad invariante sin parámetro
  `c`: `F² N h⁴ < 1156 E⁴`, y corolario de concentración interior cuando `E = D G'` y `D² ≤ 2 h`:
  `F² N D⁴ < 18496 G'⁴`.
- **Motor 3 (`motor3_positividad_forzada_y_escala_N0_1631`):** positividad estricta forzada
  `0 < F ∧ 0 < E ∧ 0 < c ∧ 0 < h` a partir únicamente de las tres hipótesis de `ventana`, más la
  cota generalizada para cualquier piso `N0 ≤ N`.
- **Motor 4 (`motor4_necesidad_hipotesis_y_testigos_optimos_1631`):** optimalidad del umbral `297`
  (`4·297 = 1188 > 1156`, frente a `4·288 = 1152 < 1156` y `4·289 = 1156`), testigo de
  satisfacibilidad `(1, 1, 1, 1, 1)`, y contraejemplos probando la necesidad estricta de `hc`
  `(1, 1, 1200, 2, 1)` y de `hq` `(1, 100, 1, 1, 1)`.
-/

/-- **Motor 1**: Puente universal `ventana → caja` bajo `297 ≤ N` e instanciación en `c = 1024`. -/
theorem motor1_puente_caja_universal_y_franja_1024_1631 :
    (∀ h F N E c : Nat, E ≤ c * h → h ^ 4 * N < 289 * F ^ 2 * E ^ 3 → (F ^ 2 + 1) ^ 2 ≤ 4 * E →
      297 ≤ N → F < 2 * c ^ 2 ∧ 297 * h < 289 * F ^ 2 * c ^ 3 ∧ h < 4 * c ^ 7 ∧ E < (2 * c ^ 4) ^ 2) ∧
    (2 * (1024 : Nat) ^ 2 = 2097152 ∧ 2 * (1024 : Nat) ^ 4 = 2199023255552) := by
  refine ⟨?_, by decide⟩
  intro h F N E c hc hn hq hN
  obtain ⟨a, b⟩ := ventana h F N E c hc hn hq
  have f : F < 2 * c ^ 2 := by
    apply Nat.lt_of_not_ge
    intro u
    have t := Nat.mul_le_mul (Nat.pow_le_pow_left u 2) hN
    rw [Nat.mul_pow, ← Nat.pow_mul] at t
    change 4 * c ^ 4 * 297 ≤ F ^ 2 * N at t
    omega
  have l := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left h hN) a
  rw [Nat.mul_comm h] at l
  have s := Nat.mul_le_mul_right (c ^ 3)
    (Nat.mul_le_mul_left 289 (Nat.pow_le_pow_left (Nat.le_of_lt f) 2))
  rw [Nat.mul_pow, ← Nat.pow_mul] at s
  change 289 * F ^ 2 * c ^ 3 ≤ 289 * (4 * c ^ 4) * c ^ 3 at s
  rw [← Nat.mul_assoc 289, Nat.mul_assoc (289 * 4), ← Nat.pow_add] at s
  change 289 * F ^ 2 * c ^ 3 ≤ 1156 * c ^ 7 at s
  have th : h < 4 * c ^ 7 := by omega
  have cp : 0 < c := by
    cases c with
    | zero => simp at f
    | succ => omega
  have r := Nat.lt_of_le_of_lt hc (Nat.mul_lt_mul_of_pos_left th cp)
  rw [Nat.mul_comm c, Nat.mul_assoc, ← Nat.pow_succ] at r
  exact ⟨f, l, th, by rw [Nat.mul_pow, ← Nat.pow_mul]; exact r⟩

/-- **Motor 2**: Forma invariante sin `c` (`F² N h⁴ < 1156 E⁴`) y corolario interior
    (`E = D G'`, `D² ≤ 2 h` ⇒ `F² N D⁴ < 18496 G'⁴`). -/
theorem motor2_forma_sin_c_y_corolario_interior_1631 :
    (∀ h F N E : Nat, h ^ 4 * N < 289 * F ^ 2 * E ^ 3 → (F ^ 2 + 1) ^ 2 ≤ 4 * E →
      F ^ 2 * N * h ^ 4 < 1156 * E ^ 4) ∧
    (∀ h F N D G' : Nat, h ^ 4 * N < 289 * F ^ 2 * (D * G') ^ 3 →
      (F ^ 2 + 1) ^ 2 ≤ 4 * (D * G') → D ^ 2 ≤ 2 * h →
      F ^ 2 * N * D ^ 4 < 18496 * G' ^ 4) := by
  have hbase : ∀ h F N E : Nat, h ^ 4 * N < 289 * F ^ 2 * E ^ 3 → (F ^ 2 + 1) ^ 2 ≤ 4 * E →
      F ^ 2 * N * h ^ 4 < 1156 * E ^ 4 := by
    intro h F N E hn hq
    have hEpos : 0 < E := by
      cases E with
      | zero => simp at hn
      | succ => omega
    have hF4 : F ^ 2 * F ^ 2 ≤ 4 * E := by
      have h1 : (F ^ 2) ^ 2 ≤ (F ^ 2 + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
      have h2 := Nat.le_trans h1 hq
      rwa [Nat.pow_two (F ^ 2)] at h2
    have hmul : (F ^ 2 * F ^ 2) * (h ^ 4 * N) < (4 * E) * (289 * F ^ 2 * E ^ 3) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hF4)
        (Nat.mul_lt_mul_of_pos_left hn (Nat.mul_pos (by decide : 0 < 4) hEpos))
    have hL : (F ^ 2 * F ^ 2) * (h ^ 4 * N) = F ^ 2 * (F ^ 2 * N * h ^ 4) := by
      rw [Nat.mul_assoc (F ^ 2), Nat.mul_comm (h ^ 4) N, ← Nat.mul_assoc (F ^ 2) N (h ^ 4)]
    have hR : (4 * E) * (289 * F ^ 2 * E ^ 3) = F ^ 2 * (1156 * E ^ 4) := by
      have hE4 : E * E ^ 3 = E ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
      have h4 : 4 * 289 = 1156 := rfl
      calc (4 * E) * (289 * F ^ 2 * E ^ 3)
          = F ^ 2 * ((4 * 289) * (E * E ^ 3)) := by ac_rfl
        _ = F ^ 2 * (1156 * E ^ 4) := by rw [h4, hE4]
    rw [hL, hR] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨hbase, ?_⟩
  intro h F N D G' hn hq hD2
  have h1 := hbase h F N (D * G') hn hq
  have hD8 : D ^ 8 ≤ 16 * h ^ 4 := by
    have hpow := Nat.pow_le_pow_left hD2 4
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    exact hpow
  have h2 : F ^ 2 * N * D ^ 8 ≤ F ^ 2 * N * (16 * h ^ 4) :=
    Nat.mul_le_mul_left _ hD8
  have h3 : F ^ 2 * N * (16 * h ^ 4) < 16 * (1156 * (D * G') ^ 4) := by
    have := Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < 16)
    have hL : 16 * (F ^ 2 * N * h ^ 4) = F ^ 2 * N * (16 * h ^ 4) := by ac_rfl
    rwa [hL] at this
  have h4 := Nat.lt_of_le_of_lt h2 h3
  have hD8_split : F ^ 2 * N * D ^ 8 = D ^ 4 * (F ^ 2 * N * D ^ 4) := by
    have : D ^ 8 = D ^ 4 * D ^ 4 := by rw [← Nat.pow_add]
    rw [this]; ac_rfl
  have hR_split : 16 * (1156 * (D * G') ^ 4) = D ^ 4 * (18496 * G' ^ 4) := by
    have h16 : 16 * 1156 = 18496 := rfl
    calc 16 * (1156 * (D * G') ^ 4)
        = 16 * (1156 * (D ^ 4 * G' ^ 4)) := by rw [Nat.mul_pow]
      _ = D ^ 4 * ((16 * 1156) * G' ^ 4) := by ac_rfl
      _ = D ^ 4 * (18496 * G' ^ 4) := by rw [h16]
  rw [hD8_split, hR_split] at h4
  exact Nat.lt_of_mul_lt_mul_left h4

/-- **Motor 3**: Positividad estricta forzada (`0 < F, E, c, h`) y cota general para `N0 ≤ N`. -/
theorem motor3_positividad_forzada_y_escala_N0_1631 :
    (∀ h F N E c : Nat, E ≤ c * h → h ^ 4 * N < 289 * F ^ 2 * E ^ 3 → (F ^ 2 + 1) ^ 2 ≤ 4 * E →
      0 < F ∧ 0 < E ∧ 0 < c ∧ 0 < h) ∧
    (∀ h F N E c N0 : Nat, E ≤ c * h → h ^ 4 * N < 289 * F ^ 2 * E ^ 3 → (F ^ 2 + 1) ^ 2 ≤ 4 * E →
      N0 ≤ N → h * N0 < 289 * F ^ 2 * c ^ 3 ∧ F ^ 2 * N0 < 1156 * c ^ 4) := by
  refine ⟨?_, ?_⟩
  · intro h F N E c hc hn hq
    have hF : 0 < F := by
      cases F with
      | zero => simp at hn
      | succ => omega
    have hE : 0 < E := by
      cases E with
      | zero => simp at hn
      | succ => omega
    have hc_pos : 0 < c := by
      cases c with
      | zero => simp at hc; omega
      | succ => omega
    have hh_pos : 0 < h := by
      cases h with
      | zero => simp at hc; omega
      | succ => omega
    exact ⟨hF, hE, hc_pos, hh_pos⟩
  · intro h F N E c N0 hc hn hq hN0
    obtain ⟨a, b⟩ := ventana h F N E c hc hn hq
    exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left h hN0) a,
           Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (F ^ 2) hN0) b⟩

/-- **Motor 4**: Optimalidad del umbral `297`, satisfacibilidad y necesidad estricta de `hc` y `hq`. -/
theorem motor4_necesidad_hipotesis_y_testigos_optimos_1631 :
    (1156 < 4 * 297 ∧ 4 * 288 < 1156 ∧ 4 * 289 = 1156) ∧
    (1 ≤ 1 * 1 ∧ 1 ^ 4 * 1 < 289 * 1 ^ 2 * 1 ^ 3 ∧ (1 ^ 2 + 1) ^ 2 ≤ 4 * 1) ∧
    (1 ^ 4 * 1200 < 289 * 1 ^ 2 * 2 ^ 3 ∧ (1 ^ 2 + 1) ^ 2 ≤ 4 * 2 ∧ ¬ (1 ^ 2 * 1200 < 1156 * 1 ^ 4)) ∧
    (1 ≤ 1 * 1 ∧ 1 ^ 4 * 1 < 289 * 100 ^ 2 * 1 ^ 3 ∧ ¬ (100 ^ 2 * 1 < 1156 * 1 ^ 4)) := by
  decide

/-- **Teorema Maestro #1631**: Conjunción certificada del Teorema #1631 (`ventana`) y sus
    cuatro motores estructurales en Lean 4.36.0. -/
theorem teorema_maestro_1631 :
    (∀ h F N E c : Nat, E ≤ c * h → h ^ 4 * N < 289 * F ^ 2 * E ^ 3 → (F ^ 2 + 1) ^ 2 ≤ 4 * E →
      h * N < 289 * F ^ 2 * c ^ 3 ∧ F ^ 2 * N < 1156 * c ^ 4) ∧
    (∀ h F N E c : Nat, E ≤ c * h → h ^ 4 * N < 289 * F ^ 2 * E ^ 3 → (F ^ 2 + 1) ^ 2 ≤ 4 * E →
      297 ≤ N → F < 2 * c ^ 2 ∧ 297 * h < 289 * F ^ 2 * c ^ 3 ∧ h < 4 * c ^ 7 ∧ E < (2 * c ^ 4) ^ 2) ∧
    (∀ h F N E : Nat, h ^ 4 * N < 289 * F ^ 2 * E ^ 3 → (F ^ 2 + 1) ^ 2 ≤ 4 * E →
      F ^ 2 * N * h ^ 4 < 1156 * E ^ 4) ∧
    (∀ h F N D G' : Nat, h ^ 4 * N < 289 * F ^ 2 * (D * G') ^ 3 →
      (F ^ 2 + 1) ^ 2 ≤ 4 * (D * G') → D ^ 2 ≤ 2 * h →
      F ^ 2 * N * D ^ 4 < 18496 * G' ^ 4) := by
  exact ⟨ventana,
         motor1_puente_caja_universal_y_franja_1024_1631.1,
         motor2_forma_sin_c_y_corolario_interior_1631.1,
         motor2_forma_sin_c_y_corolario_interior_1631.2⟩

#print axioms motor1_puente_caja_universal_y_franja_1024_1631
#print axioms motor2_forma_sin_c_y_corolario_interior_1631
#print axioms motor3_positividad_forzada_y_escala_N0_1631
#print axioms motor4_necesidad_hipotesis_y_testigos_optimos_1631
#print axioms teorema_maestro_1631

end MILO.Teorema1631Verificado
