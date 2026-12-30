import Lean.Elab.Tactic.Omega

namespace MILO.Superior8178

/-!
# Teorema #1631 de MILO (`ventana`)

Extracto autocontenido de `FORMAL_N3/Superior_8_178.lean` (Sección 8.178, líneas 4–22).

Bajo el acoplamiento del régimen superior en `c = 2` (`E ≤ c * h`, `h^4 * N < 289 * F^2 * E^3`
y `(F^2 + 1)^2 ≤ 4 * E`), demuestra las dos cotas simultáneas de ventana:
`h * N < 289 * F^2 * c^3` y `F^2 * N < 1156 * c^4`.
-/

theorem ventana (h F N E c : Nat) (hc : E ≤ c*h)
    (hn : h^4*N < 289*F^2*E^3) (hq : (F^2+1)^2 ≤ 4*E) :
    h*N < 289*F^2*c^3 ∧ F^2*N < 1156*c^4 := by
  have a := Nat.lt_of_lt_of_le hn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 3))
  rw [Nat.mul_pow, Nat.pow_succ h 3, Nat.mul_assoc (h^3) h N,
      ← Nat.mul_assoc (289*F^2), Nat.mul_comm _ (h^3)] at a
  have b : h*N < 289*F^2*c^3 := Nat.lt_of_mul_lt_mul_left a
  have q := Nat.mul_le_mul_right N (Nat.le_trans (Nat.pow_le_pow_left
    (Nat.le_succ (F^2)) 2) (Nat.le_trans hq (Nat.mul_le_mul_left 4 hc)))
  rw [Nat.pow_two (F^2), Nat.mul_assoc, ← Nat.mul_assoc 4, Nat.mul_assoc (4*c)] at q
  have cp : 0<c := by
    cases c with
    | zero => simp at b
    | succ => omega
  have t := Nat.lt_of_le_of_lt q (Nat.mul_lt_mul_of_pos_left b (Nat.mul_pos (by decide : 0<4) cp))
  rw [Nat.mul_comm 289, Nat.mul_assoc (F^2), Nat.mul_left_comm (4*c),
      Nat.mul_assoc 4 c, Nat.mul_left_comm c 289,
      ← Nat.mul_assoc 4 289, Nat.mul_comm c, ← Nat.pow_succ] at t
  exact ⟨b, Nat.lt_of_mul_lt_mul_left t⟩

#print axioms ventana

end MILO.Superior8178
