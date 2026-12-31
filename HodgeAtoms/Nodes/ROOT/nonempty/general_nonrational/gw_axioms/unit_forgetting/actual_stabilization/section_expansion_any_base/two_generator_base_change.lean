module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

public section



namespace HodgeAtoms.Stack

universe u

open TensorProduct

/-- Specializing a two-generator presentation where all coefficients of
the relations vanish gives the free module on the two generators. -/
theorem twoGenerator_baseChange_of_relations_zero {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (P : Submodule R (Fin 2 → R))
    (h : ∀ v ∈ P, ∀ i, algebraMap R B (v i) = 0) :
    Nonempty ((B ⊗[R] ((Fin 2 → R) ⧸ P)) ≃ₗ[B] B × B) := by
  let a (i : Fin 2) : (Fin 2 → R) →ₗ[R] B :=
    (Algebra.linearMap R B).comp (LinearMap.proj (φ := fun _ : Fin 2 => R) i)
  let d := (a 0).prod (a 1)
  have hd : P ≤ LinearMap.ker d := fun v hv =>
    LinearMap.mem_ker.mpr (Prod.ext (h v hv 0) (h v hv 1))
  let f := LinearMap.liftBaseChange B (P.liftQ d hd)
  let u : Fin 2 → R := ![1,0]
  let v : Fin 2 → R := ![0,1]
  let g := (LinearMap.toSpanSingleton B _ ((1 : B) ⊗ₜ[R] P.mkQ u)).coprod
    (LinearMap.toSpanSingleton B _ ((1 : B) ⊗ₜ[R] P.mkQ v))
  have hf (b : B) (w : Fin 2 → R) : f (b ⊗ₜ[R] P.mkQ w) =
      (b * algebraMap R B (w 0), b * algebraMap R B (w 1)) := by
    unfold f
    rw [LinearMap.liftBaseChange_tmul]
    rfl
  have hg (x y : B) : g (x,y) = x ⊗ₜ[R] P.mkQ u + y ⊗ₜ[R] P.mkQ v := by
    change x • ((1 : B) ⊗ₜ[R] P.mkQ u) + y • ((1 : B) ⊗ₜ[R] P.mkQ v) = _
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, mul_one]
  have hl : Function.LeftInverse g f := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b z =>
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective P z
      change g (f (b ⊗ₜ[R] P.mkQ w)) = _
      rw [hf, hg]
      have hw : w 0 • u + w 1 • v = w := by
        funext i
        fin_cases i <;> simp [u, v]
      have hb (r : R) : b * algebraMap R B r = r • b := (mul_comm _ _).trans
        (Algebra.smul_def r b).symm
      rw [hb, hb, TensorProduct.smul_tmul, TensorProduct.smul_tmul,
        ← map_smul, ← map_smul, ← TensorProduct.tmul_add, ← map_add, hw]
      rfl
  have hr : Function.RightInverse g f := by
    rintro ⟨x,y⟩
    rw [hg, map_add, hf, hf]
    simp [u, v]
  exact ⟨LinearEquiv.ofBijective f ⟨hl.injective, hr.surjective⟩⟩

end HodgeAtoms.Stack
