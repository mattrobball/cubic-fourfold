module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section
namespace HodgeAtoms

/-- A perfect complex pairing which is rational on a spanning rational form
makes the images of a rational basis and its left dual a complex dual pair. -/
theorem bulkTRR_dual_extension
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Module.Basis ι ℚ V)
    (c : V → W) (hc : Function.Injective c)
    (hs : Submodule.span ℂ (Set.range (fun i => c (T i))) = ⊤)
    (A : V →ₗ[ℚ] Module.Dual ℚ V) (B : W ≃ₗ[ℂ] Module.Dual ℂ W)
    (hab : ∀ x y, B (c x) (c y) = (A x y : ℂ)) :
    ∃ (u : Module.Basis ι ℂ W) (v : ι → V),
      (∀ i, u i = c (T i)) ∧
      (∀ i j, A (v i) (T j) = if i = j then 1 else 0) ∧
      (∀ i, B.symm (u.coord i) = c (v i)) := by
  haveI := Module.Finite.of_basis T
  have ha : Function.Injective A := by
    intro x y h
    apply hc
    apply B.injective
    apply LinearMap.ext_on_range hs
    intro i
    rw [hab, hab, h]
  have honto : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      T.toDualEquiv.finrank_eq).mp ha
  choose v hv using fun i => honto (T.coord i)
  have hδ : ∀ i j, A (v i) (T j) = if i = j then 1 else 0 := by
    intro i j
    simp only [hv, Module.Basis.coord_apply, Module.Basis.repr_self_apply, eq_comm (a := j) (b := i)]
  have hδc : ∀ i j, B (c (v i)) (c (T j)) = if i = j then 1 else 0 := by
    intro i j
    rw [hab, hδ]
    split <;> simp
  have hli : LinearIndependent ℂ (fun i => c (T i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have h := congrArg (B (c (v i))) hg
    simpa only [map_sum, map_smul, map_zero, hδc, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h
  let u := Module.Basis.mk hli hs.ge
  have hu : ∀ i, u i = c (T i) := fun i => Module.Basis.mk_apply hli hs.ge i
  refine ⟨u, v, hu, hδ, fun i => B.injective ?_⟩
  rw [B.apply_symm_apply]
  apply u.ext
  intro j
  rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hu, hδc]
  simp only [eq_comm (a := j) (b := i)]

end HodgeAtoms
