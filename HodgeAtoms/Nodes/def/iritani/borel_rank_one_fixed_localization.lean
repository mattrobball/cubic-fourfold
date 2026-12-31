module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.kernel_torsion
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.cokernel_torsion

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

open TensorProduct

private theorem lTensor_bijective_of_torsion {A : Type} [CommRing A] (S : Submonoid A)
    {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (f : M' →ₗ[A] M) (a : A) (ha : a ∈ S) (N : ℕ)
    (hk : ∀ x, f x = 0 → a ^ N • x = 0) (hc : ∀ y, ∃ x, f x = a ^ N • y) :
    Function.Bijective (LinearMap.lTensor (Localization S) f) := by
  set L := Localization S
  have hu : IsUnit (algebraMap A L (a ^ N)) :=
    IsLocalization.map_units L ⟨a ^ N, pow_mem ha N⟩
  obtain ⟨u, hu'⟩ := hu
  have key : ∀ {P : Type} [AddCommGroup P] [Module A P] (l : L) (m : P),
      l ⊗ₜ[A] (a ^ N • m) = (l * algebraMap A L (a ^ N)) ⊗ₜ[A] m := by
    intro P _ _ l m
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
  have hinv : ∀ l : L, l * ↑u⁻¹ * algebraMap A L (a ^ N) = l := fun l => by
    rw [← hu', mul_assoc, Units.inv_mul, mul_one]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have hex := Module.Flat.lTensor_exact L (LinearMap.exact_subtype_ker_map f)
    obtain ⟨w, rfl⟩ := (hex z).1 hz
    have hw : ∀ w' : L ⊗[A] (LinearMap.ker f), w' = 0 := fun w' => by
      induction w' using TensorProduct.inductionOn with
      | tmul l k =>
        have hk0 : a ^ N • k = 0 := Subtype.ext (hk k.1 k.2)
        rw [← hinv l, ← key, hk0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [hw w, map_zero]
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul l y =>
      obtain ⟨x, hx⟩ := hc y
      refine ⟨(l * ↑u⁻¹) ⊗ₜ x, ?_⟩
      rw [LinearMap.lTensor_tmul, hx, key, hinv]
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩

private theorem algebraMap_X_true_borelLoop (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (R : Type) [CommRing R] :
    algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Z R) (MvPolynomial.X true) =
      Polynomial.C (borelLambda Z R) := by
  change (borelLoopParamCenterHom Z ⟨borelLambda Z R,
    Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Z R x).symm)⟩
      (MvPolynomial.X true)).1 = _
  rw [borelLoopParamCenterHom_X_true]

private theorem X_true_pow_smul_borelLoop (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (R : Type) [CommRing R] (N : ℕ) (p : BorelLoopCohomologyRing Z R) :
    (MvPolynomial.X true : MvPolynomial Bool R) ^ N • p =
      Polynomial.C (borelLambda Z R ^ N) * p := by
  rw [Algebra.smul_def, map_pow, algebraMap_X_true_borelLoop, Polynomial.C_pow]


/-- Localization for the rank-one Borel cohomology of a smooth proper complex scheme. -/
@[blueprint "borel_rank_one_fixed_localization"]
theorem borelRankOneFixedLocalization
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] [IsProper Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y)
    (K : Type) [Field K] [CharZero K]
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (i : C(F, ComplexPoint Y)) :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
    ∀ (hi : ∀ (t : ℂˣ) (x : F), i (t • x) = t • i x)
    (hemb : Topology.IsEmbedding i)
    (hfixed : Set.range i = MulAction.fixedPoints ℂˣ (ComplexPoint Y)),
      Function.Bijective (localizedBorelPullback (R := K) i hi) := by
  let := a
  let : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  let : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  intro hi hemb hfixed
  obtain ⟨N1, h1⟩ := borelRankOneFixedLocalization_kernel_torsion Y a K F i hi hemb hfixed
  obtain ⟨N2, h2⟩ := borelRankOneFixedLocalization_cokernel_torsion Y a K F i hi hemb hfixed
  have hmem : (MvPolynomial.X true : MvPolynomial Bool K) ∈
      Submonoid.closure {p : MvPolynomial Bool K | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} :=
    Submonoid.subset_closure ⟨MvPolynomial.X_ne_zero _, 1, MvPolynomial.isHomogeneous_X _ _⟩
  rw [localizedBorelPullback_eq_lTensor]
  refine lTensor_bijective_of_torsion _ _ _ hmem (N1 + N2) (fun p hp => ?_) (fun q => ?_)
  · rw [AlgHom.toLinearMap_apply, borelLoopPullback_apply] at hp
    rw [X_true_pow_smul_borelLoop]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
    have hn := congrArg (fun r => r.coeff n) hp
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero, add_comm N1 N2, pow_add, mul_assoc,
      h1 _ hn, mul_zero]
  · have h2' : ∀ y : BorelCohomologyRing F K, ∃ x : BorelCohomologyRing (ComplexPoint Y) K,
        borelCohomologyRingPullback (R := K) i hi x = borelLambda F K ^ (N1 + N2) * y := by
      intro y
      obtain ⟨x, hx⟩ := h2 y
      refine ⟨borelLambda (ComplexPoint Y) K ^ N1 * x, ?_⟩
      rw [map_mul, map_pow, borelCohomologyRingPullback_lambda, hx, pow_add, mul_assoc]
    choose c hc using h2'
    refine ⟨∑ n ∈ q.support, Polynomial.monomial n (c (q.coeff n)), ?_⟩
    rw [AlgHom.toLinearMap_apply, borelLoopPullback_apply, X_true_pow_smul_borelLoop]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    simp only [Finset.sum_ite_eq']
    by_cases hn : n ∈ q.support
    · rw [ite_eq_left hn]
      exact hc _
    · rw [ite_eq_right hn, Polynomial.notMem_support_iff.mp hn, map_zero, mul_zero]

end HodgeAtoms
