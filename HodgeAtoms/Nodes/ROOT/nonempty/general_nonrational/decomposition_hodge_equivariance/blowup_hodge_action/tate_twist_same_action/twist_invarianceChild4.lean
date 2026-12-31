module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.betti_degree_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.degreewise_betti_finite_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.Bigrading
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Data.Finsupp.Interval
import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Instances.ENat
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Geometry.Hodge.Conjugation
public import TauCeti.RingTheory.IsTensorProduct.Basic
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open TauCeti TauCeti.Hodge HodgeAtoms.CircleAction HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

section

open CategoryTheory.Limits
open scoped ContDiff Manifold
attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

/-- The comparison `totalBettiToDeRham` from `ℂ` tensor total rational singular cohomology to
total holomorphic de Rham hypercohomology is bijective. -/
theorem totalBettiToDeRham_bijective (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : Function.Bijective (totalBettiToDeRham X) := by
  let : ∀ U : Opens (ComplexPoint X), ParacompactSpace U := fun U => openParacompactSpace X U
  have hk : ∀ k : ℕ, Function.Bijective
      (((fieldToDeRhamCohomologyLinear ℚ X k).comp
        (rationalCohomologyLinearEquivSingularCohomology X k).symm.toLinearMap).liftBaseChange ℂ) := by
    intro k
    have hEq : ((fieldToDeRhamCohomologyLinear ℚ X k).comp
        (rationalCohomologyLinearEquivSingularCohomology X k).symm.toLinearMap).liftBaseChange ℂ =
        ((fieldToDeRhamCohomologyLinear ℚ X k).liftBaseChange ℂ).comp
          ((rationalCohomologyLinearEquivSingularCohomology X k).symm.baseChange ℚ ℂ _ _).toLinearMap := by
      ext x
      simp
    rw [hEq, LinearMap.coe_comp]
    exact (betti_deRham_complexification_bijective X k).comp (LinearEquiv.bijective _)
  let f : ∀ k : ℕ, (ℂ ⊗[ℚ] (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) →ₗ[ℂ]
      DeRhamHypercohomology X (k : ℤ) := fun k =>
    ((fieldToDeRhamCohomologyLinear ℚ X k).comp
      (rationalCohomologyLinearEquivSingularCohomology X k).symm.toLinearMap).liftBaseChange ℂ
  have hf : Function.Bijective (DirectSum.lmap f) :=
    ⟨(DirectSum.lmap_injective (f := f)).2 fun k => (hk k).1,
      (DirectSum.lmap_surjective (f := f)).2 fun k => (hk k).2⟩
  have he := (TensorProduct.directSumRight ℚ ℂ ℂ
    (fun k => (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))).bijective
  have hc := hf.comp he
  rw [totalBettiToDeRham_eq, LinearMap.coe_comp, LinearEquiv.coe_coe]
  set_option maxRecDepth 2000 in
  exact hc

/-- The total rational singular cohomology of `X(ℂ)` is finite-dimensional over `ℚ`. -/
theorem finiteDimensional_totalBetti (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] :
    FiniteDimensional ℚ
      (⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) := by
  classical
  have : IsProper X.hom := inferInstance
  have hne : Nonempty X.left := inferInstance
  let T := TopCat.of (ComplexPoint X)
  let e : ∀ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type) ≃ₗ[ℚ]
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T) := fun k =>
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
      (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso X ℚ k).symm.toLinearEquiv
  have hfin : ∀ k, FiniteDimensional ℚ (AlgebraicTopology.Singular.Cohomology ℚ T k : Type) :=
    fun k =>
      have := finiteDimensional_smoothProjectiveRationalBetti.{0} X hne k
      LinearEquiv.finiteDimensional (e k).symm
  obtain ⟨N, hN⟩ := smoothProjectiveComplexBettiDegreeSupport.{0} X hne
  have hzero : ∀ k, N < k → Subsingleton (AlgebraicTopology.Singular.Cohomology ℚ T k : Type) :=
    fun k hk => have := hN k hk; (e k).toEquiv.subsingleton
  let S : Finset ℕ := Finset.range (N + 1)
  let W : Submodule ℚ (⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)) :=
    S.sup fun k => LinearMap.range (DirectSum.lof ℚ ℕ
      (fun k => (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)) k)
  have : FiniteDimensional ℚ W := by
    apply Submodule.finiteDimensional_finset_sup
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    induction x using DirectSum.induction_on with
    | zero => exact W.zero_mem
    | of k y =>
      by_cases hk : k ∈ S
      · exact (Finset.le_sup (f := fun k => LinearMap.range (DirectSum.lof ℚ ℕ
          (fun k => (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)) k)) hk) ⟨y, rfl⟩
      · have : N < k := by simpa [S, Nat.lt_succ_iff] using hk
        have := hzero k this
        rw [Subsingleton.elim y 0, map_zero]
        exact W.zero_mem
    | add a b ha hb => exact W.add_mem (ha trivial) (hb trivial)
  exact Module.Finite.of_surjective W.subtype (by
    intro x
    exact ⟨⟨x, htop ▸ Submodule.mem_top⟩, rfl⟩)


/-- In each degree `n`, de Rham hypercohomology is the internal direct sum of the Hodge pieces
`hodgePiece X a b n` over `a + b = n`. -/
theorem hodgePiece_isInternal (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (n : ℕ) :
    DirectSum.IsInternal (fun i : ↥(Finset.antidiagonal n) =>
      hodgePiece X (i.1.1 : ℤ) (i.1.2 : ℤ) (n : ℤ)) := by
  let d := TopologicalSpace.dim X.left
  let : SmoothOfRelativeDimension d X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
  let : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
  have : CompactSpace (ComplexPoint X) := inferInstance
  obtain ⟨Φ, hΦ⟩ := hodgeComponent_hodgePiece_comparison X d
  obtain ⟨hint, -, -⟩ := hodgeDecomposition (E := Fin d → ℂ) (ComplexPoint X) n
    (complexPoint_projective_embedding X d)
  let D := (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2
  have hcomp : ∀ (a b k : ℕ) (h : a + b = k), (h ▸ D a b).map (Φ k).toLinearMap =
      hodgePiece X (a : ℤ) (b : ℤ) (k : ℤ) := by
    intro a b k h
    subst h
    exact hΦ a b
  have hfam : (fun i : ↥(Finset.antidiagonal n) => hodgePiece X (i.1.1 : ℤ) (i.1.2 : ℤ) (n : ℤ)) =
      fun i => ((Finset.mem_antidiagonal.mp i.2) ▸ D i.1.1 i.1.2).map (Φ n).toLinearMap := by
    funext i
    exact (hcomp _ _ _ _).symm
  rw [hfam, DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have h0 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hint
  let o := Submodule.orderIsoMapComap (Φ n)
  refine ⟨(iSupIndep_map_orderIso_iff o).mpr h0.1, ?_⟩
  have h1 := o.map_iSup (fun i : ↥(Finset.antidiagonal n) =>
    ((Finset.mem_antidiagonal.mp i.2) ▸ D i.1.1 i.1.2))
  rw [h0.2, o.map_top] at h1
  exact h1.symm

/-- If each `D n` is the internal direct sum of `Q a b n` over `a + b = n`, then `⨁ n, D n` is
the internal direct sum of the images of `Q a b (a + b)` over all pairs `(a, b)`. -/
theorem isInternal_gradedPieces {R : Type*} [Ring R] {D : ℕ → Type*}
    [∀ k, AddCommGroup (D k)] [∀ k, Module R (D k)]
    (Q : ℕ → ℕ → ∀ k, Submodule R (D k))
    (h : ∀ n, DirectSum.IsInternal (fun i : ↥(Finset.antidiagonal n) => Q i.1.1 i.1.2 n)) :
    DirectSum.IsInternal (fun i : ℕ × ℕ =>
      (Q i.1 i.2 (i.1 + i.2)).map (DirectSum.lof R ℕ D (i.1 + i.2))) := by
  classical
  have h' := fun n => (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp (h n)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro i
    rw [Submodule.disjoint_def]
    rintro _ ⟨y, hy, rfl⟩ hx
    have key : ∀ n (hn : i.1 + i.2 = n) (y : D n), y ∈ Q i.1 i.2 n →
        DirectSum.lof R ℕ D n y ∈ ⨆ (j : ℕ × ℕ) (_ : j ≠ i),
          (Q j.1 j.2 (j.1 + j.2)).map (DirectSum.lof R ℕ D (j.1 + j.2)) → y = 0 := by
      intro n hn y hy hx
      let i' : ↥(Finset.antidiagonal n) := ⟨i, Finset.mem_antidiagonal.mpr hn⟩
      have hle : (⨆ (j : ℕ × ℕ) (_ : j ≠ i),
          (Q j.1 j.2 (j.1 + j.2)).map (DirectSum.lof R ℕ D (j.1 + j.2))) ≤
          (⨆ (j : ↥(Finset.antidiagonal n)) (_ : j ≠ i'), Q j.1.1 j.1.2 n).comap
            (DirectSum.component R ℕ D n) := by
        refine iSup₂_le fun j hj => ?_
        rintro _ ⟨z, hz, rfl⟩
        by_cases hdeg : j.1 + j.2 = n
        · subst hdeg
          simp only [Submodule.mem_comap, DirectSum.component.lof_self]
          exact Submodule.mem_iSup_of_mem ⟨j, Finset.mem_antidiagonal.mpr rfl⟩
            (Submodule.mem_iSup_of_mem (fun e => hj (congrArg Subtype.val e)) hz)
        · have : DirectSum.component R ℕ D n (DirectSum.lof R ℕ D (j.1 + j.2) z) = 0 := by
            rw [DirectSum.component.of, dif_neg hdeg]
          simp [Submodule.mem_comap, this]
      have hy' := hle hx
      simp only [Submodule.mem_comap, DirectSum.component.lof_self] at hy'
      exact (Submodule.disjoint_def.mp ((h' n).1 i')) y hy hy'
    rw [key _ rfl y hy hx, map_zero]
  · rw [eq_top_iff]
    rintro x -
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of n y =>
      have hy : y ∈ ⨆ i : ↥(Finset.antidiagonal n), Q i.1.1 i.1.2 n := by
        rw [(h' n).2]; trivial
      have hle : (⨆ i : ↥(Finset.antidiagonal n), Q i.1.1 i.1.2 n) ≤
          (⨆ i : ℕ × ℕ, (Q i.1 i.2 (i.1 + i.2)).map (DirectSum.lof R ℕ D (i.1 + i.2))).comap
            (DirectSum.lof R ℕ D n) := by
        refine iSup_le fun i z hz => ?_
        obtain ⟨⟨a, b⟩, hi⟩ := i
        obtain rfl : a + b = n := Finset.mem_antidiagonal.mp hi
        exact Submodule.mem_iSup_of_mem (a, b) ⟨z, hz, rfl⟩
      exact hle hy
    | add a b ha hb => exact Submodule.add_mem _ ha hb


/-- The comparison `totalBettiToDeRham` carries lattice conjugation to degreewise conjugation on
de Rham hypercohomology. -/
theorem totalBettiToDeRham_conj (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (t : ℂ ⊗[ℚ] (⨁ k : ℕ,
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))) :
    DirectSum.map (fun k : ℕ => (deRhamConjSemilinear X (k : ℤ)).toAddMonoidHom)
        (totalBettiToDeRham X t) =
      totalBettiToDeRham X
        ((latticeConjugation (isBaseChange_ratTensorMap ℂ (⨁ k : ℕ,
          (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))).toEquiv
            t) := by
  let : ∀ U : Opens (ComplexPoint X), ParacompactSpace U := fun U => openParacompactSpace X U
  have hK : ∀ q : ℚ, starRingEnd ℂ (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q := fun q => by simp
  have hconj : ∀ (z : ℂ) (x : ⨁ k : ℕ,
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)),
      (latticeConjugation (isBaseChange_ratTensorMap ℂ (⨁ k : ℕ,
        (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))).toEquiv
          (z ⊗ₜ[ℚ] x) = (starRingEnd ℂ z) ⊗ₜ[ℚ] x := by
    intro z x
    have h1 : z ⊗ₜ[ℚ] x = z • ratTensorMap ℂ _ x := by
      rw [ratTensorMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smulₛₗ, latticeConjugation_toEquiv_ι, ratTensorMap_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul z x =>
    rw [hconj]
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | of k y =>
      rw [← DirectSum.lof_eq_of ℚ]
      rw [totalBettiToDeRham_tmul_lof, totalBettiToDeRham_tmul_lof, DirectSum.lof_eq_of,
        DirectSum.lof_eq_of, DirectSum.map_of]
      congr 1
      change deRhamConj X (k : ℤ) (z • fieldToDeRhamCohomology ℚ X k _) =
        (starRingEnd ℂ z) • fieldToDeRhamCohomology ℚ X k _
      have hs := (deRhamConjSemilinear X (k : ℤ)).map_smulₛₗ z
        (fieldToDeRhamCohomology ℚ X k
          ((rationalCohomologyLinearEquivSingularCohomology X k).symm y))
      set_option maxRecDepth 2000 in
      exact hs.trans (congrArg _ (deRhamConj_fieldToDeRhamCohomology ℚ X hK k _))

end

end HodgeAtoms.TwistInvariance


end
