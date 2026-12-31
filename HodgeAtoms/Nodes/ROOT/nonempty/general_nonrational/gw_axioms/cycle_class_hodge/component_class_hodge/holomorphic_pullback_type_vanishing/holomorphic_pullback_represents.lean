module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.LocalRing.ResidueField.Separable
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.Order.Filter.Basic
import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
theorem deRhamClassMap_pullback_natural
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (n : ℕ) (f : C(M, N)) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (η : TauCeti.SmoothForm 𝓘(ℝ, F) N ℂ n)
    (hZ : η ∈ (HodgeAtoms.closedForms F N).1 n)
    (ξ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ n)
    (hZξ : ξ ∈ (HodgeAtoms.closedForms E M).1 n)
    (hPull : ξ = TauCeti.SmoothForm.mpullback f hf η) :
    HodgeAtoms.deRhamClassMap (E := E) M n ⟨ξ, hZξ⟩ =
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).map
        (Opposite.op (TopCat.ofHom f))).hom
          (HodgeAtoms.deRhamClassMap (E := F) N n ⟨η, hZ⟩) := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let A := ModuleCat.of ℂ ℂ
  let X := TopCat.of M
  let Y := TopCat.of N
  let g : X ⟶ Y := TopCat.ofHom f
  let α : TauCeti.complexClosedForms J N n := ⟨η, hZ⟩
  let β : TauCeti.complexClosedForms I M n := ⟨ξ, hZξ⟩
  let a := HodgeAtoms.complexDeRhamComparison J N n (TauCeti.complexDeRhamCohomology.mk J n α)
  let d := HodgeAtoms.complexDeRhamComparison I M n (TauCeti.complexDeRhamCohomology.mk I n β)
  let C := (TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex A
  let D := (TauCeti.smoothSingularSubcomplex J N : SSet).chainComplex A
  let S : C ⟶ D := SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap f hf) A
  let i := TauCeti.smoothSingularHomologyIso I M A n
  let j := TauCeti.smoothSingularHomologyIso J N A n
  let _ : Injective A := Module.injective_object_of_injective_module ℂ ℂ
    (inj := Module.injective_of_isSemisimpleRing ℂ ℂ)
  rw [HodgeAtoms.deRhamClassMap_eq, HodgeAtoms.deRhamClassMap_eq]
  change d = TopCat.singularCohomologyMap g n a
  apply (X.singularKronecker_bijective (R := A) (M := A) ℂ n).injective
  rw [TopCat.singularKronecker_naturality]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := i.toLinearEquiv.surjective v
  obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective n w
  let z' := HomologicalComplex.cyclesMap S n z
  have hπ : SSet.homologyMap (TauCeti.smoothSingularSubcomplexMap f hf) A n (C.homologyπ n z) =
      D.homologyπ n z' :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality S n) z
  have hi : D.iCycles n z' = S.f n (C.iCycles n z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i S n) z
  have hβ : β.val.val = TauCeti.mpullback I J f α.val.val := by
    exact (congrArg Subtype.val hPull).trans (TauCeti.SmoothForm.coe_mpullback f hf α.val)
  have hnat := ConcreteCategory.congr_hom
    (TauCeti.smoothSingularHomologyIso_hom_naturality A hf n) (C.homologyπ n z)
  change (X.singularKronecker (R := A) (M := A) ℂ n d).hom (i.hom (C.homologyπ n z)) =
      (Y.singularKronecker (R := A) (M := A) ℂ n a).hom
        (SSet.homologyMap (TopCat.toSSet.map g) A n (i.hom (C.homologyπ n z)))
  change SSet.homologyMap (TopCat.toSSet.map g) A n (i.hom (C.homologyπ n z)) =
    j.hom (SSet.homologyMap (TauCeti.smoothSingularSubcomplexMap f hf) A n (C.homologyπ n z)) at hnat
  rw [hnat, hπ]
  rw [HodgeAtoms.complexDeRhamComparison_period I M n β z,
    HodgeAtoms.complexDeRhamComparison_period J N n α z', hi, hβ]
  exact (TauCeti.integrationCochain_chainComplexMap_apply (R := ℂ) hf α.val.val
    (C.iCycles n z)).symm

/-- For a morphism of separated finite-type smooth complex schemes, the pullback of the
singular cohomology class of a closed smooth form of type
`(r, s)` on `X(ℂ)` is represented by a closed smooth form of type `(r, s)` on `Y(ℂ)`. -/
@[blueprint "holomorphic_pullback_represents"]
theorem holomorphic_pullback_represents
    (Y X : Over (Spec (CommRingCat.of ℂ)))
    (k d : ℕ) [SmoothOfRelativeDimension k Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsSeparated Y.hom] [IsSeparated X.hom]
    [QuasiCompact Y.hom] [QuasiCompact X.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin k → ℂ) ∞ (ComplexPoint Y)]
    (f : Y ⟶ X) (r s : ℕ)
    (η : TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) (ComplexPoint X) ℂ (r + s))
    (hT : η ∈ (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
      (Fin d → ℂ) (ComplexPoint X)).typeForms r s)
    (hZ : η ∈ (HodgeAtoms.closedForms (Fin d → ℂ) (ComplexPoint X)).1 (r + s)) :
    letI : T2Space (ComplexPoint Y) := HodgeAtoms.separated_analytic_points_t2 Y
    letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth k Y.hom
    letI : SecondCountableTopology (ComplexPoint Y) :=
      HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable Y
    letI : LocallyCompactSpace (ComplexPoint Y) :=
      ChartedSpace.locallyCompactSpace (Fin k → ℂ) (ComplexPoint Y)
    letI : T2Space (ComplexPoint X) := HodgeAtoms.separated_analytic_points_t2 X
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
    letI : SecondCountableTopology (ComplexPoint X) :=
      HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable X
    letI : LocallyCompactSpace (ComplexPoint X) :=
      ChartedSpace.locallyCompactSpace (Fin d → ℂ) (ComplexPoint X)
    ∃ (ξ : TauCeti.SmoothForm 𝓘(ℝ, Fin k → ℂ) (ComplexPoint Y) ℂ (r + s))
      (_ : ξ ∈ (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        (Fin k → ℂ) (ComplexPoint Y)).typeForms r s)
      (hZξ : ξ ∈ (HodgeAtoms.closedForms (Fin k → ℂ) (ComplexPoint Y)).1 (r + s)),
      HodgeAtoms.deRhamClassMap (E := Fin k → ℂ) (ComplexPoint Y) (r + s) ⟨ξ, hZξ⟩ =
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r + s)).map
          (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom
            (HodgeAtoms.deRhamClassMap (E := Fin d → ℂ) (ComplexPoint X) (r + s) ⟨η, hZ⟩) := by
  letI : T2Space (ComplexPoint Y) := HodgeAtoms.separated_analytic_points_t2 Y
  letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth k Y.hom
  letI : SecondCountableTopology (ComplexPoint Y) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable Y
  letI : LocallyCompactSpace (ComplexPoint Y) :=
    ChartedSpace.locallyCompactSpace (Fin k → ℂ) (ComplexPoint Y)
  letI : T2Space (ComplexPoint X) := HodgeAtoms.separated_analytic_points_t2 X
  letI : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
  letI : SecondCountableTopology (ComplexPoint X) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable X
  letI : LocallyCompactSpace (ComplexPoint X) :=
    ChartedSpace.locallyCompactSpace (Fin d → ℂ) (ComplexPoint X)
  classical
  let fC : ComplexPoint Y → ComplexPoint X := Point.map f
  have hfComplex : ContMDiff (𝓘(ℂ, Fin k → ℂ)) (𝓘(ℂ, Fin d → ℂ)) ∞ fC :=
    (complexPoint_map_contMDiff Y X f k d).of_le le_top
  have hfC : ContMDiff (𝓘(ℝ, Fin k → ℂ)) (𝓘(ℝ, Fin d → ℂ)) ∞ fC :=
    by simpa only [modelWithCornersSelf_restrictScalars] using hfComplex.restrictScalars ℝ
  have hJ : TauCeti.IsPseudoholomorphic
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin k → ℂ) (ComplexPoint Y))
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) (ComplexPoint X))
      fC := by
    apply TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
    exact hfComplex.mdifferentiable (by simp)
  have hclosedX : η.IsClosed :=
    (TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero η).2
      ((TauCeti.mem_complexClosedForms (I := 𝓘(ℝ, Fin d → ℂ)) η).mp hZ)
  let ξ := TauCeti.SmoothForm.mpullback fC hfC η
  have hclosedY : ξ.IsClosed := TauCeti.SmoothForm.IsClosed.mpullback hclosedX fC hfC
  have htypeY : ξ ∈ (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
      (Fin k → ℂ) (ComplexPoint Y)).typeForms r s := by
    apply (TauCeti.SmoothAlmostComplexStructure.mem_typeForms _ r s ξ).2
    exact TauCeti.SmoothForm.IsOfType.mpullback hfC hJ
      ((TauCeti.SmoothAlmostComplexStructure.mem_typeForms _ r s η).1 hT)
  have hZξ : ξ ∈ (HodgeAtoms.closedForms (Fin k → ℂ) (ComplexPoint Y)).1 (r + s) :=
    (TauCeti.mem_complexClosedForms (I := 𝓘(ℝ, Fin k → ℂ)) ξ).2
      ((TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero ξ).1 hclosedY)
  exact ⟨ξ, htypeY, hZξ,
    deRhamClassMap_pullback_natural (r + s) (Point.continuousMap f) hfC η hZ ξ hZξ rfl⟩

end HodgeAtoms
