module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import Mathlib.Algebra.Category.Grp.Abelian
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.injective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Instances.ENat
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.FiberBundle.Proper
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff
/-- A closed form whose class is a nonzero coefficient extension is nonzero. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.alpha_ne_zero"]
theorem primitiveHodgeRiemann_primitive_form_wedge_vanishes_alpha_ne_zero
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let EU : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 4 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 4 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 4).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4).obj
      (Opposite.op X)
    let c : H4_R → H4_C := fun v ↦
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4 ((EU ℝ).inv v))
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    ∀ (v : H4_R), v ≠ 0 →
      ∀ (α : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2)),
        (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α
          = c v → α ≠ 0 := by
  intro _fourfold Y X _cp EU H4_R H4_C c v hv α hclass hα0
  haveI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  haveI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  haveI : QuasiSeparated Y.hom := inferInstance
  haveI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  haveI : ConnectedSpace Y.left := inferInstance
  haveI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.connectedSpace Y
  haveI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)
  haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  have hclass0 :
      (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α = 0 := by
    rw [hα0]
    exact map_zero _
  rw [hclass] at hclass0
  have hinj := HodgeAtoms.singularCoefficientChange_injective
    (algebraMap ℝ ℂ) Complex.ofReal_injective X 4
  have hleft (x : X.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) 4) :
      (EU ℂ).inv ((EU ℂ).hom x) = x :=
    congrArg (fun f => f.hom x) (EU ℂ).hom_inv_id
  have hright (x : H4_R) : (EU ℝ).hom ((EU ℝ).inv x) = x :=
    congrArg (fun f => f.hom x) (EU ℝ).inv_hom_id
  have hEUC : Function.Injective (EU ℂ).hom := by
    intro x y hxy
    calc
      x = (EU ℂ).inv ((EU ℂ).hom x) := (hleft x).symm
      _ = (EU ℂ).inv ((EU ℂ).hom y) := congrArg (EU ℂ).inv hxy
      _ = y := hleft y
  have hEUR : Function.Injective (EU ℝ).inv := by
    intro x y hxy
    calc
      x = (EU ℝ).hom ((EU ℝ).inv x) := (hright x).symm
      _ = (EU ℝ).hom ((EU ℝ).inv y) := congrArg (EU ℝ).hom hxy
      _ = y := hright y
  have hcomp : Function.Injective c := by
    change Function.Injective (fun w => (EU ℂ).hom
      (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4).hom
        ((EU ℝ).inv w)))
    exact hEUC.comp (hinj.comp hEUR)
  have hc0 : c 0 = 0 := by
    change (EU ℂ).hom
      (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4).hom
        ((EU ℝ).inv (0 : H4_R))) = 0
    simp only [map_zero]
    exact (EU ℂ).hom.hom.map_zero
  exact hv (hcomp (hclass0.trans hc0.symm))
end
