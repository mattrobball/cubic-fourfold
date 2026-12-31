module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.real_class_agrees
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_harmonic_representative
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_real_representative
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes
public import Mathlib.Algebra.Category.Grp.Abelian
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc.child1
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Topology.Instances.ENat
public import TauCeti.RingTheory.Ideal.AssociatedGraded
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff TauCeti.ComplexManifold

/- `ModuleCat ℤ` carries two `ℤ`-linear structures: the preadditive one (found by default) and the
module one `ModuleCat.Algebra.instLinear`, for which Mathlib provides `MonoidalLinear ℤ (ModuleCat ℤ)`.
Tau Ceti's cup at `k = ℤ` needs the latter (as do `HodgeAtoms.singularCohomologyGSemiring` and
`HodgeAtoms.singularCochainULiftIso` at `k = ℤ`). -/
attribute [local instance 2000] ModuleCat.Algebra.instLinear
/- The statement keeps its `let`s (as the folded definition body had them): the post-elaboration
let-to-have rewrite of this long telescope alone costs about as much as elaborating it. -/
set_option cleanup.letToHave false in
/-- On a smooth cubic fourfold there is a Kähler metric such that every nonzero real degree-four class of Hodge type `(2,2)` killed by the real hyperplane class is the de Rham class of a nonzero closed real form of type `(2,2)` whose wedge with the Kähler form vanishes. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_representative"]
theorem primitiveHodgeRiemann_primitive_form_representative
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
    let bundleData := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
    let L := Classical.choose bundleData
    let hL := (Classical.choose_spec bundleData).1
    letI : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
    let h := HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y) L.Fiber
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let c : H4_R → H4_C := fun v ↦
      HodgeAtoms.singularCohomologyULiftEquiv ℂ X 4
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4
          ((HodgeAtoms.singularCohomologyULiftEquiv ℝ X 4).symm v))
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    let H22 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).2 2 2
    let h_R : X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 :=
      (HodgeAtoms.cochainModelComparison ℝ X 2).hom
        (HodgeAtoms.singularCohomologyChangeOfCoefficientsIntToReal X 2 h)
    let RR := ModuleCat.of ℝ ℝ
    let cupR : H4_R → X.singularCohomology RR ℝ RR 6 := fun v ↦
      X.singularCup ℝ (MonoidalCategory.leftUnitor RR).inv
        (MonoidalCategory.leftUnitor RR).hom 2 4 6 rfl h_R v
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    ∃ σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y),
      σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)) ∧
      ∀ v : H4_R, c v ∈ H22 → cupR v = 0 → v ≠ 0 →
        ∃ α : (HodgeAtoms.closedForms (Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2),
          (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
            (AlgebraicGeometry.ComplexPoint Y) (2 + 2)) α.1 ∈
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
              (AlgebraicGeometry.ComplexPoint Y)).typeForms (F := ℂ) 2 2 ∧
          (∀ (y : AlgebraicGeometry.ComplexPoint Y)
            (u : Fin (2 + 2) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y),
            (α.1.1 y u).im = 0) ∧
          (HodgeAtoms.wedgeAlgebra (𝓘(ℝ, Fin 4 → ℂ))
            (AlgebraicGeometry.ComplexPoint Y)).1 2 (2 + 2)
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
              (AlgebraicGeometry.ComplexPoint Y) 2).symm
              (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 = 0 ∧
          (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
            (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α = c v ∧ α ≠ 0 := by
  intro _fourfold Y X _cp bundleData L hL h H4_R H4_C c H22 h_R RR cupR
  let i : Y ⟶ (standardProjectiveO1 5).1 :=
    Over.homMk (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) (by
      let hc := HodgeAtoms.cubicAmbientProjectiveSpaceComparison
      have hi := HodgeAtoms.cubicHypersurfaceStructureMapFactorization F hF hhom
        (Classical.choose hc) (Classical.choose_spec hc)
      rw [Classical.choose_spec hc] at hi
      letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
      rw [show (standardProjectiveO1 5).1.hom =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]]
      exact hi)
  let A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
      (standardProjectiveO1 5).2
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)
  letI : ConnectedSpace Y.left := inferInstance
  letI : IsClosedImmersion i.left :=
    HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have h_chern : h = HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 A := by
    change HodgeAtoms.integralFirstChernClass 4
      (AlgebraicGeometry.ComplexPoint Y) L.Fiber = _
    exact HodgeAtoms.serreCore_integralFirstChernClass F hF hhom hSmooth
      i rfl L hL (Classical.choose_spec bundleData).2.1
      (by
        simpa [L, HodgeAtoms.complexChartCoordinate_eq_mk] using
          (Classical.choose_spec bundleData).2.2.1)
  let hRAlg : X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 :=
    (HodgeAtoms.cochainModelComparison ℝ X 2).hom
      (HodgeAtoms.singularCohomologyChangeOfCoefficientsIntToReal X 2
        (HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 A))
  have hR_eq : h_R = hRAlg :=
    congrArg (fun x ↦ (HodgeAtoms.cochainModelComparison ℝ X 2).hom
      (HodgeAtoms.singularCohomologyChangeOfCoefficientsIntToReal X 2 x)) h_chern
  let H2_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2
  let H2_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
  let c2 : H2_R → H2_C := fun w ↦
    HodgeAtoms.singularCohomologyULiftEquiv ℂ X 2
      ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 2
        ((HodgeAtoms.singularCohomologyULiftEquiv ℝ X 2).symm w))
  let cl2 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ)
    (AlgebraicGeometry.ComplexPoint Y)).1 2
  have hMetric := primitiveHodgeRiemann_primitive_form_kahler_metric F hF hhom hSmooth
  refine Exists.elim hMetric (fun m h1 => Exists.elim h1 (fun σ h2 => ?_))
  have hσ := h2.1
  have hm := h2.2.1
  refine Exists.elim h2.2.2 (fun η h3 => ?_)
  have hη := h3.1
  have hclParent := h3.2
  -- `wedge_vanishes` states the hyperplane class through the lifted coefficient change;
  -- `primitiveFormRealClassAgrees` identifies the two real classes.
  have hRIntToULift := primitiveFormRealClassAgrees X 2
    (HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 A)
  have hclWedge : cl2 η =
      m • c2 ((HodgeAtoms.singularCohomologyULiftEquiv ℝ X 2)
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2
          ((HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ X 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 A))))) :=
    hclParent.trans (congrArg (m • ·) (congrArg c2 hRIntToULift))
  refine ⟨σ, hσ, ?_⟩
  intro v hcv hcup hvne
  have hHarmonic := primitiveHodgeRiemann_primitive_form_harmonic_representative F hF hhom hSmooth σ hσ v hcv
  refine Exists.elim hHarmonic (fun α hα => ?_)
  have htype := hα.1
  have hharm := hα.2.1
  have hclα := hα.2.2
  have hReal := primitiveHodgeRiemann_primitive_form_real_representative F hF hhom hSmooth σ hσ v α ⟨htype, hharm, hclα⟩
  refine Exists.elim hReal (fun α' hα' => ?_)
  have htype' := hα'.1
  have him := hα'.2.1
  have hharm' := hα'.2.2.1
  have hcl' := hα'.2.2.2
  -- `wedge_vanishes` now states `h_R` through the algebraic Chern class; `hR_eq`
  -- identifies it with `hRAlg`, and `hclParent` is already in that form.
  have hcup' : (X.singularCup ℝ (MonoidalCategory.leftUnitor RR).inv
      (MonoidalCategory.leftUnitor RR).hom 2 4 6 rfl hRAlg v) = 0 := by
    rw [← hR_eq]
    exact hcup
  have hcupWedge : (X.singularCup ℝ (MonoidalCategory.leftUnitor RR).inv
      (MonoidalCategory.leftUnitor RR).hom 2 4 6 rfl
      ((HodgeAtoms.singularCohomologyULiftEquiv ℝ X 2)
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2
          ((HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ X 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 A))))) v) = 0 := by
    rw [← hRIntToULift]
    exact hcup'
  have hWedge := primitiveHodgeRiemann_primitive_form_wedge_vanishes F hF hhom hSmooth m σ hσ hm η hη hclWedge v hcupWedge hvne α' ⟨htype', him, hharm', hcl'⟩
  have hwedge := hWedge.1
  have hne := hWedge.2
  exact ⟨α', htype', him, hwedge, hcl', hne⟩

end
