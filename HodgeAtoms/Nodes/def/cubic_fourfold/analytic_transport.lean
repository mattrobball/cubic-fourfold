module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_embedding
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data_public.cubicFiberGeometry
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_rank_one.rank_one_condition
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_rank_one.rank_one_condition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component.api.mem_hodgeComponentULift_iff
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.cubic_inclusion_structure
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.rank_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.coefficient_map_natural_for_blowup.v1
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.pullback_transport
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.complex_chern_naturality
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.de_rham_hodge_pullback
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.smooth_fiber_rational_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
import TauCeti.Geometry.Manifold.ContMDiff.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.standard_projective_o1_hypotheses
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Manifold ContDiff TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Analytic comparison for the fiber of the smooth cubic family at `b = [F]`.
The canonical iterated-pullback isomorphism relates the restricted fiber to the full
universal fiber. The ambient map determines the same projective points for every
nonzero rescaling. Pullback by the inverse biholomorphism gives the graded ring
isomorphisms, Hodge and hyperplane transports (the raw Thom-Euler `c₁` goes to minus the
complexified exponential-sequence hyperplane class), and the degree-four criterion
for applying the fixed-cubic nonrationality implication to the family fiber. -/
@[blueprint "def.cubic_fourfold.analytic_transport"]
theorem cubicFourfold_analytic_transport
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (hb : IsCubicFormPoint F hhom (b.left ≫ «def.parameter_space_of_cubics».2.1.ι)) :
    let B := «def.parameter_space_of_cubics».2.1
    let u := «def.parameter_space_of_cubics.universal_hypersurface».hom
    let d := b.left ≫ B.ι
    let Xsch := cubicFiberX b
    let V := Over.mk (pullback.snd u d)
    let Hsch := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let ι : Hsch ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom)
        (cubicHypersurfaceInclusion_comp_structure F hF hhom)
    let iX := cubicFiberEmbedding b
    haveI : IsClosedImmersion ι.left :=
      («def.cubic_fourfold.fiber_identification» F hF hhom).elim fun _ h => h.1
    haveI : IsClosedImmersion iX.left :=
      Eq.mpr (congrArg (fun j : Xsch.left ⟶ (standardProjectiveO1 5).1.left => IsClosedImmersion j)
        (cubicFiberEmbedding_left b)) (cubicFiberGeometry b).2.1
    haveI : Smooth Xsch.hom := (cubicFiberGeometry b).2.2.2.2.2.2.1
    haveI : Smooth Hsch.hom := hsmooth
    let O1 := (standardProjectiveO1 5).2
    let LX := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iX.left).obj O1
    let LH := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.left).obj O1
    let cX := algebraicLineBundleComplexFirstChern Xsch LX
    let cH := algebraicLineBundleComplexFirstChern Hsch LH
    let hX := hyperplaneClass Xsch iX
    let hH := hyperplaneClass Hsch ι
    haveI : SmoothOfRelativeDimension 4 V.hom :=
      universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth d hb
    haveI : SmoothOfRelativeDimension 4 Xsch.hom := (cubicFiberGeometry b).2.2.2.2.2.2.2
    haveI : SmoothOfRelativeDimension 4 Hsch.hom :=
      (cubicFourfoldComplexPointsAnalyticBridge F hF hhom hsmooth).2.1
    haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ω (ComplexPoint Xsch) :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint Xsch))
    haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ω (ComplexPoint Hsch) :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint Hsch))
    let X := TopCat.of (ComplexPoint Xsch)
    let T := cubicFourfoldComplexPoints F hF hhom
    haveI hTopCompact : CompactSpace T := isCompact_iff_compactSpace.mp
      (TauCeti.isCompact_complexProjectiveZeroLocus fun _ : Fin 1 => F)
    haveI : T2Space (Projectivization ℂ (Fin 6 → ℂ)) :=
      @Projectivization.instT2Space ℂ (Fin 6 → ℂ) _ _ _ _ _ _ _ _ _
    haveI hTopT2 : T2Space T :=
      inferInstanceAs (T2Space ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F))
    ∃ (e : Xsch ≅ V) (φ : Xsch ≅ Hsch) (η : T ≃ₜ ComplexPoint Hsch)
      (ψ : ComplexPoint Xsch ≃ₜ T) (ψ₀ : ComplexPoint V ≃ₜ T)
      (hd : d ≫ «def.parameter_space_of_cubics.projective_space_of_forms».hom = 𝟙 _),
      e.hom.left ≫ pullback.fst u d =
        pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left ≫ pullback.fst u B.ι ∧
      φ.hom.left ≫ ι.left = iX.left ∧
      Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom.left).obj LH ≅ LX) ∧
      IsAmbientComparison d (fun x => (ψ₀ x).1) ∧
      IsHolomorphicToZeroSet F hF hhom hsmooth d hd ψ₀ ∧
      IsHolomorphicFromZeroSet F hF hhom hsmooth d hd ψ₀.symm ∧
      (∀ x, ψ x = ψ₀ (x ≫ e.hom)) ∧
      (∀ x, (η (ψ x)).left = x.left ≫ φ.hom.left) ∧
      (∀ c : ℂˣ,
        let G := (c : ℂ) • F
        ∃ (hG : G ≠ 0) (hg : G ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
          (hsm : («def.parameter_space_of_cubics.cubic_hypersurface» G hG hg).2),
          IsCubicFormPoint G hg d ∧
          TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => G) =
            TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) ∧
          ∃ χ : ComplexPoint V ≃ₜ cubicFourfoldComplexPoints G hG hg,
            IsAmbientComparison d (fun y => (χ y).1) ∧
            IsHolomorphicToZeroSet G hG hg hsm d hd χ ∧
            IsHolomorphicFromZeroSet G hG hg hsm d hd χ.symm ∧
            ∀ x : ComplexPoint Xsch, (χ (x ≫ e.hom)).1 = (ψ x).1) ∧
      letI cTop : ChartedSpace (Fin 4 → ℂ) T := η.symm.chartedSpace
      haveI hTopComplex : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω T := by
        apply η.symm.isLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
          (hg := η.symm.surjective.hasRightInverse.choose_spec)
        intro z w hzw
        exact ⟨id, contMDiffAt_id, η.symm.injective hzw, Filter.EventuallyEq.rfl⟩
      haveI hTopReal : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ T :=
        IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
          (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω T)
      haveI : T2Space (ComplexPoint Xsch) := ψ.isEmbedding.t2Space
      haveI : CompactSpace (ComplexPoint Xsch) := ψ.symm.compactSpace
      haveI : T2Space (ComplexPoint Hsch) := η.symm.isEmbedding.t2Space
      haveI : CompactSpace (ComplexPoint Hsch) := η.compactSpace
      let I := 𝓘(ℂ, Fin 4 → ℂ)
      let fInv : T ⟶ X := TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩
      let g := TopCat.ofHom ⟨η, η.continuous⟩
      let r := TopCat.ofHom (Point.continuousMap φ.hom)
      let pull (K : Type) [Field K] (k : ℕ) :=
        TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) fInv k
      let gradedIso (K : Type) [Field K] :=
        let A : ℕ → Type := fun n => X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n
        let D : ℕ → Type := fun n => T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n
        (∀ k, IsIso (pull K k)) ∧
        (∀ (p q : ℕ) (a : A p) (z : A q),
          (pull K (p + q)).hom (GradedMonoid.GMul.mul (A := A) a z) =
            GradedMonoid.GMul.mul (A := D) ((pull K p).hom a) ((pull K q).hom z)) ∧
        (pull K 0).hom (GradedMonoid.GOne.one (A := A)) = GradedMonoid.GOne.one (A := D)
      let Q := ModuleCat.of ℚ ℚ
      let C := ModuleCat.of ℂ ℂ
      let BQ := ModuleCat.of ℚ (ULift.{0} ℚ)
      let BC := ModuleCat.of ℂ (ULift.{0} ℂ)
      let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
      let pullQ := fun n => TopCat.singularCohomologyMap (R := BQ) (k := ℚ) (M := BQ) fInv n
      let pullC := fun n => TopCat.singularCohomologyMap (R := BC) (k := ℂ) (M := BC) fInv n
      let j := fun (W : TopCat.{0}) => (rationalToComplexBettiCoefficients W).1.2.1
      let β := fun (W : TopCat.{0}) => (rationalToComplexBettiCoefficients W).1.2.2
      let unlift (K : Type) [Field K] (W : TopCat.{0}) (n : ℕ) :=
        (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso K W).1
      let coeff (W : TopCat.{0}) (n : ℕ) (a : W.singularCohomology Q ℚ Q n) :=
        (unlift ℂ W n).hom (j W n ((unlift ℚ W n).inv a))
      let hT := (TopCat.singularCohomologyMap (R := Q) (k := ℚ) (M := Q) g 2).hom hH
      let cT := (TopCat.singularCohomologyMap (R := C) (k := ℂ) (M := C) g 2).hom cH
      let HX := (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Xsch)).2
      let HT := (deRhamClass (E := Fin 4 → ℂ) T).2
      let rankX := fixedCubicHodgeCondition (E := Fin 4 → ℂ) (ComplexPoint Xsch) hX
      let rankH := fixedCubicHodgeCondition (E := Fin 4 → ℂ) (ComplexPoint Hsch) hH
      let rankT := @fixedCubicHodgeCondition (Fin 4 → ℂ) inferInstance inferInstance
        inferInstance inferInstance T inferInstance hTopT2 cTop hTopComplex hTopReal hTopCompact hT
      let P4 := ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ))
      ContMDiff I I ω (Point.continuousMap φ.hom) ∧
      ContMDiff I I ω (Point.continuousMap φ.inv) ∧
      ContMDiff I I ω ψ ∧ ContMDiff I I ω ψ.symm ∧
      ContMDiff I I ω η ∧ ContMDiff I I ω η.symm ∧
      gradedIso ℚ ∧ gradedIso ℂ ∧
      (∀ n, IsIso (pullQ n)) ∧ (∀ n, IsIso (pullC n)) ∧
      (∀ n, pullQ n ≫ j T n = j X n ≫ R.map (pullC n)) ∧
      (∀ n (t : X.singularCohomology BQ ℚ BQ n ⊗[ℚ] ℂ),
        β T n (TensorProduct.map (pullQ n).hom LinearMap.id t) = (pullC n).hom (β X n t)) ∧
      (∀ n (a : X.singularCohomology Q ℚ Q n),
        (pull ℂ n).hom (coeff X n a) = coeff T n ((pull ℚ n).hom a)) ∧
      (∀ p q : ℕ, Submodule.map (pull ℂ (p + q)).hom (HX p q) = HT p q) ∧
      (TopCat.singularCohomologyMap (R := Q) (k := ℚ) (M := Q) r 2).hom hH = hX ∧
      (pull ℚ 2).hom hX = hT ∧
      (TopCat.singularCohomologyMap (R := C) (k := ℂ) (M := C) r 2).hom cH = cX ∧
      (pull ℂ 2).hom cX = cT ∧ cT = -coeff T 2 hT ∧
      (pull ℚ 4).hom ((singularCohomologyCupPower X hX).1 2) =
        (singularCohomologyCupPower T hT).1 2 ∧
      (pull ℚ 4).hom '' {a | coeff X 4 a ∈ HX 2 2} = {a | coeff T 4 a ∈ HT 2 2} ∧
      (rankX ↔ rankT) ∧ (rankX ↔ rankH) ∧
      ((rankH → ¬ Scheme.BirationalOver Hsch.hom P4) →
        rankX → ¬ Scheme.BirationalOver Xsch.hom P4) := by
  intro B u d Xsch V Hsch ι iX O1 LX LH cX cH hX hH X T

  have analyticTransport_cupPowerTwo : ∀ (W : TopCat.{0})
        (P : W.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2),
        (singularCohomologyCupPower W P).1 2 =
          W.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 rfl P P := by
      intro W P
      have hconst : W.singularCup ℚ (λ_ _).inv (λ_ _).hom 0 2 2 (by norm_num)
          ((W.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ 0
            (W.constSingularCocycle ℚ (𝟙 _))) P = P :=
        TopCat.singularCup_constSingularCocycle_left W ℚ rfl
          ((congrArg (· ≫ (λ_ (ModuleCat.of ℚ ℚ)).hom) (MonoidalCategory.id_whiskerRight _ _)).trans
            (Category.id_comp _)) (by norm_num) P
      simp only [singularCohomologyCupPower_succ, (singularCohomologyCupPower W P).2.1, hconst]

  haveI : SmoothOfRelativeDimension 4 V.hom :=
    universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth d hb
  haveI : SmoothOfRelativeDimension 4 Xsch.hom := (cubicFiberGeometry b).2.2.2.2.2.2.2
  haveI : SmoothOfRelativeDimension 4 Hsch.hom :=
    (cubicFourfoldComplexPointsAnalyticBridge F hF hhom hsmooth).2.1
  haveI : Smooth Xsch.hom := (cubicFiberGeometry b).2.2.2.2.2.2.1
  haveI : Smooth Hsch.hom := hsmooth
  haveI : IsProjective Xsch.hom :=
    (cubicFiberGeometry b).2.2.2.2.1
  haveI : IsClosedImmersion iX.left := by
    rw [cubicFiberEmbedding_left]
    exact (cubicFiberGeometry b).2.1
  haveI : IsClosedImmersion ι.left :=
    («def.cubic_fourfold.fiber_identification» F hF hhom).elim fun _ h => h.1
  have hd : d ≫ «def.parameter_space_of_cubics.projective_space_of_forms».hom = 𝟙 _ := hb.1
  have hB : Smooth («def.parameter_space_of_cubics.universal_hypersurface».hom.fiberToSpecResidueField
      (d.base (IsLocalRing.closedPoint ℂ))) :=
    (smooth_pullback_snd_iff_fiber_of_section _ _ d hd).mp
      (SmoothOfRelativeDimension.smooth 4 V.hom)
  haveI : SmoothOfRelativeDimension 5 (standardProjectiveO1 5).1.hom :=
    (standardProjectiveO1_hypotheses 5).1
  haveI : Smooth (standardProjectiveO1 5).1.hom :=
    SmoothOfRelativeDimension.smooth 5 _
  haveI : T2Space (ComplexPoint (standardProjectiveO1 5).1) :=
    (standardProjectiveO1_hypotheses 5).2.1
  haveI : SecondCountableTopology (ComplexPoint (standardProjectiveO1 5).1) :=
    (standardProjectiveO1_hypotheses 5).2.2
  haveI : IsProper Xsch.hom := inferInstance
  haveI : IsProper (standardProjectiveO1 5).1.hom := by
    change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec 5 ℂ))
  haveI : IsProper ι.left := ((IsClosedImmersion.iff_isProper_and_mono ι.left).mp inferInstance).1
  haveI : IsProper Hsch.hom := by
    rw [← Over.w ι]
    infer_instance
  haveI : QuasiCompact Xsch.hom := inferInstance
  haveI : QuasiCompact Hsch.hom := inferInstance
  haveI : QuasiCompact (standardProjectiveO1 5).1.hom := inferInstance
  haveI : SecondCountableTopology (ComplexPoint Xsch) :=
    generalAnalyticLineBundle_finite_type_second_countable Xsch
  haveI : SecondCountableTopology (ComplexPoint Hsch) :=
    generalAnalyticLineBundle_finite_type_second_countable Hsch
  haveI : T2Space (ComplexPoint Xsch) := inferInstance
  haveI : T2Space (Projectivization ℂ (Fin 6 → ℂ)) :=
    @Projectivization.instT2Space ℂ (Fin 6 → ℂ) _ _ _ _ _ _ _ _ _
  haveI : T2Space T :=
    inferInstanceAs (T2Space ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F))
  haveI : CompactSpace T := isCompact_iff_compactSpace.mp
    (TauCeti.isCompact_complexProjectiveZeroLocus fun _ : Fin 1 => F)
  have hsep : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) [IsProper Y.hom],
      Scheme.IsSeparated Y.left := by
    intro Y _
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.hom]
    infer_instance
  set eHom : Xsch.left ⟶ V.left :=
    pullback.lift
      (pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left ≫ pullback.fst u B.ι)
      (pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left)
      ((Category.assoc _ _ _).trans
        ((congrArg (pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left ≫ ·)
          cubicParameterFamily_isPullback.w).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ B.ι) pullback.condition).trans (Category.assoc _ _ _))))) with heHomDef
  set eInv : V.left ⟶ Xsch.left :=
    pullback.lift
      (pullback.lift (pullback.fst u d) (pullback.snd u d ≫ b.left)
        (pullback.condition.trans (Category.assoc _ _ _).symm))
      (pullback.snd u d)
      (pullback.lift_snd _ _ _) with heInvDef
  have heHom_fst : eHom ≫ pullback.fst u d =
      pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left ≫ pullback.fst u B.ι :=
    pullback.lift_fst _ _ _
  have heHom_snd : eHom ≫ pullback.snd u d =
      pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left :=
    pullback.lift_snd _ _ _
  have heInv_snd : eInv ≫ pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left =
      pullback.snd u d :=
    pullback.lift_snd _ _ _
  set eIso : Xsch.left ≅ V.left := ⟨eHom, eInv, by
    apply pullback.hom_ext
    · have h1 : eInv ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left =
          pullback.lift (pullback.fst u d) (pullback.snd u d ≫ b.left) _ :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, h1, Category.id_comp]
      apply pullback.hom_ext
      · exact (Category.assoc _ _ _).trans
          ((congrArg (eHom ≫ ·) (pullback.lift_fst _ _ _)).trans heHom_fst)
      · exact (Category.assoc _ _ _).trans
          ((congrArg (eHom ≫ ·) (pullback.lift_snd _ _ _)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ b.left) heHom_snd).trans pullback.condition.symm)))
    · calc (eHom ≫ eInv) ≫ pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left
          = eHom ≫ (eInv ≫ pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left) :=
            Category.assoc _ _ _
        _ = eHom ≫ pullback.snd u d := congrArg _ heInv_snd
        _ = pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left := heHom_snd
        _ = 𝟙 Xsch.left ≫ pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left :=
            (Category.comp_id _).symm, by
    apply pullback.hom_ext
    · have h1 : eInv ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left =
          pullback.lift (pullback.fst u d) (pullback.snd u d ≫ b.left) _ :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, heHom_fst, Category.id_comp]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst u B.ι) h1).trans (pullback.lift_fst _ _ _))
    · calc (eInv ≫ eHom) ≫ pullback.snd u d
          = eInv ≫ (eHom ≫ pullback.snd u d) := Category.assoc _ _ _
        _ = eInv ≫ pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left :=
            congrArg _ heHom_snd
        _ = pullback.snd u d := heInv_snd
        _ = 𝟙 V.left ≫ pullback.snd u d := (Category.comp_id _).symm⟩ with heIsoDef
  set e : Xsch ≅ V := Over.isoMk eIso heHom_snd with heDef
  have heHom_fst' : e.hom.left ≫ pullback.fst u d =
      pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left ≫ pullback.fst u B.ι :=
    pullback.lift_fst _ _ _
  haveI : IsProper V.hom := by
    rw [← Over.w e.inv]
    infer_instance
  haveI : QuasiCompact V.hom := inferInstance
  haveI : LocallyOfFiniteType V.hom := by
    rw [← Over.w e.inv]
    infer_instance
  haveI : SecondCountableTopology (ComplexPoint V) :=
    generalAnalyticLineBundle_finite_type_second_countable V
  obtain ⟨ψ₀, -, hψamb, hψholo, hψholoS, -, hψresc⟩ :=
    universalCubicFiber_biholomorph_complexPoints F hF hhom hsmooth d hb hB
  obtain ⟨-, -, φV, ηH, hrestH⟩ :=
    universalCubicFiber_hodge_hyperplane F hF hhom hsmooth d hb ψ₀ hψamb
  obtain ⟨hφVι, hηHcompat, hLV, -, hDH⟩ := hrestH
  have hPCV := hDH.1.1
  have hCTV := hDH.1.2
  have hPiecesV := hDH.2
  haveI : T2Space (ComplexPoint V) := ψ₀.isEmbedding.t2Space
  haveI : CompactSpace (ComplexPoint V) := ψ₀.symm.compactSpace
  have hPtLeft : ∀ {Y Z : Over (Spec (CommRingCat.of ℂ))} (f : Y ⟶ Z) (x : ComplexPoint Y),
      (x ≫ f).left = x.left ≫ f.left := fun f x => rfl
  have hPtMapLeft : ∀ {Y Z : Over (Spec (CommRingCat.of ℂ))} (f : Y ⟶ Z) (x : ComplexPoint Y),
      (Point.map f x).left = x.left ≫ f.left := fun f x => rfl
  set ePt : ComplexPoint Xsch ≃ₜ ComplexPoint V :=
    { toFun := fun x => x ≫ e.hom
      invFun := fun y => y ≫ e.inv
      left_inv := by
        intro x
        apply Over.OverMorphism.ext
        show (x.left ≫ e.hom.left) ≫ e.inv.left = x.left
        rw [Category.assoc, ← Over.comp_left, Iso.hom_inv_id]
        exact Category.comp_id _
      right_inv := by
        intro y
        apply Over.OverMorphism.ext
        show (y.left ≫ e.inv.left) ≫ e.hom.left = y.left
        rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id]
        exact Category.comp_id _
      continuous_toFun := (Point.continuousMap e.hom).continuous
      continuous_invFun := (Point.continuousMap e.inv).continuous } with hePtDef
  set ψ : ComplexPoint Xsch ≃ₜ T := ePt.trans ψ₀ with hψDef
  set φ : Xsch ≅ Hsch := e ≪≫ φV with hφDef
  haveI : CompactSpace (ComplexPoint Xsch) := ψ.symm.compactSpace
  haveI : CompactSpace (ComplexPoint Hsch) := ηH.compactSpace
  haveI : T2Space (ComplexPoint Hsch) := ηH.symm.isEmbedding.t2Space
  have hePt_left : ∀ x : ComplexPoint Xsch, (ePt x).left = x.left ≫ e.hom.left :=
    fun x => rfl
  have hφhom : φ.hom.left = e.hom.left ≫ φV.hom.left := rfl
  have h8 : ∀ x, (ηH (ψ x)).left = x.left ≫ φ.hom.left := by
    intro x
    calc (ηH (ψ x)).left = (ePt x).left ≫ φV.hom.left := hηHcompat (ePt x)
      _ = (x.left ≫ e.hom.left) ≫ φV.hom.left := by rw [hePt_left]
      _ = x.left ≫ φ.hom.left := by rw [Category.assoc, hφhom]
  have heqX : e.hom.left ≫ (pullback.fst u d ≫ universalAmbientProjection) = iX.left :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ universalAmbientProjection) heHom_fst')).trans
      ((Category.assoc _ _ _).trans (cubicFiberEmbedding_left b).symm)
  have h2φ : φ.hom.left ≫ ι.left = iX.left := by
    have e1 : φ.hom.left ≫ ι.left =
        e.hom.left ≫ (pullback.fst u d ≫ universalAmbientProjection) := by
      rw [hφhom, Category.assoc]
      exact congrArg (e.hom.left ≫ ·) hφVι
    exact e1.trans heqX
  have h3 : Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom.left).obj LH ≅ LX) := by
    obtain ⟨αV⟩ := hLV
    have heq := heqX
    exact ⟨(ObjectProperty.ι _).preimageIso
      ((ObjectProperty.ι _).mapIso
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp e.hom.left φV.hom.left).symm.app LH) ≪≫
       (Scheme.Modules.pullback e.hom.left).mapIso ((ObjectProperty.ι _).mapIso αV) ≪≫
       (ObjectProperty.ι _).mapIso
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp e.hom.left
          (pullback.fst u d ≫ universalAmbientProjection)).app O1) ≪≫
       (Scheme.Modules.pullbackCongr heq).app O1.obj)⟩
  have hresc : ∀ c : ℂˣ,
      let G := (c : ℂ) • F
      ∃ (hG : G ≠ 0) (hg : G ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
        (hsm : («def.parameter_space_of_cubics.cubic_hypersurface» G hG hg).2),
        IsCubicFormPoint G hg d ∧
        TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => G) =
          TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) ∧
        ∃ χ : ComplexPoint V ≃ₜ cubicFourfoldComplexPoints G hG hg,
          IsAmbientComparison d (fun y => (χ y).1) ∧
          IsHolomorphicToZeroSet G hG hg hsm d hd χ ∧
          IsHolomorphicFromZeroSet G hG hg hsm d hd χ.symm ∧
          ∀ x : ComplexPoint Xsch, (χ (x ≫ e.hom)).1 = (ψ x).1 := by
    intro c
    obtain ⟨hcF, hhomc, hsmG, hptG, hzeroG, huniqG⟩ := hψresc (c : ℂ) c.ne_zero
    obtain ⟨χ, -, hχamb, hχholo, hχholoS, -, -⟩ :=
      universalCubicFiber_biholomorph_complexPoints ((c : ℂ) • F) hcF hhomc hsmG d hptG hB
    refine ⟨hcF, hhomc, hsmG, hptG, hzeroG, χ, hχamb, hχholo, hχholoS, fun x => ?_⟩
    exact huniqG χ hχamb (x ≫ e.hom)
  have h24 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom hH = hX := by
    have stepH : hH = (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom (Point.continuousMap ι)) 2).hom
        (rationalAlgebraicLineBundleFirstChernClass (standardProjectiveO1 5).1
          (hsep _) (standardProjectiveO1 5).2) := by
      show hyperplaneClass Hsch ι = _
      rw [hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass Hsch ι]
      exact (analyticTransport_rationalChernPullback (e := 4) (d := 5) ι (standardProjectiveO1 5).2 (hsep Hsch) (hsep _)).symm
    have stepX : hX = (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom (Point.continuousMap iX)) 2).hom
        (rationalAlgebraicLineBundleFirstChernClass (standardProjectiveO1 5).1
          (hsep _) (standardProjectiveO1 5).2) := by
      show hyperplaneClass Xsch iX = _
      rw [hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass Xsch iX]
      exact (analyticTransport_rationalChernPullback (e := 4) (d := 5) iX (standardProjectiveO1 5).2 (hsep Xsch) (hsep _)).symm
    have htop : TopCat.ofHom (Point.continuousMap φ.hom) ≫
        TopCat.ofHom (Point.continuousMap ι) = TopCat.ofHom (Point.continuousMap iX) := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      apply Over.OverMorphism.ext
      show (x.left ≫ φ.hom.left) ≫ ι.left = x.left ≫ iX.left
      rw [Category.assoc, h2φ]
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom hH
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
            (TopCat.ofHom (Point.continuousMap ι)) 2).hom
            (rationalAlgebraicLineBundleFirstChernClass (standardProjectiveO1 5).1
              (hsep _) (standardProjectiveO1 5).2)) := congrArg _ stepH
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap iX)) 2).hom
          (rationalAlgebraicLineBundleFirstChernClass (standardProjectiveO1 5).1
            (hsep _) (standardProjectiveO1 5).2) := by
          have hcomp := congrArg (fun φr => φr.hom
            (rationalAlgebraicLineBundleFirstChernClass (standardProjectiveO1 5).1
              (hsep _) (standardProjectiveO1 5).2))
            (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
              (TopCat.ofHom (Point.continuousMap φ.hom)) (TopCat.ofHom (Point.continuousMap ι)) 2)
          rw [htop] at hcomp
          exact hcomp.symm
      _ = hX := stepX.symm
  have h26 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom cH = cX := by
    -- Mirror h24: both Chern classes pull back from O(1) on P^5 along ι / iX.
    have stepHc : cH =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap ι)) 2).hom
          (algebraicLineBundleComplexFirstChern (standardProjectiveO1 5).1
            (standardProjectiveO1 5).2) :=
      (analyticTransport_complexChernPullback ι (standardProjectiveO1 5).2).symm
    have stepXc : cX =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap iX)) 2).hom
          (algebraicLineBundleComplexFirstChern (standardProjectiveO1 5).1
            (standardProjectiveO1 5).2) :=
      (analyticTransport_complexChernPullback iX (standardProjectiveO1 5).2).symm
    have htop : TopCat.ofHom (Point.continuousMap φ.hom) ≫
        TopCat.ofHom (Point.continuousMap ι) = TopCat.ofHom (Point.continuousMap iX) := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      apply Over.OverMorphism.ext
      show (x.left ≫ φ.hom.left) ≫ ι.left = x.left ≫ iX.left
      rw [Category.assoc, h2φ]
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom cH
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap ι)) 2).hom
            (algebraicLineBundleComplexFirstChern (standardProjectiveO1 5).1
              (standardProjectiveO1 5).2)) := congrArg _ stepHc
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap iX)) 2).hom
          (algebraicLineBundleComplexFirstChern (standardProjectiveO1 5).1
            (standardProjectiveO1 5).2) := by
          have hcomp := congrArg (fun φr => φr.hom
            (algebraicLineBundleComplexFirstChern (standardProjectiveO1 5).1
              (standardProjectiveO1 5).2))
            (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap φ.hom))
              (TopCat.ofHom (Point.continuousMap ι)) 2)
          rw [htop] at hcomp
          exact hcomp.symm
      _ = cX := stepXc.symm
  have hmapTop : TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩ ≫
      TopCat.ofHom (Point.continuousMap φ.hom) = TopCat.ofHom ⟨ηH, ηH.continuous⟩ := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    apply Over.OverMorphism.ext
    have hcompat := h8 (ψ.symm t)
    rw [ψ.apply_symm_apply] at hcompat
    exact hcompat.symm
  have h25 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 2).hom hX =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom ⟨ηH, ηH.continuous⟩) 2).hom hH := by
    have hcomp := congrArg (fun φr => φr.hom hH)
      (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) (TopCat.ofHom (Point.continuousMap φ.hom)) 2)
    rw [hmapTop] at hcomp
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 2).hom hX
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
            (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom hH) := congrArg _ h24.symm
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨ηH, ηH.continuous⟩) 2).hom hH := hcomp.symm
  have h27 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 2).hom cX =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨ηH, ηH.continuous⟩) 2).hom cH := by
    have hcomp := congrArg (fun φr => φr.hom cH)
      (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) (TopCat.ofHom (Point.continuousMap φ.hom)) 2)
    rw [hmapTop] at hcomp
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 2).hom cX
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom cH) := congrArg _ h26.symm
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨ηH, ηH.continuous⟩) 2).hom cH := hcomp.symm
  haveI hIsoF : IsIso (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) := ⟨⟨TopCat.ofHom ⟨ψ, ψ.continuous⟩,
    TopCat.hom_ext (ContinuousMap.ext fun a => ψ.apply_symm_apply a),
    TopCat.hom_ext (ContinuousMap.ext fun a => ψ.symm_apply_apply a)⟩⟩
  have hgraded : ∀ (K : Type) [Field K],
      (∀ k, IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) k)) ∧
      (∀ (p q : ℕ)
        (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p)
        (z : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q),
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
          (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) (p + q)).hom
          (GradedMonoid.GMul.mul
            (A := fun n => X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) a z) =
        GradedMonoid.GMul.mul
          (A := fun n => T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
            (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) p).hom a)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
            (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) q).hom z)) ∧
      ((TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 0).hom
        (GradedMonoid.GOne.one
          (A := fun n => X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)) =
        GradedMonoid.GOne.one
          (A := fun n => T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)) := by
    intro K _
    refine ⟨fun k => ?_, fun p q a z => ?_, ?_⟩
    · exact (inferInstance : IsIso ((TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
        (ModuleCat.of K K) k).map (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩).op))
    · exact (TopCat.singularCup_naturality _ K (λ_ _).inv (λ_ _).hom p q (p + q) rfl a z).symm
    · exact analyticTransport_unitPullback (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) K
  have h18 : ∀ n, IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
      (M := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n) :=
    fun n => (inferInstance : IsIso ((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) n).map
      (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩).op))
  have h19 : ∀ n, IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
      (M := ModuleCat.of ℂ (ULift.{0} ℂ)) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n) :=
    fun n => (inferInstance : IsIso ((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map
      (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩).op))
  have h22 : ∀ n (a : X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n).hom
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ X).1).hom
          ((rationalToComplexBettiCoefficients X).1.2.1 n
            (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ X).1).inv a))) =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ T).1).hom
        ((rationalToComplexBettiCoefficients T).1.2.1 n
          (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ T).1).inv
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
              (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n).hom a))) := by
    intro n a
    have hnatQ := (singularCochainULiftIso_naturality ℚ (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩)).2 n
    have hnatC := (singularCochainULiftIso_naturality ℂ (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩)).2 n
    have hcoeff := (singularCoefficientChange_naturality (algebraMap ℚ ℂ)
      (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩)).2 n
    have hjX : (rationalToComplexBettiCoefficients X).1.2.1 n =
        (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 n :=
      (rationalToComplexBettiCoefficients X).2.2.1 n
    have hjT : (rationalToComplexBettiCoefficients T).1.2.1 n =
        (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n :=
      (rationalToComplexBettiCoefficients T).2.2.1 n
    have step1 : (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).inv).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
            (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n).hom a) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n).hom
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ X).1).inv).hom a) := by
      apply (CategoryTheory.ConcreteCategory.bijective_of_isIso
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).hom)).injective
      have h := congrArg (fun φr => φr.hom
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ X).1).inv).hom a)) hnatQ
      simp only [CategoryTheory.ConcreteCategory.comp_apply] at h
      rw [CategoryTheory.Iso.inv_hom_id_apply] at h
      exact (CategoryTheory.Iso.inv_hom_id_apply _ _).trans h.symm
    have step2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n).hom
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ X).1).hom.hom
          ((rationalToComplexBettiCoefficients X).1.2.1 n
            ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ X).1).inv).hom a))) =
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ T).1).hom.hom
          ((rationalToComplexBettiCoefficients T).1.2.1 n
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
              (M := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n).hom
              ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
                (singularCochainULiftIso ℚ X).1).inv).hom a))) := by
      have hC := congrArg (fun φr => φr.hom
        ((rationalToComplexBettiCoefficients X).1.2.1 n
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ X).1).inv).hom a))) hnatC
      have hJ := congrArg (fun φr => φr.hom
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ X).1).inv).hom a)) hcoeff
      rw [hjX] at hC
      rw [hjX, hjT]
      exact hC.symm.trans (congrArg _ hJ.symm)
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n).hom
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ X).1).hom
            ((rationalToComplexBettiCoefficients X).1.2.1 n
              (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
                (singularCochainULiftIso ℚ X).1).inv a)))
        = ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ T).1).hom
            ((rationalToComplexBettiCoefficients T).1.2.1 n
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
                (M := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n).hom
                ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
                  (singularCochainULiftIso ℚ X).1).inv).hom a))) := step2
      _ = ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ T).1).hom
            ((rationalToComplexBettiCoefficients T).1.2.1 n
              ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
                (singularCochainULiftIso ℚ T).1).inv).hom
                ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
                  (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) n).hom a))) := by
          rw [step1]
  haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Xsch) :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
      (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint Xsch))
  haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint V) :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
      (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint V))
  haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Hsch) :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
      (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint Hsch))
  haveI : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).mapIso e).inv)
  have hpiecesE : ∀ p q : ℕ, Submodule.map
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap e.inv)) (p + q)).hom)
      ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Xsch)).2 p q) =
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint V)).2 p q :=
    fun p q => analyticTransport_hodgePiecesInv e.inv p q
  haveI : IsIso φ.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso φ).hom)
  have hpiecesPhi : ∀ p q : ℕ, Submodule.map
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap φ.hom)) (p + q)).hom)
      ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Hsch)).2 p q) =
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Xsch)).2 p q :=
    fun p q => analyticTransport_hodgePiecesInv φ.hom p q
  have h29 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 4).hom
        ((singularCohomologyCupPower X hX).1 2) =
      (singularCohomologyCupPower T
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨ηH, ηH.continuous⟩) 2).hom hH)).1 2 := by
    rw [analyticTransport_cupPowerTwo X hX, analyticTransport_cupPowerTwo T _, ← h25]
    exact (TopCat.singularCup_naturality _ ℚ (λ_ _).inv (λ_ _).hom 2 2 4 rfl hX hX).symm
  have h28 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨ηH, ηH.continuous⟩) 2).hom cH =
      -((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ T).1).hom
        ((rationalToComplexBettiCoefficients T).1.2.1 2
          (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ T).1).inv
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
              (TopCat.ofHom ⟨ηH, ηH.continuous⟩) 2).hom hH))) := hCTV
  have hφhomCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω (Point.continuousMap φ.hom) :=
    complexPoint_map_contMDiff Xsch Hsch φ.hom 4 4
  have hφinvCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω (Point.continuousMap φ.inv) :=
    complexPoint_map_contMDiff Hsch Xsch φ.inv 4 4
  haveI : IsIso φ.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso φ).hom)
  have hXX : Scheme.BirationalOver Xsch.hom Hsch.hom :=
    Scheme.Hom.birationalOver φ.hom.left Hsch.hom Xsch.hom (Over.w φ.hom)
  have hmapcomp : ∀ p q : ℕ, Submodule.map
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) (p + q)).hom)
      ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Xsch)).2 p q) =
      Submodule.map
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨ψ₀.symm, ψ₀.symm.continuous⟩) (p + q)).hom)
        (Submodule.map
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap e.inv)) (p + q)).hom)
          ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Xsch)).2 p q)) := by
    intro p q
    have htopEq : TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩ =
        TopCat.ofHom ⟨ψ₀.symm, ψ₀.symm.continuous⟩ ≫
          TopCat.ofHom (Point.continuousMap e.inv) := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro t
      rfl
    rw [htopEq, TopCat.singularCohomologyMap_comp]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  have h23eq := fun p q => (hmapcomp p q).trans
    ((congrArg (Submodule.map
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨ψ₀.symm, ψ₀.symm.continuous⟩) (p + q)).hom)) (hpiecesE p q)).trans
      (hPiecesV p q))
  haveI : IsIso (TopCat.ofHom (Point.continuousMap φ.hom)) := by
    have hIsoφ : IsIso (TopCat.ofHom (Point.continuousMap φ.hom)) := ⟨⟨TopCat.ofHom (Point.continuousMap φ.inv),
      by
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro x
        apply Over.OverMorphism.ext
        show (x.left ≫ φ.hom.left) ≫ φ.inv.left = x.left
        rw [Category.assoc, ← Over.comp_left, Iso.hom_inv_id]
        exact Category.comp_id _,
      by
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro x
        apply Over.OverMorphism.ext
        show (x.left ≫ φ.inv.left) ≫ φ.hom.left = x.left
        rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id]
        exact Category.comp_id _⟩⟩
    exact hIsoφ
  have h32 := analyticTransport_rankTransport (TopCat.ofHom (Point.continuousMap φ.hom)) hH hX _ _ h24
    (analyticTransport_liftedPiecesMap _ _ _ (hpiecesPhi 2 2))
  refine ⟨e, φ, ηH, ψ, ψ₀, hd, heHom_fst', h2φ, h3, hψamb, hψholo, hψholoS,
    fun x => rfl, h8, hresc, ?_⟩
  repeat intro
  letI : ChartedSpace (Fin 4 → ℂ) T := ηH.symm.chartedSpace
  have hdeck : ∀ z w : ComplexPoint Hsch, ηH.symm z = ηH.symm w →
      ∃ φ : ComplexPoint Hsch → ComplexPoint Hsch,
        ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω φ z ∧ φ z = w ∧
        ηH.symm ∘ φ =ᶠ[nhds z] ηH.symm :=
    fun z w h => ⟨id, contMDiffAt_id, ηH.symm.injective h, Filter.EventuallyEq.rfl⟩
  have hηsCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω ηH.symm :=
    ηH.symm.isLocalHomeomorph.contMDiff_chartedSpaceOfRightInverse
      (hg := ηH.symm.surjective.hasRightInverse.choose_spec) hdeck
  have hηCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω ηH := by
    intro y
    have hf := (ηH.symm.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceOfRightInverse
      (hg := ηH.symm.surjective.hasRightInverse.choose_spec) hdeck) (ηH y)
    have hloc := hf.contMDiffAt_localInverse
    rw [ηH.symm_apply_apply] at hloc
    apply hloc.congr_of_eventuallyEq
    have hev := hf.localInverse_eventuallyEq_right
    rw [ηH.symm_apply_apply] at hev
    have hmem : y ∈ hf.localInverse.source := by
      have h1 : ηH.symm (ηH y) ∈ hf.localInverse.source := hf.localInverse_mem_source
      rwa [ηH.symm_apply_apply] at h1
    filter_upwards [hf.localInverse_open_source.eventually_mem hmem, hev] with t ht ht2
    apply ηH.symm.injective
    rw [ηH.symm_apply_apply]
    exact ht2.symm
  have hψeq : ∀ x, ψ x = ηH.symm (Point.map φ.hom x) := by
    intro x
    apply ηH.injective
    rw [ηH.apply_symm_apply]
    apply Over.OverMorphism.ext
    show (ηH (ψ x)).left = x.left ≫ φ.hom.left
    exact h8 x
  have hψCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω ψ := by
    apply ContMDiff.congr (hηsCD.comp hφhomCD)
    intro x
    exact hψeq x
  have hψseq : ∀ t, ψ.symm t = Point.map φ.inv (ηH t) := by
    intro t
    apply ψ.injective
    rw [ψ.apply_symm_apply, hψeq]
    have hpt : Point.map φ.hom (Point.map φ.inv (ηH t)) = ηH t := by
      apply Over.OverMorphism.ext
      show ((ηH t).left ≫ φ.inv.left) ≫ φ.hom.left = (ηH t).left
      rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id]
      exact Category.comp_id _
    rw [hpt, ηH.symm_apply_apply]
  have hψsCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω ψ.symm := by
    apply ContMDiff.congr (hφinvCD.comp hηCD)
    intro t
    exact hψseq t
  haveI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω T :=
    ηH.symm.isLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
      (hg := ηH.symm.surjective.hasRightInverse.choose_spec) hdeck
  haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ T :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
      (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω T)
  exact ⟨hφhomCD, hφinvCD, hψCD, hψsCD, hηCD, hηsCD, hgraded ℚ, hgraded ℂ, h18, h19,
    fun n => (coefficient_map_natural_for_blowup _).1 n, fun n t => (coefficient_map_natural_for_blowup _).2.1 n t, h22, fun p q => h23eq p q, h24, h25, h26, h27, h28,
    h29, (by
      haveI : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 4) := (hgraded ℚ).1 4
      haveI : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 4) := (hgraded ℂ).1 4
      ext b
      constructor
      · rintro ⟨a, ha, rfl⟩
        let pullCoeff :=
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 4).hom
            (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
                (singularCochainULiftIso ℂ X).1).hom
              ((rationalToComplexBettiCoefficients X).1.2.1 4
                (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
                  (singularCochainULiftIso ℚ X).1).inv a)))
        have hinner : pullCoeff ∈
            Submodule.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 4).hom
              ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Xsch)).2 2 2) :=
          ⟨_, ha, rfl⟩
        have step1 : pullCoeff ∈ (deRhamClass (E := Fin 4 → ℂ) T).2 2 2 :=
          Eq.mp (congrArg (fun S => pullCoeff ∈ S) (h23eq 2 2)) hinner
        exact Eq.mp (congrArg (fun z => z ∈ (deRhamClass (E := Fin 4 → ℂ) T).2 2 2) (h22 4 a)) step1
      · intro hb
        obtain ⟨a, rfl⟩ := (CategoryTheory.ConcreteCategory.bijective_of_isIso
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
            (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 4)).surjective b
        refine ⟨a, ?_, rfl⟩
        let pullCoeff :=
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 4).hom
            (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
                (singularCochainULiftIso ℂ X).1).hom
              ((rationalToComplexBettiCoefficients X).1.2.1 4
                (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
                  (singularCochainULiftIso ℚ X).1).inv a)))
        have hb2 : pullCoeff ∈ (deRhamClass (E := Fin 4 → ℂ) T).2 2 2 :=
          Eq.mp (congrArg (fun z => z ∈ (deRhamClass (E := Fin 4 → ℂ) T).2 2 2) (h22 4 a).symm) hb
        have hb3 : pullCoeff ∈
            Submodule.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 4).hom
              ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Xsch)).2 2 2) :=
          Eq.mp (congrArg (fun S => pullCoeff ∈ S) (h23eq 2 2).symm) hb2
        obtain ⟨w, hw, hw2⟩ := hb3
        have hinj := (CategoryTheory.ConcreteCategory.bijective_of_isIso
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) 4)).injective
        exact Eq.mp (congrArg
          (fun z => z ∈ (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Xsch)).2 2 2)
          (hinj hw2)) hw),
    analyticTransport_rankTransport (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) hX _ _ _ h25
      (analyticTransport_liftedPiecesMap _ _ _ (h23eq 2 2)),
    h32.symm,
    fun hImp hrankX hbirX =>
      hImp (h32.mpr hrankX) ((Scheme.BirationalOver.symm hXX).trans hbirX)⟩

end HodgeAtoms
