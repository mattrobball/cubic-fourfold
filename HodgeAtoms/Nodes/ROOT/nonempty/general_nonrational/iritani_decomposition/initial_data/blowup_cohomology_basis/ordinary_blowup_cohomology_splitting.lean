module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import Hironaka.Scheme.Smooth.BlowUpSmooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
import Mathlib.Topology.JacobsonSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.hodge_cohomology_kappa.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.exceptional_class_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.exceptional_term_pullback_powers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.exceptional_term_gysin_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_graded_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.inactive_finite_product_scalar_extension_bijective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api

public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

section

attribute [local irreducible] Scheme.IdealSheafData.blowUp

/-- Ordinary blowup cohomology splitting over `ℂ`: for a smooth connected projective complex
variety `X` and a smooth connected closed subvariety `Z ⊂ X` of complex codimension `r ≥ 2`,
using the blowup `φ : X̃ = Bl_Z X → X`, exceptional divisor `D`, maps `j : D → X̃` and
`π : D → Z`, and exceptional hyperplane class `p = c₁(O_D(1))` from `blowup` and `master_data`,
the `ℂ`-linear map `H*(X(ℂ); ℂ) ⊕ ⨁_{ℓ=0}^{r-2} H*(Z(ℂ); ℂ) → H*(X̃(ℂ); ℂ)` sending
`(α, (β_ℓ))` to `φ* α + ∑_{ℓ=0}^{r-2} j_*(p^ℓ ∪ π* β_ℓ)` (mapping degree `k` in the `ℓ`-th
center summand to degree `k + 2(ℓ + 1)`) is a `ℂ`-linear isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting"]
theorem ordinary_blowup_cohomology_splitting
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir) :
    let blX := Nodes.ROOT.nonempty.general_nonrational.blowup X.scheme I
    let YX : Over Base := X.over
    let YZ : Over Base := Over.mk (I.subschemeι ≫ X.over.hom)
    let YB : Over Base := Over.mk (blX.2.1 ≫ X.over.hom)
    let YD : Over Base := Over.mk (blX.2.2.1.subschemeι ≫ YB.hom)
    let φOver : YB ⟶ YX := Over.homMk blX.2.1 rfl
    let jOver : YD ⟶ YB := Over.homMk blX.2.2.1.subschemeι rfl
    let πSch : blX.2.2.1.subscheme ⟶ I.subscheme :=
      blX.2.2.2.2.1.hom ≫ pullback.snd blX.2.1 I.subschemeι
    let πOver : YD ⟶ YZ := Over.homMk πSch (by
      change πSch ≫ (I.subschemeι ≫ X.over.hom) =
        blX.2.2.1.subschemeι ≫ blX.2.1 ≫ X.over.hom
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      simp [πSch, blX, Nodes.ROOT.nonempty.general_nonrational.blowup,
        Scheme.IdealSheafData.exceptionalDivisor])
    let TX := TopCat.of (ComplexPoint YX)
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let TB := TopCat.of (ComplexPoint YB)
    let φTop : TB ⟶ TX := TopCat.ofHom (Point.continuousMap φOver)
    let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let d := hKir.ordinaryDivisorDimension
    let n := hKir.ordinaryAmbientDimension
    letI : SmoothOfRelativeDimension d YD.hom := hKir.ordinaryDivisorSmooth
    letI : SmoothOfRelativeDimension n YB.hom := hKir.ordinaryAmbientSmooth
    letI : T2Space (ComplexPoint YD) := hKir.ordinaryDivisorHausdorff
    letI : T2Space (ComplexPoint YB) := hKir.ordinaryAmbientHausdorff
    letI : SecondCountableTopology (ComplexPoint YD) := hKir.ordinaryDivisorSecondCountable
    letI : SecondCountableTopology (ComplexPoint YB) := hKir.ordinaryAmbientSecondCountable
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective YB.hom := (blowup_projectivity (X := X.over) I).2
    letI : IsClosedImmersion jOver.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    letI : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace (X := YB)
    letI : CompactSpace (ComplexPoint YD) :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOver).compactSpace
    let orientedD := complexChartTauOrientation d (ComplexPoint YD)
    let orientedB := complexChartTauOrientation n (ComplexPoint YB)
    letI := orientedD.choose
    letI := orientedB.choose
    let oD := orientedD.choose_spec.choose
    let oB := orientedB.choose_spec.choose
    ∃ hDim : n = d + 1,
    let φStar : (⨁ k : ℕ, ↥(Hℂ TX k)) →ₗ[ℂ] (⨁ k : ℕ, ↥(Hℂ TB k)) :=
      DirectSum.lmap fun k =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) φTop k).hom
    let centerDegMap (ℓ : Fin (r - 1)) (k : ℕ) :
        ↥(Hℂ TZ k) →ₗ[ℂ] ↥(Hℂ TB (k + 2 * (ℓ.val + 1))) :=
      (bettiOrientedGysinPushforward ℂ (2 * d) (2 * n)
        (ComplexPoint YD) (ComplexPoint YB) oD oB jTop
        (2 * ℓ.val + k) (k + 2 * (ℓ.val + 1)) (by omega)).comp
        ((TD.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * ℓ.val) k (2 * ℓ.val + k) rfl
            ((singularCohomologyCupPower TD hKir.p).val ℓ.val)).comp
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) πTop k).hom)
    let centerMap (ℓ : Fin (r - 1)) :
        (⨁ k : ℕ, ↥(Hℂ TZ k)) →ₗ[ℂ] (⨁ k : ℕ, ↥(Hℂ TB k)) :=
      DirectSum.toModule ℂ ℕ (⨁ k : ℕ, ↥(Hℂ TB k)) fun k =>
        (DirectSum.lof ℂ ℕ (fun m => ↥(Hℂ TB m)) (k + 2 * (ℓ.val + 1))).comp
          (centerDegMap ℓ k)
    let splittingMap :
        ((⨁ k : ℕ, ↥(Hℂ TX k)) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, ↥(Hℂ TZ k))) →ₗ[ℂ]
          (⨁ k : ℕ, ↥(Hℂ TB k)) :=
      φStar.comp (LinearMap.fst ℂ _ _) +
        (DirectSum.toModule ℂ (Fin (r - 1)) (⨁ k : ℕ, ↥(Hℂ TB k)) centerMap).comp
          (LinearMap.snd ℂ _ _)
    ∃ e : ((⨁ k : ℕ, ↥(Hℂ TX k)) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, ↥(Hℂ TZ k))) ≃ₗ[ℂ]
        (⨁ k : ℕ, ↥(Hℂ TB k)),
      e.toLinearMap = splittingMap := by
  classical
  extract_lets blX YX YZ YB YD φOver jOver πSch πOver TX TZ TD TB φTop jTop πTop d n
    orientedD orientedB oD oB
  -- The statement's `n` and `d` are the smooth relative dimensions stored on `hKir`.
  have hDim : hKir.ordinaryAmbientDimension = hKir.ordinaryDivisorDimension + 1 :=
    (kirwanBasisImagesDimension X.over I r hr hcodim gKir hKir).2
  -- Relative dimension of `X`, the inequality `r ≤ n`, and relative dimension `n - r` of the center.
  have hGeom :
      SmoothOfRelativeDimension n X.over.hom ∧
      r ≤ n ∧
      SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom) := by
    obtain ⟨nX, hnX⟩ := Smooth.exists_smoothOfRelativeDimension (f := X.over.hom)
    haveI : SmoothOfRelativeDimension nX X.over.hom := hnX
    obtain ⟨dZ, hdZ⟩ :=
      Smooth.exists_smoothOfRelativeDimension (f := I.subschemeι ≫ X.over.hom)
    haveI : SmoothOfRelativeDimension dZ (I.subschemeι ≫ X.over.hom) := hdZ
    haveI : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.over.hom)
    obtain ⟨z, -, hz⟩ := nonempty_inter_closedPoints
      (Set.univ_nonempty : (Set.univ : Set I.subscheme).Nonempty)
      isOpen_univ.isLocallyClosed
    have hzcl : IsClosed ({z} : Set I.subscheme) := mem_closedPoints_iff.mp hz
    have hcohZ :=
      TauCeti.AlgebraicGeometry.coheight_eq_of_isClosed_of_smoothOfRelativeDimension
        (n := dZ) (I.subschemeι ≫ X.over.hom) hzcl
    have hclX : IsClosed ({I.subschemeι z} : Set X.scheme) := by
      rw [← Set.image_singleton]
      exact ((IsClosedImmersion.isClosedEmbedding I.subschemeι).isClosed_iff_image_isClosed).mp
        hzcl
    have hcohX :=
      TauCeti.AlgebraicGeometry.coheight_eq_of_isClosed_of_smoothOfRelativeDimension
        (n := nX) X.over.hom hclX
    obtain ⟨m, hm, hmr⟩ := hcodim z
    have hm_eq : m = dZ := by
      have : (m : ℕ∞) = dZ := by rw [hm, hcohZ]
      exact_mod_cast this
    have hsum : m + r = nX := by
      have : ((m + r : ℕ) : ℕ∞) = nX := by rw [hmr, hcohX]
      exact_mod_cast this
    have hle : r ≤ nX := by omega
    haveI : SmoothOfRelativeDimension (nX - r) (I.subschemeι ≫ X.over.hom) := by
      have hdZeq : dZ = nX - r := by omega
      rw [← hdZeq]
      exact hdZ
    haveI hBlX : SmoothOfRelativeDimension nX (I.blowUpπ ≫ X.over.hom) :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom nX r I hle
    haveI hBlN : SmoothOfRelativeDimension n
        (I.blowUpπ ≫ X.over.hom) :=
      hKir.ordinaryAmbientSmooth
    obtain ⟨ePt⟩ := (kirwanBasisImagesDimension X.over I r hr hcodim gKir hKir).1
    have hEq : nX = n :=
      @Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension
        nX n I.blowUp _
        (I.blowUpπ ≫ X.over.hom) hBlX hBlN
        (I.exceptionalDivisor.subschemeι ePt)
    have hZnX : SmoothOfRelativeDimension (nX - r) (I.subschemeι ≫ X.over.hom) := by
      have hdZeq : dZ = nX - r := by omega
      rw [← hdZeq]
      exact hdZ
    refine ⟨hEq ▸ hnX, hEq ▸ hle, ?_⟩
    have hsub : nX - r = n - r := by rw [hEq]
    exact hsub ▸ hZnX
  have hcodimK : topologicalKrullDim X.scheme =
      topologicalKrullDim I.subscheme + r := by
    haveI : IsProjective X.over.hom := X.projective
    haveI : SmoothOfRelativeDimension n X.over.hom := hGeom.1
    have hDimX : topologicalKrullDim X.scheme = n :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension X.over n
    haveI : IsProjective
        (Over.mk (I.subschemeι ≫ X.over.hom)).hom :=
      closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
    haveI : AlgebraicGeometry.IsIntegral (Over.mk (I.subschemeι ≫ X.over.hom)).left := by
      change AlgebraicGeometry.IsIntegral I.subscheme
      infer_instance
    haveI : SmoothOfRelativeDimension (n - r)
        (Over.mk (I.subschemeι ≫ X.over.hom)).hom := hGeom.2.2
    have hDimZ : topologicalKrullDim I.subscheme = (n - r) :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (Over.mk (I.subschemeι ≫ X.over.hom)) (n - r)
    rw [hDimX, hDimZ]
    exact_mod_cast (Nat.sub_add_cancel hGeom.2.1).symm
  refine ⟨hDim, ?_⟩
  extract_lets centerDegMap centerMap splittingMap
  have hbij : Function.Bijective splittingMap := by
    haveI : SmoothOfRelativeDimension n X.over.hom := hGeom.1
    haveI : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom) := hGeom.2.2
    haveI : IsProjective X.over.hom := X.projective
    haveI : ConnectedSpace X.scheme := inferInstance
    haveI : Nonempty I.subscheme := inferInstance
    haveI : ConnectedSpace I.subscheme := inferInstance
    -- `(d + 1) - 1` is definitionally `d`, so the divisor chart matches the rational bijection.
    haveI : SmoothOfRelativeDimension (d + 1) X.over.hom := by
      rw [← hDim]
      exact hGeom.1
    haveI : SmoothOfRelativeDimension ((d + 1) - r) (I.subschemeι ≫ X.over.hom) := by
      rw [← hDim]
      exact hGeom.2.2
    have hrn : r ≤ d + 1 := by
      rw [← hDim]
      exact hGeom.2.1
    haveI : T2Space (ComplexPoint YD) := hKir.ordinaryDivisorHausdorff
    haveI : T2Space (ComplexPoint YB) := hKir.ordinaryAmbientHausdorff
    haveI : SecondCountableTopology (ComplexPoint YD) := hKir.ordinaryDivisorSecondCountable
    letI : ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint YD) := orientedD.choose
    letI : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint YB) := orientedB.choose
    -- `(d + 1) - 1 = d`, so the divisor chart is already the one `underlying_q` asks for.
    -- The ambient chart is indexed by `n`, which equals `d + 1` only propositionally.
    let ambientPack :
        Σ' (c : ChartedSpace (Fin (2 * (d + 1)) → ℝ) (ComplexPoint YB)),
          TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * (d + 1)) → ℝ)
            (2 * (d + 1)) :=
      Eq.rec
        (motive := fun a _ =>
          Σ' (c : ChartedSpace (Fin (2 * a) → ℝ) (ComplexPoint YB)),
            TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * a) → ℝ) (2 * a))
        (⟨orientedB.choose, oB⟩ :
          Σ' (c : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint YB)),
            TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * n) → ℝ) (2 * n))
        hDim
    let YDq : Over Base :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.over.hom)
    let YBq : Over Base := Over.mk (I.blowUpπ ≫ X.over.hom)
    let jQ : YDq ⟶ YBq := Over.homMk I.exceptionalDivisor.subschemeι rfl
    haveI : IsClosedImmersion jQ.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    haveI : IsProjective YBq.hom :=
      (blowup_projectivity (X := X.over) I).2
    have hQ (k : ℤ) :=
      underlying_q_bijection_v1 (X := X.scheme) (fX := X.over.hom) (n := d + 1) (r := r) I
        hr hrn hcodimK
        (hT2D := hKir.ordinaryDivisorHausdorff)
        (hSCD := hKir.ordinaryDivisorSecondCountable)
        (hCompactD := (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jQ).compactSpace)
        orientedD.choose oD
        (hT2B := hKir.ordinaryAmbientHausdorff)
        (hCompactB := IsProjective.complexPoint_compactSpace (X := YBq))
        ambientPack.1 ambientPack.2
        k
    haveI : IsClosedImmersion jOver.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    haveI : IsProjective YB.hom :=
      (blowup_projectivity (X := X.over) I).2
    haveI : CompactSpace (ComplexPoint YD) :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOver).compactSpace
    haveI : CompactSpace (ComplexPoint YB) :=
      IsProjective.complexPoint_compactSpace (X := YB)
    letI : ChartedSpace (Fin (2 * (d + 1)) → ℝ) (ComplexPoint YB) := ambientPack.1
    have hDimnd : n = d + 1 := hDim
    haveI : SmoothOfRelativeDimension d YD.hom := hKir.ordinaryDivisorSmooth
    have hfinX : ∀ m : ℕ, FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj TX).homology m) := by
      intro m
      haveI : SmoothOfRelativeDimension n X.over.hom := hGeom.1
      haveI : T2Space (ComplexPoint YX) := IsProjective.complexPoint_t2Space (X := X.over)
      haveI : CompactSpace (ComplexPoint YX) :=
        IsProjective.complexPoint_compactSpace (X := X.over)
      haveI hman : IsManifold (modelWithCornersSelf ℝ (Fin n → ℂ)) ⊤ (ComplexPoint YX) := by
        have hmanC : IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ⊤ (ComplexPoint YX) :=
          ComplexPoint.isManifold_omega YX n
        exact IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hmanC
      exact finiteDimensional_singularHomology_of_compactManifold
        (modelWithCornersSelf ℝ (Fin n → ℂ)) m (ComplexPoint YX)
    have hfinZ : ∀ m : ℕ, FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj TZ).homology m) := by
      intro m
      haveI : SmoothOfRelativeDimension (n - r) YZ.hom := hGeom.2.2
      haveI : IsProjective YZ.hom :=
        closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
      haveI : T2Space (ComplexPoint YZ) :=
        IsProjective.complexPoint_t2Space (X := YZ)
      haveI : CompactSpace (ComplexPoint YZ) :=
        IsProjective.complexPoint_compactSpace (X := YZ)
      haveI hman : IsManifold (modelWithCornersSelf ℝ (Fin (n - r) → ℂ)) ⊤ (ComplexPoint YZ) := by
        have hmanC : IsManifold (modelWithCornersSelf ℂ (Fin (n - r) → ℂ)) ⊤ (ComplexPoint YZ) :=
          ComplexPoint.isManifold_omega YZ (n - r)
        exact IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hmanC
      exact finiteDimensional_singularHomology_of_compactManifold
        (modelWithCornersSelf ℝ (Fin (n - r) → ℂ)) m (ComplexPoint YZ)
    have hfinB : ∀ m : ℕ, FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj TB).homology m) := by
      intro m
      haveI : SmoothOfRelativeDimension n YB.hom := hKir.ordinaryAmbientSmooth
      haveI : IsProjective YB.hom :=
        (blowup_projectivity (X := X.over) I).2
      haveI : T2Space (ComplexPoint YB) := hKir.ordinaryAmbientHausdorff
      haveI : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace (X := YB)
      haveI hman : IsManifold (modelWithCornersSelf ℝ (Fin n → ℂ)) ⊤ (ComplexPoint YB) := by
        have hmanC : IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ⊤ (ComplexPoint YB) :=
          ComplexPoint.isManifold_omega YB n
        exact IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hmanC
      exact finiteDimensional_singularHomology_of_compactManifold
        (modelWithCornersSelf ℝ (Fin n → ℂ)) m (ComplexPoint YB)
    have hj_pull_gen : ∀ {S Tt : TopCat.{0}} (f : S ⟶ Tt) (n : ℕ)
        (b : Tt.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
        rationalToComplexCohomology S n
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) f n).hom b)
          = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) f n).hom
              (rationalToComplexCohomology Tt n b) := by
      intro S Tt f n b
      have h := ConcreteCategory.congr_hom ((rationalToComplex_pullback_cup_unit f).1 n) b
      simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at h
      simp only [rationalToComplexCohomology_apply]
      exact h
    let OmDq := gKir.ordinaryCartier.toInvertibleSheaf
    let ODq := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual OmDq
    let O1q := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        I.exceptionalDivisor.subschemeι).obj ODq)
    let pQv1 : Cohomology ℚ TD 2 :=
      (integralToRationalCohomology TD 2)
        (algebraicLineBundleFirstChernClass YD d O1q)
    let pPow : ∀ s : ℕ, Cohomology ℚ TD (2 * (s + 1)) :=
      fun s => Nat.rec
        (motive := fun s => Cohomology ℚ TD (2 * (s + 1)))
        pQv1
        (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev pQv1)
        s
    let G : ∀ (a : ℕ),
        (Σ' (c : ChartedSpace (Fin (2 * a) → ℝ) (ComplexPoint YB)),
          TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * a) → ℝ) (2 * a)) →
        ∀ (m s : ℕ), m + 2 * a = s + 2 * d →
          (↥(Hℂ TD m) →ₗ[ℂ] ↥(Hℂ TB s)) :=
      fun a q m s hs =>
        @bettiOrientedGysinPushforward ℂ _ (2 * d) (2 * a)
          (ComplexPoint YD) (ComplexPoint YB) _ _ orientedD.choose _
          _ _ q.1 _ oD q.2 jTop m s hs
    have hGtransport : ∀ {a b m m' s s' : ℕ} (e : a = b) (u : m = m') (v : s = s')
        (q : Σ' (c : ChartedSpace (Fin (2 * a) → ℝ) (ComplexPoint YB)),
          TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * a) → ℝ) (2 * a))
        (hs : m + 2 * a = s + 2 * d) (hs' : m' + 2 * b = s' + 2 * d)
        (x : ↥(Hℂ TD m)),
        G b (Eq.rec
            (motive := fun c _ => Σ' (cc : ChartedSpace (Fin (2 * c) → ℝ) (ComplexPoint YB)),
              TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * c) → ℝ) (2 * c)) q e)
          m' s' hs' (Eq.mp (congrArg (fun j => ↥(Hℂ TD j)) u) x)
          = LinearEquiv.cast (R := ℂ) (M := fun j => ↥(Hℂ TB j)) v (G a q m s hs x) := by
      intro a b m m' s s' e u v q hs hs' x
      subst e
      subst u
      subst v
      rfl
    refine ordinaryBlowupGradedAssembly (R := ℂ) (r := r)
      (X := fun k => ↥(Hℂ TX k)) (Z := fun k => ↥(Hℂ TZ k)) (B := fun k => ↥(Hℂ TB k))
      (fun k => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) φTop k).hom)
      centerDegMap ?_
    intro t
    let classOnDOf : ∀ (ℓ : Fin (r - 1)) (_h : 2 * ℓ.val + 2 ≤ t)
        (β : Cohomology ℚ TZ (t - 2 * ℓ.val - 2)), Cohomology ℚ TD (t - 2) :=
      fun ℓ _h β =>
        let βD : Cohomology ℚ TD (t - 2 * ℓ.val - 2) :=
          cohomologyMap ℚ (t - 2 * ℓ.val - 2) πTop β
        if hl : ℓ.val = 0 then
          Eq.mp (by
            have hd : t - 2 * ℓ.val - 2 = t - 2 := by omega
            rw [hd]) βD
        else
          let pow : Cohomology ℚ TD (2 * ℓ.val) :=
            Eq.mp (by
              have hl0 : 1 ≤ ℓ.val := by omega
              have hcast : 2 * ((ℓ.val - 1) + 1) = 2 * ℓ.val := by omega
              exact congrArg (fun j => (Cohomology ℚ TD j : Type)) hcast)
              (pPow (ℓ.val - 1))
          Eq.mp (by
            have hcup : 2 * ℓ.val + (t - 2 * ℓ.val - 2) = t - 2 := by omega
            exact congrArg (fun j => (Cohomology ℚ TD j : Type)) hcup)
            (rationalCohomologyCupOnHC TD (2 * ℓ.val) (t - 2 * ℓ.val - 2) pow βD)
    let gysinQ : ∀ (hdeg : 2 ≤ t) (γ : Cohomology ℚ TD (t - 2)),
        Cohomology ℚ TB t :=
      fun hdeg γ =>
        Eq.mp (by
          have hm : (0 : ℤ) ≤ (t - 2 : ℤ) := by omega
          have htarget : (0 : ℤ) ≤ (t - 2 : ℤ) -
              (((2 * d : ℕ) : ℤ) - ((2 * (d + 1) : ℕ) : ℤ)) := by omega
          have hout : (((t - 2 : ℤ) -
              (((2 * d : ℕ) : ℤ) - ((2 * (d + 1) : ℕ) : ℤ))).toNat) = t := by omega
          simp only [dite_eq_left htarget, hout, TB])
          (complexOrientedGysinPushforward ℚ (2 * d) (2 * (d + 1))
            (ComplexPoint YD) (ComplexPoint YB) oD ambientPack.2 jTop (t - 2 : ℤ)
            (Eq.mp (by
              have hm : (0 : ℤ) ≤ (t - 2 : ℤ) := by omega
              have hin : ((t - 2 : ℤ).toNat) = t - 2 := by omega
              simp only [dite_eq_left hm, hin, TD]) γ))
    let termQ : ∀ ℓ : Fin (r - 1),
        (if 2 * ℓ.val + 2 ≤ t then ↥(Cohomology ℚ TZ (t - 2 * ℓ.val - 2)) else PUnit) →
          ↥(Cohomology ℚ TB t) :=
      fun ℓ w => if h : 2 * ℓ.val + 2 ≤ t then
        gysinQ (by omega) (classOnDOf ℓ h (Eq.mp (dite_eq_left h) w)) else 0
    let uQ : ↥(Cohomology ℚ TX t) → ↥(Cohomology ℚ TB t) :=
      fun x => cohomologyMap ℚ t φTop x
    let termCfun : ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        ↥(Hℂ TZ (t - 2 * i.val.val - 2)) →ₗ[ℂ] ↥(Hℂ TB t) :=
      fun i => (LinearEquiv.cast (R := ℂ) (M := fun m => ↥(Hℂ TB m))
        (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
          have hi := i.property; omega)).toLinearMap.comp
        (centerDegMap i.val (t - 2 * i.val.val - 2))
    have hinact : ∃ F : (↥(Hℂ TX t) × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        ↥(Hℂ TZ (t - 2 * i.val.val - 2))) →ₗ[ℂ] ↥(Hℂ TB t),
        Function.Bijective F ∧ ∀ (a : ↥(Hℂ TX t))
          (z : ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
            ↥(Hℂ TZ (t - 2 * i.val.val - 2))),
          F (a, z) = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) φTop t).hom a +
            ∑ i, termCfun i (z i) := by
      refine inactiveFiniteProductScalarExtension_bijective
        (P := fun ℓ : Fin (r - 1) => 2 * ℓ.val + 2 ≤ t)
        (ZQ := fun ℓ => ↥(Cohomology ℚ TZ (t - 2 * ℓ.val - 2)))
        (ZC := fun ℓ => ↥(Hℂ TZ (t - 2 * ℓ.val - 2)))
        (hodgeRationalTensorComplexEquiv TX t hfinX)
        (fun i => hodgeRationalTensorComplexEquiv TZ (t - 2 * i.val.val - 2) hfinZ)
        (hodgeRationalTensorComplexEquiv TB t hfinB)
        uQ termQ ?_ ?_
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) φTop t).hom
        termCfun ?_ ?_
      · intro ℓ h w
        show (if h' : 2 * ℓ.val + 2 ≤ t then
            gysinQ (by omega) (classOnDOf ℓ h' (Eq.mp (dite_eq_left h') w)) else 0) = 0
        rw [dite_eq_right h]
      · have hQbij := hQ (Int.ofNat t)
        dsimp only at hQbij
        exact hQbij.1
      · intro x
        simp only [hodgeRationalTensorComplexEquiv_tmul, one_smul]
        show rationalToComplexCohomology TB t
            ((cochainModelComparison ℚ TB t).hom (cohomologyMap ℚ t φTop x)) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) φTop t).hom
            (rationalToComplexCohomology TX t ((cochainModelComparison ℚ TX t).hom x))
        rw [rationalCochainModelComparison_naturality]
        exact hj_pull_gen φTop t _
      · intro ℓ h w
        have hle : 2 * ℓ.val + 2 ≤ t := h
        set β := Eq.mp (dite_eq_left h) w with hβdef
        simp only [hodgeRationalTensorComplexEquiv_tmul, one_smul]
        have hterm_eq : termQ ℓ w =
            gysinQ (by omega) (classOnDOf ℓ hle β) := by
          show (if h' : 2 * ℓ.val + 2 ≤ t then
              gysinQ (by omega) (classOnDOf ℓ h' (Eq.mp (dite_eq_left h') w)) else 0) = _
          rw [dite_eq_left hle, hβdef]
        rw [hterm_eq]
        have hgys := exceptionalTermGysinPushforward (dR := 2 * d) (nR := 2 * (d + 1))
          oD ambientPack.2 (by omega) jTop t (by omega) (classOnDOf ℓ hle β)
        have hpull := exceptionalTermPullbackPowers (π := πTop) _ hKir.p
          (exceptionalRationalP_toComplex_eq_kirwanP gKir hKir)
          ℓ.val (t - 2 * ℓ.val - 2) t rfl hle β
        calc rationalToComplexCohomology TB t
              ((cochainModelComparison ℚ TB t).hom
                (gysinQ (by omega) (classOnDOf ℓ hle β)))
            = bettiOrientedGysinPushforward ℂ (2 * d) (2 * (d + 1))
                (ComplexPoint YD) (ComplexPoint YB) oD ambientPack.2 jTop
                (t - 2) t (by omega)
                (rationalToComplexCohomology TD (t - 2)
                  ((cochainModelComparison ℚ TD (t - 2)).hom (classOnDOf ℓ hle β))) := hgys
          _ = bettiOrientedGysinPushforward ℂ (2 * d) (2 * (d + 1))
                (ComplexPoint YD) (ComplexPoint YB) oD ambientPack.2 jTop
                (t - 2) t (by omega)
                (Eq.mp (congrArg (fun n => ↥(Hℂ TD n))
                    (show 2 * ℓ.val + (t - 2 * ℓ.val - 2) = t - 2 by omega))
                  (((TD.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * ℓ.val)
                      (t - 2 * ℓ.val - 2) (2 * ℓ.val + (t - 2 * ℓ.val - 2)) rfl
                      ((singularCohomologyCupPower TD hKir.p).val ℓ.val))
                    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                        (M := ModuleCat.of ℂ ℂ) πTop (t - 2 * ℓ.val - 2)).hom
                      (rationalToComplexCohomology TZ (t - 2 * ℓ.val - 2)
                        ((cochainModelComparison ℚ TZ (t - 2 * ℓ.val - 2)).hom β)))))) :=
              congrArg _ hpull
          _ = termCfun ⟨ℓ, h⟩
                (rationalToComplexCohomology TZ (t - 2 * ℓ.val - 2)
                  ((cochainModelComparison ℚ TZ (t - 2 * ℓ.val - 2)).hom β)) :=
              hGtransport (a := n) (b := d + 1)
                (m := 2 * ℓ.val + (t - 2 * ℓ.val - 2)) (m' := t - 2)
                (s := (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) (s' := t)
                hDimnd
                (show 2 * ℓ.val + (t - 2 * ℓ.val - 2) = t - 2 by omega)
                (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by omega)
                ⟨orientedB.choose, oB⟩
                (show 2 * ℓ.val + (t - 2 * ℓ.val - 2) + 2 * n =
                    (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) + 2 * d by omega)
                (show (t - 2) + 2 * (d + 1) = t + 2 * d by omega)
                (((TD.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * ℓ.val)
                    (t - 2 * ℓ.val - 2) (2 * ℓ.val + (t - 2 * ℓ.val - 2)) rfl
                    ((singularCohomologyCupPower TD hKir.p).val ℓ.val))
                  ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                      (M := ModuleCat.of ℂ ℂ) πTop (t - 2 * ℓ.val - 2)).hom
                    (rationalToComplexCohomology TZ (t - 2 * ℓ.val - 2)
                      ((cochainModelComparison ℚ TZ (t - 2 * ℓ.val - 2)).hom β)))))
    obtain ⟨F, hFbij, hFform⟩ := hinact
    refine ⟨F, hFbij, fun a z => ?_⟩
    rw [hFform a z]
    simp only [termCfun, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact ⟨LinearEquiv.ofBijective splittingMap hbij, rfl⟩

end

end HodgeAtoms
