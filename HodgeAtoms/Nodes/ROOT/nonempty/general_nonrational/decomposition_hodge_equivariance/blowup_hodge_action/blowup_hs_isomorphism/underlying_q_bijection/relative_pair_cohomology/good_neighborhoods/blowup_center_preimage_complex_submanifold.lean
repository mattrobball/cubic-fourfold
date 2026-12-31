module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Manifold.Submanifold.Defs
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import Hironaka.Scheme.BlowUp.ProductCenter
import Hironaka.Scheme.Snc.RelativeDimensionConstant
import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedCP4Chart
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.relative_dimension_d_pure_affine_charts.nonempty_affine_opens_pure_dimension_d_public.irreducible_pure_dimensional_of_topologicalKrullDim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_smoothness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.projectivity_over_C
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The analytic complex points of the blow-up of `X` along the center `I.subscheme`
(`hblowup` : `φ` is the blow-up along `I`) are smooth, and the inverse image of the
center is a closed complex submanifold. -/
@[blueprint "blowup_center_preimage_complex_submanifold"]
theorem blowup_center_preimage_complex_submanifold
    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X) (I : X.left.IdealSheafData)
    (hXsmooth : AlgebraicGeometry.Smooth X.hom)
    (hXconnected : _root_.IsConnected (Set.univ : Set X.left))
    (hXprojective : IsProjective X.hom)
    (hZsmooth : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom))
    (hZconnected : _root_.IsConnected (Set.univ : Set I.subscheme))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r)
    (hblowup : AlgebraicGeometry.IsBlowUp I φ.left) :
    let Z : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.subschemeι ≫ X.hom)
    let i : Z ⟶ X := Over.homMk I.subschemeι rfl
    let zPoints : Set (AlgebraicGeometry.ComplexPoint X) :=
      Set.range (AlgebraicGeometry.Point.map i)
    let dPoints : Set (AlgebraicGeometry.ComplexPoint B) :=
      (AlgebraicGeometry.Point.map φ) ⁻¹' zPoints
    ∃ (n : ℕ) (hBchart : ChartedSpace (Fin n → ℂ) (AlgebraicGeometry.ComplexPoint B)),
      letI := hBchart
      IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞)
          (AlgebraicGeometry.ComplexPoint B) ∧
        @T2Space (AlgebraicGeometry.ComplexPoint B) Point.analyticTopology ∧
        CompactSpace (AlgebraicGeometry.ComplexPoint B) ∧
        SecondCountableTopology (AlgebraicGeometry.ComplexPoint B) ∧
        Manifold.IsClosedSubmanifold
          (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) dPoints 1 := by
  intro Z i zPoints dPoints
  let : ConnectedSpace X.left := connectedSpace_iff_univ.mpr hXconnected
  let : ConnectedSpace I.subscheme := connectedSpace_iff_univ.mpr hZconnected
  let : IrreducibleSpace X.left := irreducibleSpace_of_smooth_connectedSpace X.hom
  let : IrreducibleSpace I.subscheme :=
    irreducibleSpace_of_smooth_connectedSpace (I.subschemeι ≫ X.hom)
  let : AlgebraicGeometry.IsReduced X.left := isReduced_of_smooth X.hom
  let : AlgebraicGeometry.IsReduced I.subscheme := isReduced_of_smooth (I.subschemeι ≫ X.hom)
  let : AlgebraicGeometry.IsIntegral X.left :=
    AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced X.left
  let : AlgebraicGeometry.IsIntegral I.subscheme :=
    AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced I.subscheme
  obtain ⟨n, hn⟩ := exists_smoothOfRelativeDimension_of_preconnectedSpace X.hom
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_of_preconnectedSpace (I.subschemeι ≫ X.hom)
  have hXdim := Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom n
  have hZdim := Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (I.subschemeι ≫ X.hom) d
  rw [hXdim, hZdim] at hcodim
  have hnr : n = d + r := by exact_mod_cast hcodim
  have hI : I ≠ ⊥ := by
    intro h
    let := (Scheme.isIso_subschemeι_iff_eq_bot I).mpr h
    have heq := IsHomeomorph.topologicalKrullDim_eq _ I.subschemeι.homeomorph.isHomeomorph
    rw [hXdim, hZdim] at heq
    have : d = n := by exact_mod_cast heq
    omega
  have hsub : d = n - r := by omega
  subst d
  let V : SmoothProjectiveComplexVariety := { scheme := X.left, structureMap := X.hom }
  obtain ⟨_, hWs, _, _, hYint, hWint, hYdim, hWdim, _⟩ :=
    exceptionalDivisorSubmanifold V n r hXdim I hZdim hr (by omega) hI
  rw [Hironaka.Resolution.exceptionalDivisor_eq_comap] at hWs hWint hWdim
  -- Transfer the canonical exceptional divisor to the given blowup over X.
  obtain ⟨e, he, _⟩ := hblowup.exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp I)
  have he' : e.inv ≫ φ.left = I.blowUpπ := by rw [← he, e.inv_hom_id_assoc]
  let D := I.comap I.blowUpπ
  let W : Over (Spec (CommRingCat.of ℂ)) := Over.mk (D.subschemeι ≫ I.blowUpπ ≫ X.hom)
  let j : W ⟶ B := Over.homMk (D.subschemeι ≫ e.inv) (by
    show (D.subschemeι ≫ e.inv) ≫ B.hom = D.subschemeι ≫ I.blowUpπ ≫ X.hom
    rw [Category.assoc, ← φ.w, ← Category.assoc e.inv, he'])
  have hj : j.left ≫ φ.left = D.subschemeι ≫ I.blowUpπ := by
    exact (Category.assoc _ _ _).trans (congrArg (D.subschemeι ≫ ·) he')
  let : AlgebraicGeometry.Smooth B.hom := blowup_smoothness φ I hXsmooth hZsmooth hblowup
  let : IsProjective B.hom := by
    rw [← φ.w]
    exact projectivity_over_C X.hom I φ.left hblowup
  let : AlgebraicGeometry.Smooth W.hom := hWs
  let : IsClosedImmersion j.left :=
    inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ e.inv))
  have hBir : IrreducibleSpace B.left := e.schemeIsoToHomeo.irreducibleSpace_iff.mpr
    (AlgebraicGeometry.irreducibleSpace_of_isIntegral I.blowUp)
  have hBdim := (IsHomeomorph.topologicalKrullDim_eq _ e.schemeIsoToHomeo.isHomeomorph).trans hYdim
  have hBpure := irreducible_pure_dimensional_of_topologicalKrullDim B.left n hBir hBdim
  have hWpure := irreducible_pure_dimensional_of_topologicalKrullDim W.left (n - 1)
    (AlgebraicGeometry.irreducibleSpace_of_isIntegral D.subscheme) hWdim
  -- On complex points the pullback square identifies the image with the full preimage.
  have hset : dPoints = Set.range (Point.map j) := by
    have hp := (AlgebraicGeometry.Scheme.IdealSheafData.isPullback_comap_subschemeι I) I.blowUpπ
    ext b
    constructor
    · rintro ⟨z, hz⟩
      have hzb : z.left ≫ I.subschemeι = b.left ≫ φ.left :=
        congrArg (fun p : ComplexPoint X => p.left) hz
      have hsq : (b.left ≫ e.hom) ≫ I.blowUpπ = z.left ≫ I.subschemeι := by
        rw [Category.assoc, he, hzb]
      let u := hp.lift (b.left ≫ e.hom) z.left hsq
      have hu : u ≫ D.subschemeι = b.left ≫ e.hom := hp.lift_fst _ _ hsq
      have hub : u ≫ j.left = b.left := by
        calc
          _ = (u ≫ D.subschemeι) ≫ e.inv := (Category.assoc _ _ _).symm
          _ = _ := by rw [hu, Category.assoc, e.hom_inv_id, Category.comp_id]
      have hw : u ≫ W.hom = (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).hom := by
        rw [← j.w, ← Category.assoc, hub, b.w]
      exact ⟨Over.homMk u hw, by apply Over.OverMorphism.ext; exact hub⟩
    · rintro ⟨w, rfl⟩
      let q := D.subschemeMap I I.blowUpπ (I.le_map_comap I.blowUpπ)
      have hq : q ≫ I.subschemeι = D.subschemeι ≫ I.blowUpπ := hp.w.symm
      let k : W ⟶ Z := Over.homMk q (by
        show q ≫ I.subschemeι ≫ X.hom = D.subschemeι ≫ I.blowUpπ ≫ X.hom
        rw [← Category.assoc, hq, Category.assoc])
      have hki : k ≫ i = j ≫ φ := by
        apply Over.OverMorphism.ext
        exact hq.trans hj.symm
      exact ⟨Point.map k w, by rw [← Point.map_comp_apply, hki, Point.map_comp_apply]⟩
  obtain ⟨hT, hSC, _, _, _, ⟨_, _, chart, ⟨hM, _, _, hS, _, _, _, _, _, _, _, _, hcompact⟩⟩⟩ :=
    closed_immersion_submanifold B W j n 1 (by omega) hBpure hWpure
  refine ⟨n, chart, hM, hT, hcompact.1, hSC, ?_⟩
  rw [hset]
  exact hS

end HodgeAtoms
