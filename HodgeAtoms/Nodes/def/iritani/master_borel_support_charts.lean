module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani_z_times_p1_strict_transform_closed_immersion
import HodgeAtoms.Nodes.«def».iritani_z_times_p1_strict_transform_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.smooth_center_uniform_codimension_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.scheme_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.product_projective_line_smooth_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.center_ideal
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.«def».projective_variety.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.action_holomorphic
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import TauCeti.CategoryTheory.EquivalenceRelation
import Hironaka.Scheme.BlowUp.InvertibleSheaf

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- The strict transform of the center times the projective line and the compact complex
finite-stage manifolds used to construct the three supported pushforwards. -/
@[blueprint "master_borel_support_charts"]
theorem masterBorelSupportCharts
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    let ZP := Z ⊗ Pline
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI := projectiveLineScalingProductAction Z
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint ZP) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint ZP) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul ZP
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let p := ProjectiveSpace.toBase (Fin 2) S
    let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left
    have hzero : zero ≫ p = 𝟙 S :=
      (scalingActionEndpoint (B := S) (0 : Fin 2)).w
    letI : IsClosedImmersion zero :=
      isClosedImmersion_of_comp_eq_id p zero hzero
    let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
      X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim zero hzero
    let sliceX : X.left ⟶ pullback X.hom p :=
      pullback.lift (𝟙 X.left) (X.hom ≫ zero) (by
        rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let Cprov : (X ⊗ Pline).left.IdealSheafData :=
      I.comap (pullback.fst X.hom p) ⊔ sliceX.ker
    let pr1 : ZP ⟶ Z := Over.homMk maps.2 (by
      exact (fst Z Pline).w)
    ∃ (d : ℕ) (hC : Cprov = C[X,I])
      (hiw : (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans (masterBlowup_left X I).symm)) ≫ W.hom = ZP.hom),
      let i : ZP ⟶ W := Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans (masterBlowup_left X I).symm)) hiw
      (∀ (t : ℂˣ) (p : ComplexPoint ZP), Point.continuousMap i (t • p) =
        t • Point.continuousMap i p) ∧
      (∀ (t : ℂˣ) (p : ComplexPoint ZP),
        Point.continuousMap pr1 (t • p) =
          t • Point.continuousMap pr1 p) ∧
      ∃ (smoothX : SmoothOfRelativeDimension (d + r) X.hom)
        (smoothXt : SmoothOfRelativeDimension (d + r) Xt.hom)
        (smoothZP : SmoothOfRelativeDimension (d + 1) ZP.hom)
        (smoothW : SmoothOfRelativeDimension (d + r + 1) W.hom),
      letI := smoothX
      letI := smoothXt
      letI := smoothZP
      letI := smoothW
      BorelStageComplexManifolds (ComplexPoint X) (d + r) ∧
      BorelStageComplexManifolds (ComplexPoint Xt) (d + r) ∧
      BorelStageComplexManifolds (ComplexPoint ZP) (d + 1) ∧
      BorelStageComplexManifolds (ComplexPoint W) (d + r + 1) := by
  dsimp only
  let W := W[X,I]
  let Xt := Bl[X,I]
  let Z := Z[X,I]
  let ZP := Z ⊗ Pline
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI := projectiveLineScalingProductAction Z
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint ZP) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint ZP) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul ZP
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  let p := ProjectiveSpace.toBase (Fin 2) S
  let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hzero : zero ≫ p = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  letI : IsClosedImmersion zero := isClosedImmersion_of_comp_eq_id p zero hzero
  let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
    X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim zero hzero
  let sliceX : X.left ⟶ pullback X.hom p :=
    pullback.lift (𝟙 X.left) (X.hom ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  let Cprov : (X ⊗ Pline).left.IdealSheafData :=
    I.comap (pullback.fst X.hom p) ⊔ sliceX.ker
  let pr1 : ZP ⟶ Z := Over.homMk maps.2 (by exact (fst Z Pline).w)
  let jOver : Z ⊗ 𝟙_ (Over S) ⟶ X ⊗ Pline :=
    (Over.homMk I.subschemeι rfl : Z ⟶ X) ⊗ₘ
      scalingActionEndpoint (B := S) (0 : Fin 2)
  have hC : Cprov = masterBlowupCentre X I := by
    have hN : Cprov = jOver.left.ker := by
      exact (normalSummandWeightsCenterIdeal X I).symm
    have hfst : ((ρ_ Z).inv.left ≫ jOver.left) ≫ pullback.fst X.hom p =
        I.subschemeι := by
      change ((ρ_ Z).inv ≫ jOver ≫ fst X Pline).left = I.subschemeι
      have h : (ρ_ Z).inv ≫ jOver ≫ fst X Pline =
          (Over.homMk I.subschemeι rfl : Z ⟶ X) := by
        simp [jOver]
      exact congrArg CommaMorphism.left h
    have hsnd : ((ρ_ Z).inv.left ≫ jOver.left) ≫ pullback.snd X.hom p =
        I.subschemeι ≫ X.hom ≫ zero := by
      change ((ρ_ Z).inv ≫ jOver ≫ snd X Pline).left = _
      have h : (ρ_ Z).inv ≫ jOver ≫ snd X Pline =
          toUnit Z ≫ scalingActionEndpoint (B := S) (0 : Fin 2) := by
        simp [jOver]
      have h' := congrArg CommaMorphism.left h
      simpa [Z, Category.assoc] using h'
    have hji : (ρ_ Z).inv.left ≫ jOver.left =
        (masterBlowupCentreSubschemeIso X I).hom ≫
          (masterBlowupCentre X I).subschemeι := by
      apply pullback.hom_ext
      · calc
          _ ≫ pullback.fst X.hom p = I.subschemeι := hfst
          _ = (masterBlowupCentreSubschemeIso X I).hom ≫
              (masterBlowupCentre X I).subschemeι ≫ pullback.fst X.hom p := by
                change I.subschemeι =
                  (masterBlowupCentreSubschemeIso X I).hom ≫
                    (masterBlowupCentre X I).subschemeι ≫ (fst X Pline).left
                exact (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X I).symm
      · calc
          _ ≫ pullback.snd X.hom p = I.subschemeι ≫ X.hom ≫ zero := hsnd
          _ = (masterBlowupCentreSubschemeIso X I).hom ≫
              (masterBlowupCentre X I).subschemeι ≫ pullback.snd X.hom p := by
                change I.subschemeι ≫ X.hom ≫ zero =
                  (masterBlowupCentreSubschemeIso X I).hom ≫
                    (masterBlowupCentre X I).subschemeι ≫ (snd X Pline).left
                exact (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X I).symm
    have hker := congrArg Scheme.Hom.ker hji
    rw [Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_subschemeι] at hker
    exact hN.trans hker
  let Y := X ⊗ Pline
  let C := masterBlowupCentre X I
  have tr (J K : Y.left.IdealSheafData) (e : J = K) :
      eqToHom (congrArg Scheme.IdealSheafData.blowUp e) ≫ K.blowUpπ = J.blowUpπ := by
    subst K
    simp
  have hCπ : eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) ≫ C.blowUpπ =
      Cprov.blowUpπ := tr Cprov C hC
  have heq :
      eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm) ≫ eqToHom (masterBlowup_left X I) =
        eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) := by
    rw [eqToHom_trans]
  let jP : ZP ⟶ Y :=
    Over.homMk
      (pullback.map (I.subschemeι ≫ X.hom) p X.hom p I.subschemeι
        (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp))
      (by
        change pullback.map (I.subschemeι ≫ X.hom) p X.hom p I.subschemeι
            (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp) ≫
            (pullback.fst X.hom p ≫ X.hom) =
          pullback.fst (I.subschemeι ≫ X.hom) p ≫ (I.subschemeι ≫ X.hom)
        calc
          _ = (pullback.map (I.subschemeι ≫ X.hom) p X.hom p I.subschemeι
              (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp) ≫
              pullback.fst X.hom p) ≫ X.hom := by simp [Category.assoc]
          _ = (pullback.fst (I.subschemeι ≫ X.hom) p ≫ I.subschemeι) ≫ X.hom := by
                simp [Category.assoc]
          _ = pullback.fst (I.subschemeι ≫ X.hom) p ≫
                (I.subschemeι ≫ X.hom) := by simp [Category.assoc])
  letI : ModObj (Grp.X T) Y :=
    projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have hmaps : maps.1 ≫ Cprov.blowUpπ = jP.left := by
    have h := (HodgeAtoms.iritaniZTimesP1StrictTransformClosedImmersion_api
      X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim
      zero hzero).1
    exact h
  have hcomp : maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X I).symm) ≫ eqToHom (masterBlowup_left X I) ≫ C.blowUpπ =
      maps.1 ≫ Cprov.blowUpπ := by
    calc
      _ = maps.1 ≫ ((eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
          (masterBlowup_left X I).symm) ≫ eqToHom (masterBlowup_left X I)) ≫ C.blowUpπ) := by
        exact congrArg (fun f => maps.1 ≫ f)
          (Category.assoc _ _ _).symm
      _ = maps.1 ≫ (eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) ≫ C.blowUpπ) := by
        exact congrArg (fun f => maps.1 ≫ (f ≫ C.blowUpπ)) heq
      _ = maps.1 ≫ Cprov.blowUpπ :=
        congrArg (fun f => maps.1 ≫ f) hCπ
  have hiw : (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X I).symm)) ≫ W.hom = ZP.hom := by
    calc
      (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
          (masterBlowup_left X I).symm)) ≫ W.hom = jP.left ≫ Y.hom := by
        rw [masterBlowup_hom, masterBlowupBlowdown_left]
        calc
          _ = (maps.1 ≫ Cprov.blowUpπ) ≫ Y.hom := by
            simpa only [Category.assoc] using congrArg (fun f => f ≫ Y.hom) hcomp
          _ = jP.left ≫ Y.hom := congrArg (fun f => f ≫ Y.hom) hmaps
      _ = ZP.hom := Over.w jP
  let i : ZP ⟶ W := Over.homMk
    (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X I).symm)) hiw
  have hD : (C.comap jP.left).IsEffectiveCartierIdeal := by
    have h := HodgeAtoms.iritani_z_times_p1_center_cartier
      X.hom I (I.subschemeι ≫ X.hom) rfl r hr hcodim zero hzero
    change ((masterBlowupCentre X I).comap jP.left).IsEffectiveCartierIdeal
    rw [← hC]
    exact h
  have hi : ∀ (t : ℂˣ) (q : ComplexPoint ZP),
      Point.continuousMap i (t • q) = t • Point.continuousMap i q := by
    intro t q
    let t₀ := ClosedPointAction.pointsEquiv.symm t
    let τP := TauCeti.translation ZP t₀
    let τY := TauCeti.translation Y t₀
    let τW := TauCeti.translation W t₀
    let f : Z ⟶ X := Over.homMk I.subschemeι rfl
    have hjP : jP = f ⊗ₘ 𝟙 Pline := by
      apply Over.OverMorphism.ext
      rfl
    let a := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    have hjprod : IsModHom (Grp.X T) (f ⊗ₘ 𝟙 Pline) := by
      letI := projectiveLineScalingProductAction Z a
      letI := projectiveLineScalingProductAction X a
      constructor
      change (projectiveLineScalingProductAction Z a).smul ≫ (f ⊗ₘ 𝟙 Pline) =
        (Grp.X T ◁ (f ⊗ₘ 𝟙 Pline)) ≫ (projectiveLineScalingProductAction X a).smul
      rw [projectiveLineScalingProductAction_smul,
        projectiveLineScalingProductMorphism_def,
        projectiveLineScalingProductAction_smul,
        projectiveLineScalingProductMorphism_def]
      apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc]
      apply congrArg (fun k => k ≫ a.smul)
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hjmod : IsModHom (Grp.X T) jP := by
      rw [hjP]
      exact hjprod
    have hj : τP.hom.left ≫ jP.left = jP.left ≫ τY.hom.left := by
      letI : IsModHom (Grp.X T) jP := hjmod
      exact congrArg CommaMorphism.left (TauCeti.translation_hom_comp t₀ jP)
    have hbd : τW.hom.left ≫ (masterBlowupBlowdown X I).left =
        (masterBlowupBlowdown X I).left ≫ τY.hom.left := by
      letI : IsModHom (Grp.X T) (masterBlowupBlowdown X I) :=
        g.blowdown_equivariant
      exact congrArg CommaMorphism.left
        (TauCeti.translation_hom_comp t₀ (masterBlowupBlowdown X I))
    have hImap : i.left ≫ (masterBlowupBlowdown X I).left = jP.left := by
      dsimp [i]
      rw [masterBlowupBlowdown_left]
      simpa only [Category.assoc] using hcomp.trans hmaps
    have hDinv : (C.comap jP.left).IsInvertible :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible _).mp hD
    have hDpull : (C.comap (τP.hom.left ≫ jP.left)).IsInvertible := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion
        τP.hom.left hDinv
    have hLift :
        τP.hom.left ≫ i.left ≫ eqToHom (masterBlowup_left X I) =
          i.left ≫ τW.hom.left ≫ eqToHom (masterBlowup_left X I) := by
      refine Scheme.IdealSheafData.blowUp.hom_ext
        (I := C) (f := τP.hom.left ≫ jP.left)
        hDpull
        (τP.hom.left ≫ i.left ≫ eqToHom (masterBlowup_left X I))
        (i.left ≫ τW.hom.left ≫ eqToHom (masterBlowup_left X I))
        (by
          calc
            (τP.hom.left ≫ i.left ≫ eqToHom (masterBlowup_left X I)) ≫
                C.blowUpπ =
                τP.hom.left ≫ i.left ≫ (eqToHom (masterBlowup_left X I) ≫
                  C.blowUpπ) := by simp [Category.assoc]
            _ = τP.hom.left ≫ i.left ≫
                (masterBlowupBlowdown X I).left := by
                  exact congrArg (fun f => τP.hom.left ≫ i.left ≫ f)
                    (masterBlowupBlowdown_left X I).symm
            _ = τP.hom.left ≫ jP.left := by
              rw [hImap])
        (by
          calc
            (i.left ≫ τW.hom.left ≫ eqToHom (masterBlowup_left X I)) ≫
                C.blowUpπ =
                i.left ≫ τW.hom.left ≫ (eqToHom (masterBlowup_left X I) ≫
                  C.blowUpπ) := by simp [Category.assoc]
            _ = i.left ≫ τW.hom.left ≫
                (masterBlowupBlowdown X I).left := by
                  exact congrArg (fun f => i.left ≫ τW.hom.left ≫ f)
                    (masterBlowupBlowdown_left X I).symm
            _ = i.left ≫ (masterBlowupBlowdown X I).left ≫ τY.hom.left := by
              calc
                i.left ≫ τW.hom.left ≫ (masterBlowupBlowdown X I).left =
                    i.left ≫ (τW.hom.left ≫ (masterBlowupBlowdown X I).left) :=
                  Category.assoc _ _ _
                _ = i.left ≫ ((masterBlowupBlowdown X I).left ≫ τY.hom.left) :=
                  congrArg (fun f => i.left ≫ f) hbd
                _ = i.left ≫ (masterBlowupBlowdown X I).left ≫ τY.hom.left :=
                  (Category.assoc _ _ _).symm
            _ = jP.left ≫ τY.hom.left := by
              exact congrArg (fun f => f ≫ τY.hom.left) hImap
            _ = τP.hom.left ≫ jP.left := hj.symm)
    have hGlobal : τP.hom ≫ i = i ≫ τW.hom := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, Over.comp_left]
      apply (cancel_mono (eqToHom (masterBlowup_left X I))).mp
      exact hLift
    have hqP : q ≫ τP.hom = t₀ • q := by
      dsimp only [τP]
      rw [TauCeti.comp_translation_hom]
      have e : toUnit (𝟙_ (Over S)) = 𝟙 _ := Subsingleton.elim _ _
      erw [e, Category.id_comp]
    have hqW : (q ≫ i) ≫ τW.hom = t₀ • (q ≫ i) := by
      dsimp only [τW]
      rw [TauCeti.comp_translation_hom]
      have e : toUnit (𝟙_ (Over S)) = 𝟙 _ := Subsingleton.elim _ _
      erw [e, Category.id_comp]
    have hq := congrArg (fun f => q ≫ f) hGlobal
    change (t₀ • q) ≫ i = t₀ • (q ≫ i)
    rw [← hqP, ← hqW]
    exact hq
  have hpr : ∀ (t : ℂˣ) (q : ComplexPoint ZP),
      Point.continuousMap pr1 (t • q) = t • Point.continuousMap pr1 q := by
    have hprEq : pr1 = fst Z Pline := by
      apply Over.OverMorphism.ext
      rfl
    have hfstAct : ModObj.smul (M := Grp.X T) (X := ZP) ≫ fst Z Pline =
        snd (Grp.X T) ZP ≫ fst Z Pline := by
      rw [projectiveLineScalingProductAction_smul,
        projectiveLineScalingProductMorphism_def]
      exact CartesianMonoidalCategory.lift_fst _ _
    intro t q
    let t₀ := ClosedPointAction.pointsEquiv.symm t
    change (t₀ • q) ≫ pr1 = q ≫ pr1
    rw [hprEq, Hom.smul_def, Category.assoc, hfstAct,
      ← Category.assoc, CartesianMonoidalCategory.lift_snd]
  have hpoint : ∀ z : I.subscheme, ∃ m rr : ℕ, r ≤ rr ∧
      (m : ℕ∞) = Order.coheight z ∧
      ((m + rr : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z) := by
    intro z
    obtain ⟨m, hm, hmi⟩ := hcodim z
    exact ⟨m, r, le_rfl, hm, hmi⟩
  obtain ⟨n, rr, hrr, hrn, hnX, hnZ, hcodim'⟩ :=
    smoothCenter_uniformCodimension_dimensions X I r hpoint
  have hrr_eq : rr = r := by
    let z0 : I.subscheme := Classical.choice (inferInstance : Nonempty I.subscheme)
    obtain ⟨m, hm, hmi⟩ := hcodim z0
    obtain ⟨m', hm', hmi'⟩ := hcodim' z0
    have hmm : m = m' := by exact_mod_cast hm.trans hm'.symm
    have hsum : m + r = m' + rr := by
      exact_mod_cast hmi.trans hmi'.symm
    omega
  let d : ℕ := n - r
  have hd : d + r = n := by dsimp [d]; omega
  have hdn : d = n - rr := by dsimp [d]; rw [hrr_eq]
  have hsmoothX : SmoothOfRelativeDimension (d + r) X.hom := by
    rw [hd]
    exact hnX
  have hsmoothXt : SmoothOfRelativeDimension (d + r) Xt.hom := by
    letI : SmoothOfRelativeDimension (d + r) X.hom := hsmoothX
    change SmoothOfRelativeDimension (d + r) (I.blowUpπ ≫ X.hom)
    exact AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp_of_smooth
      X.hom (d + r) I
  have hsmoothZ : SmoothOfRelativeDimension d Z.hom := by
    rw [show d = n - rr by exact hdn]
    exact hnZ
  have hPlineDim : SmoothOfRelativeDimension 1 p :=
    projective_space_smooth_relative_dimension 1
  have hsmoothZP : SmoothOfRelativeDimension (d + 1) ZP.hom := by
    change SmoothOfRelativeDimension (d + 1) (pullback.fst Z.hom p ≫ Z.hom)
    letI : SmoothOfRelativeDimension 1 p := hPlineDim
    have hbase : SmoothOfRelativeDimension 1 (pullback.fst Z.hom p) := by infer_instance
    letI : SmoothOfRelativeDimension 1 (pullback.fst Z.hom p) := hbase
    letI : SmoothOfRelativeDimension d Z.hom := hsmoothZ
    simpa [Nat.add_comm] using
      (smoothOfRelativeDimension_comp 1 d (pullback.fst Z.hom p) Z.hom)
  let Y := X ⊗ Pline
  let C := masterBlowupCentre X I
  have hCcomm : (masterBlowupCentreSubschemeIso X I).hom ≫
      (C.subschemeι ≫ Y.hom) = (I.subschemeι ≫ X.hom) ≫ 𝟙 S := by
    rw [Category.comp_id, ← Over.w (fst X Pline), ← Category.assoc C.subschemeι,
      ← Category.assoc (masterBlowupCentreSubschemeIso X I).hom,
      masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst]
  have hCarrow : Arrow.mk (I.subschemeι ≫ X.hom) ≅ Arrow.mk (C.subschemeι ≫ Y.hom) :=
    Arrow.isoMk (masterBlowupCentreSubschemeIso X I) (Iso.refl S) hCcomm
  have hSmoothLocal : IsZariskiLocalAtSource (@Smooth.{0}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  letI : MorphismProperty.RespectsIso (@Smooth.{0}) := hSmoothLocal.toRespects
  have hCsm : Smooth (C.subschemeι ≫ Y.hom) :=
    (MorphismProperty.arrow_mk_iso_iff (@Smooth.{0}) hCarrow).mp inferInstance
  have hsmoothWraw : SmoothOfRelativeDimension (d + r + 1) (C.blowUpπ ≫ Y.hom) := by
    letI : SmoothOfRelativeDimension (d + r + 1) Y.hom := by
      change SmoothOfRelativeDimension (d + r + 1) (pullback.fst X.hom p ≫ X.hom)
      letI : SmoothOfRelativeDimension 1 p := hPlineDim
      have hbase : SmoothOfRelativeDimension 1 (pullback.fst X.hom p) := by infer_instance
      letI : SmoothOfRelativeDimension 1 (pullback.fst X.hom p) := hbase
      letI : SmoothOfRelativeDimension (d + r) X.hom := hsmoothX
      have hcomp :=
        smoothOfRelativeDimension_comp 1 (d + r) (pullback.fst X.hom p) X.hom
      convert hcomp using 1 <;> omega
    letI : Smooth (C.subschemeι ≫ Y.hom) := hCsm
    exact AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp_of_smooth
      Y.hom (d + r + 1) C
  have hsmoothW : SmoothOfRelativeDimension (d + r + 1) W.hom := by
    have hWRelLocal : IsZariskiLocalAtSource
        (@SmoothOfRelativeDimension.{0} (d + r + 1)) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    letI : MorphismProperty.RespectsIso
        (@SmoothOfRelativeDimension.{0} (d + r + 1)) := hWRelLocal.toRespects
    have hWsq : eqToHom (masterBlowup_left X I) ≫
        (C.blowUpπ ≫ Y.hom) = W.hom := by
      rw [← masterBlowupIso_hom_left]
      exact Over.w (masterBlowupIso X I).hom
    have hWarrow : Arrow.mk W.hom ≅ Arrow.mk (C.blowUpπ ≫ Y.hom) :=
      Arrow.isoMk (eqToIso (masterBlowup_left X I)) (Iso.refl S) (by
        change eqToHom (masterBlowup_left X I) ≫
          (C.blowUpπ ≫ Y.hom) = W.hom ≫ 𝟙 S
        simp only [Category.comp_id]
        exact hWsq)
    exact (MorphismProperty.arrow_mk_iso_iff
      (@SmoothOfRelativeDimension (d + r + 1)) hWarrow).mpr hsmoothWraw
  have hZproj : IsProjective Z.hom := by
    exact projective_closedImmersion_comp I.subschemeι X.hom
      (by infer_instance) (show IsProjective X.hom from inferInstance)
  let Zsp : SmoothProjectiveComplexVariety :=
    { scheme := I.subscheme
      structureMap := I.subschemeι ≫ X.hom
      isIntegral := inferInstance
      smooth := inferInstance
      projective := hZproj }
  have hZPgeom := productProjectiveLineSmoothProjective Zsp
  have hZPproj : IsProjective ZP.hom := by
    change IsProjective (Over.mk Zsp.structureMap ⊗ Pline).hom
    exact hZPgeom.2.2
  letI : IsProjective Xt.hom := (blowup_projectivity I).2
  obtain ⟨_, _, _, _, hWproj⟩ := degenerationExceptionalAndBlowupProjectiveSmooth
    X ⟨inferInstance, inferInstance⟩ I r hr hcodim
  letI : IsProjective ZP.hom := hZPproj
  letI : IsProjective W.hom := hWproj
  letI : T2Space (ComplexPoint X) :=
    AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := X)
  letI : CompactSpace (ComplexPoint X) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := X)
  letI : T2Space (ComplexPoint Xt) :=
    AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := Xt)
  letI : CompactSpace (ComplexPoint Xt) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := Xt)
  letI : T2Space (ComplexPoint ZP) :=
    AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := ZP)
  letI : CompactSpace (ComplexPoint ZP) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := ZP)
  letI : T2Space (ComplexPoint W) :=
    AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := W)
  letI : CompactSpace (ComplexPoint W) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := W)
  letI : SmoothOfRelativeDimension (d + r) X.hom := hsmoothX
  letI : SmoothOfRelativeDimension (d + r) Xt.hom := hsmoothXt
  letI : SmoothOfRelativeDimension (d + 1) ZP.hom := hsmoothZP
  letI : SmoothOfRelativeDimension (d + r + 1) W.hom := hsmoothW
  have hstageX : BorelStageComplexManifolds (ComplexPoint X) (d + r) := by
    apply finiteBorelAtlasOfHolomorphicAction
    exact ContMDiffOn.congr contMDiffOn_snd (by intro q hq; rfl)
  have hstageXt : BorelStageComplexManifolds (ComplexPoint Xt) (d + r) := by
    apply finiteBorelAtlasOfHolomorphicAction
    exact ContMDiffOn.congr contMDiffOn_snd (by intro q hq; rfl)
  have hstageZP : BorelStageComplexManifolds (ComplexPoint ZP) (d + 1) := by
    exact finiteBorelAtlasOfHolomorphicAction (ComplexPoint ZP) (d + 1)
      (rankOneTorusComplexPointActionHolomorphic ZP (d + 1))
  have hstageW : BorelStageComplexManifolds (ComplexPoint W) (d + r + 1) := by
    exact finiteBorelAtlasOfHolomorphicAction (ComplexPoint W) (d + r + 1)
      (rankOneTorusComplexPointActionHolomorphic W (d + r + 1))
  refine ⟨d, hC, hiw, ?_⟩
  constructor
  · exact hi
  constructor
  · exact hpr
  · refine ⟨hsmoothX, hsmoothXt, hsmoothZP, hsmoothW, ?_⟩
    exact ⟨hstageX, hstageXt, hstageZP, hstageW⟩

end HodgeAtoms
