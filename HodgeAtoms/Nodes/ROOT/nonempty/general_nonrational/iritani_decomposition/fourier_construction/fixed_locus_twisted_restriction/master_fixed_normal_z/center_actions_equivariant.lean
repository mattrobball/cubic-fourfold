module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_sigma_pullback_trivial
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import HodgeAtoms.Nodes.«def».scheme_theoretic_invariance_of_zero_section_center.api
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth
import Hironaka.Scheme.BlowUp.FlatBaseChange
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "pback" => Scheme.Modules.pullback

/-- Comparison of the degeneration geometry's master blowup, exceptional divisor, and lifted
torus actions with the canonical zero-section blowup from `liftedActionOnZeroSectionBlowup`,
together with triviality of the pulled-back exceptional line along the zero section and
equivariance of the zero section into the exceptional divisor. -/
theorem degenerationCenter_actions_equivariant
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, Order.coheight z = 0 → Order.coheight (I.subschemeι z) = r)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let hX : «def.projective_variety» X.left X.hom := ⟨inferInstance, inferInstance⟩
    let Z₀ : Over S := Over.mk (I.subschemeι ≫ X.hom)
    let i_c : Z₀ ⊗ 𝟙_ (Over S) ⟶ X ⊗ Pline :=
      Over.homMk I.subschemeι rfl ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2)
    let Ic := i_c.left.ker
    let W' : Over S := Over.mk (Ic.blowUpπ ≫ (X ⊗ Pline).hom)
    let lift := liftedActionOnZeroSectionBlowup X hX I r hr hcodim
    let J := Ic.exceptionalDivisor
    let D' : Over S := Over.mk (J.subschemeι ≫ W'.hom)
    let D_master : Over S :=
      Over.mk ((masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
        (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
    ∀ (actD : ModObj (T).X D'),
      letI : ModObj (T).X W' := Classical.choose lift.2
      letI : ModObj (T).X D' := actD
      IsModHom (T).X (Over.homMk J.subschemeι rfl : D' ⟶ W') →
      ∃ (eW : masterBlowup X I ≅ W') (eD : D_master ≅ D'),
        eW.hom ≫ (Over.homMk Ic.blowUpπ rfl : W' ⟶ X ⊗ Pline) = masterBlowupBlowdown X I ∧
        eD.hom ≫ (Over.homMk J.subschemeι rfl : D' ⟶ W') =
          masterBlowupExceptionalι X I ≫ eW.hom ∧
        (∀ (hJ : J.IsEffectiveCartier),
          Nonempty ((pback (g.zeroSection ≫ eD.hom.left)).obj
            ((InvertibleSheaf.pullback J.subschemeι).obj hJ.toInvertibleSheaf).obj ≅
            𝟙_ I.subscheme.Modules)) ∧
        (letI : ModObj (T).X (masterBlowup X I) := g.action
         letI : ModObj (T).X W' := Classical.choose lift.2
         IsModHom (T).X eW.hom) ∧
        (letI : ModObj (T).X D_master := g.exceptionalAction
         letI : ModObj (T).X D' := actD
         IsModHom (T).X eD.hom) ∧
        (letI : ModObj (T).X Z₀ := ModObj.trivialAction (T).X Z₀
         letI : ModObj (T).X D_master := g.exceptionalAction
         ∃ hs_w : g.zeroSection ≫ D_master.hom = Z₀.hom,
           IsModHom (T).X (Over.homMk g.zeroSection hs_w : Z₀ ⟶ D_master)) := by
  intro hX Z₀ i_c Ic W' lift J D' D_master actD hmodD
  have hC_eq : masterBlowupCentre X I = Ic := masterBlowupCentre_def X I
  have hW_left : (masterBlowup X I).left = Ic.blowUp :=
    (masterBlowup_left X I).trans (congrArg Scheme.IdealSheafData.blowUp hC_eq)
  have hW_blow : ∀ {K₁ K₂ : (X ⊗ Pline).left.IdealSheafData} (h : K₁ = K₂),
      eqToHom (congrArg Scheme.IdealSheafData.blowUp h) ≫ K₂.blowUpπ = K₁.blowUpπ := by
    rintro K _ rfl; simp
  have heW_w : eqToHom hW_left ≫ W'.hom = (masterBlowup X I).hom := by
    change eqToHom hW_left ≫ (Ic.blowUpπ ≫ (X ⊗ Pline).hom) = (masterBlowup X I).hom
    rw [masterBlowup_hom, masterBlowupBlowdown_left, ← Category.assoc]
    congr 1
    have h1 : eqToHom hW_left =
        eqToHom (masterBlowup_left X I) ≫ eqToHom (congrArg Scheme.IdealSheafData.blowUp hC_eq) := by
      simp
    rw [h1, Category.assoc, hW_blow hC_eq]
  let eW : masterBlowup X I ≅ W' := Over.isoMk (eqToIso hW_left) heW_w
  have heW_bd : eW.hom ≫ (Over.homMk Ic.blowUpπ rfl : W' ⟶ X ⊗ Pline) =
      masterBlowupBlowdown X I := by
    apply Over.OverMorphism.ext
    change eqToHom hW_left ≫ Ic.blowUpπ = (masterBlowupBlowdown X I).left
    rw [masterBlowupBlowdown_left]
    have h1 : eqToHom hW_left =
        eqToHom (masterBlowup_left X I) ≫ eqToHom (congrArg Scheme.IdealSheafData.blowUp hC_eq) := by
      simp
    rw [h1, Category.assoc, hW_blow hC_eq]
  have hD_left : D_master.left = D'.left :=
    congrArg (fun K : (X ⊗ Pline).left.IdealSheafData => K.exceptionalDivisor.subscheme) hC_eq
  have hD_ι : ∀ {K₁ K₂ : (X ⊗ Pline).left.IdealSheafData} (h : K₁ = K₂),
      eqToHom (congrArg (fun K : (X ⊗ Pline).left.IdealSheafData => K.exceptionalDivisor.subscheme) h) ≫
        K₂.exceptionalDivisor.subschemeι =
      K₁.exceptionalDivisor.subschemeι ≫ eqToHom (congrArg Scheme.IdealSheafData.blowUp h) := by
    rintro K _ rfl; simp
  have heD_w : eqToHom hD_left ≫ D'.hom = D_master.hom := by
    change eqToHom hD_left ≫ (J.subschemeι ≫ Ic.blowUpπ ≫ (X ⊗ Pline).hom) =
      (masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
        (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom
    rw [← Category.assoc, hD_ι hC_eq, Category.assoc, ← Category.assoc (eqToHom _), hW_blow hC_eq]
  let eD : D_master ≅ D' := Over.isoMk (eqToIso hD_left) heD_w
  have heD_sq : eD.hom ≫ (Over.homMk J.subschemeι rfl : D' ⟶ W') =
      masterBlowupExceptionalι X I ≫ eW.hom := by
    apply Over.OverMorphism.ext
    change eqToHom hD_left ≫ J.subschemeι = (masterBlowupExceptionalι X I).left ≫ eqToHom hW_left
    rw [masterBlowupExceptionalι_left, hD_ι hC_eq]
    have h1 : eqToHom hW_left =
        eqToHom (masterBlowup_left X I) ≫ eqToHom (congrArg Scheme.IdealSheafData.blowUp hC_eq) := by
      simp
    rw [h1, Category.assoc, ← Category.assoc (eqToHom (masterBlowup_left X I).symm),
      eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hmodW :
      letI : ModObj (T).X (masterBlowup X I) := g.action
      letI : ModObj (T).X W' := Classical.choose lift.2
      IsModHom (T).X eW.hom := by
    let : ModObj (T).X (masterBlowup X I) := g.action
    let : ModObj (T).X W' := Classical.choose lift.2
    let : ModObj (T).X (X ⊗ Pline) :=
      projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    have hinv : Ic.comap (ModObj.smul (M := (T).X) (X := X ⊗ Pline)).left =
        Ic.comap (snd (T).X (X ⊗ Pline)).left :=
      (schemeTheoreticInvarianceOfZeroSectionCenter_iff X hX I r hr
        (coheight_subscheme_add_codimension X hX I r hcodim)).mp lift.1
    have hlift_bd : IsModHom (T).X (Over.homMk Ic.blowUpπ rfl : W' ⟶ X ⊗ Pline) :=
      Classical.choose_spec lift.2
    let fY : ((T).X ⊗ masterBlowup X I).left ⟶ (X ⊗ Pline).left :=
      (((T).X ◁ masterBlowupBlowdown X I) ≫
        (ModObj.smul (M := (T).X) (X := X ⊗ Pline))).left
    have hL1 : (g.action.smul ≫ eW.hom).left ≫ Ic.blowUpπ = fY := by
      have h1 : (g.action.smul ≫ eW.hom) ≫ (Over.homMk Ic.blowUpπ rfl : W' ⟶ X ⊗ Pline) =
          ((T).X ◁ masterBlowupBlowdown X I) ≫
            (ModObj.smul (M := (T).X) (X := X ⊗ Pline)) := by
        rw [Category.assoc, heW_bd]
        exact g.blowdown_equivariant.smul_hom
      exact congrArg CommaMorphism.left h1
    have hL2 : (((T).X ◁ eW.hom) ≫ (Classical.choose lift.2).smul).left ≫ Ic.blowUpπ = fY := by
      have h1 : (((T).X ◁ eW.hom) ≫ (Classical.choose lift.2).smul) ≫
            (Over.homMk Ic.blowUpπ rfl : W' ⟶ X ⊗ Pline) =
          ((T).X ◁ masterBlowupBlowdown X I) ≫
            (ModObj.smul (M := (T).X) (X := X ⊗ Pline)) := by
        rw [Category.assoc, hlift_bd.smul_hom, ← Category.assoc,
          selfLeftAction_actionHomRight, ← MonoidalCategory.whiskerLeft_comp, heW_bd]
      exact congrArg CommaMorphism.left h1
    have hadm : (Ic.comap fY).IsInvertible := by
      dsimp only [fY]
      rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, hinv,
        ← Scheme.IdealSheafData.comap_comp]
      have hsnd : ((T).X ◁ masterBlowupBlowdown X I).left ≫ (snd (T).X (X ⊗ Pline)).left =
          (snd (T).X (masterBlowup X I)).left ≫ eW.hom.left ≫ Ic.blowUpπ := by
        have h := congrArg Over.Hom.left
          (CartesianMonoidalCategory.whiskerLeft_snd (T).X (masterBlowupBlowdown X I))
        rw [← Over.comp_left, h, ← heW_bd, Over.comp_left, Over.comp_left]
        rfl
      rw [hsnd, ← Category.assoc, Scheme.IdealSheafData.comap_comp]
      have hInvJ : (Ic.comap Ic.blowUpπ).IsInvertible :=
        Scheme.IdealSheafData.blowUp.isInvertible_comap_π Ic
      have : Flat ((snd (T).X (masterBlowup X I)).left ≫ eW.hom.left) := by
        have : Flat (snd (T).X (masterBlowup X I)).left :=
          MorphismProperty.of_isPullback (IsPullback.of_hasPullback (T).X.hom (masterBlowup X I).hom)
            inferInstance
        have : Flat eW.hom.left := inferInstance
        infer_instance
      exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _ hInvJ
    exact ⟨Over.OverMorphism.ext (Scheme.IdealSheafData.blowUp.hom_ext Ic fY hadm _ _ hL1 hL2)⟩
  have hmodD_e :
      letI : ModObj (T).X D_master := g.exceptionalAction
      letI : ModObj (T).X D' := actD
      IsModHom (T).X eD.hom := by
    let : ModObj (T).X (masterBlowup X I) := g.action
    let : ModObj (T).X W' := Classical.choose lift.2
    let : ModObj (T).X D_master := g.exceptionalAction
    let : ModObj (T).X D' := actD
    have : Mono (Over.homMk J.subschemeι rfl : D' ⟶ W') :=
      Over.mono_of_mono_left (Over.homMk J.subschemeι rfl : D' ⟶ W')
    refine ⟨(cancel_mono (Over.homMk J.subschemeι rfl : D' ⟶ W')).mp ?_⟩
    rw [Category.assoc, heD_sq, ← Category.assoc, g.exceptional_equivariant.smul_hom,
      Category.assoc, hmodW.smul_hom, ← Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
      ← heD_sq, MonoidalLeftAction.actionHomRight_comp, Category.assoc, ← hmodD.smul_hom,
      ← Category.assoc]
  have hs_w : g.zeroSection ≫ D_master.hom = Z₀.hom := by
    have h1 := Over.w g.centerComponent
    have h2 := Over.w (masterBlowupExceptionalι X I)
    have hcomp : g.zeroSection ≫ (masterBlowupExceptionalι X I).left = g.centerComponent.left := by
      have hg := congrArg (· ≫ eqToHom (masterBlowup_left X I).symm) g.center_eq
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hg
      rw [masterBlowupExceptionalι_left]
      exact hg.symm
    change g.zeroSection ≫ D_master.hom = Z₀.hom
    rw [← h2, ← Category.assoc, hcomp]
    exact h1
  have hmodS :
      letI : ModObj (T).X Z₀ := ModObj.trivialAction (T).X Z₀
      letI : ModObj (T).X D_master := g.exceptionalAction
      IsModHom (T).X (Over.homMk g.zeroSection hs_w : Z₀ ⟶ D_master) := by
    let : ModObj (T).X Z₀ := ModObj.trivialAction (T).X Z₀
    let : ModObj (T).X D_master := g.exceptionalAction
    let : ModObj (T).X (masterBlowup X I) := g.action
    have hcomp_over : (Over.homMk g.zeroSection hs_w : Z₀ ⟶ D_master) ≫
        masterBlowupExceptionalι X I = g.centerComponent := by
      apply Over.OverMorphism.ext
      have hg := congrArg (· ≫ eqToHom (masterBlowup_left X I).symm) g.center_eq
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hg
      change g.zeroSection ≫ (masterBlowupExceptionalι X I).left = g.centerComponent.left
      rw [masterBlowupExceptionalι_left]
      exact hg.symm
    have hmodZ : IsModHom (T).X g.centerComponent := (degenerationCenter_conormal_locallyFree g).2.1
    have : IsClosedImmersion (masterBlowupExceptionalι X I).left := by
      rw [masterBlowupExceptionalι_left]; infer_instance
    have : Mono (masterBlowupExceptionalι X I) := Over.mono_of_mono_left _
    refine ⟨(cancel_mono (masterBlowupExceptionalι X I)).mp ?_⟩
    rw [Category.assoc, hcomp_over, hmodZ.smul_hom, ← hcomp_over,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      ← g.exceptional_equivariant.smul_hom, ← Category.assoc]
  have htriv : ∀ (hJ : J.IsEffectiveCartier),
      Nonempty ((pback (g.zeroSection ≫ eD.hom.left)).obj
        ((InvertibleSheaf.pullback J.subschemeι).obj hJ.toInvertibleSheaf).obj ≅
        𝟙_ I.subscheme.Modules) := by
    intro hJ
    have hcomp_over : (Over.homMk g.zeroSection hs_w : Z₀ ⟶ D_master) ≫
        masterBlowupExceptionalι X I = g.centerComponent := by
      apply Over.OverMorphism.ext
      have hg := congrArg (· ≫ eqToHom (masterBlowup_left X I).symm) g.center_eq
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hg
      change g.zeroSection ≫ (masterBlowupExceptionalι X I).left = g.centerComponent.left
      rw [masterBlowupExceptionalι_left]
      exact hg.symm
    obtain ⟨e0⟩ := exceptionalSigmaPullbackTrivial g
      (Over.homMk g.zeroSection hs_w : Z₀ ⟶ D_master) hcomp_over
    have haux : ∀ {K₁ K₂ : (X ⊗ Pline).left.IdealSheafData} (hK : K₁ = K₂)
        (h1 : K₁.exceptionalDivisor.IsEffectiveCartier)
        (h2 : K₂.exceptionalDivisor.IsEffectiveCartier)
        (s0 : I.subscheme ⟶ K₁.exceptionalDivisor.subscheme),
        Nonempty ((pback s0).obj ((InvertibleSheaf.pullback K₁.exceptionalDivisor.subschemeι).obj
            h1.toInvertibleSheaf).obj ≅ 𝟙_ I.subscheme.Modules) →
        Nonempty ((pback (s0 ≫ eqToHom (congrArg (fun K : (X ⊗ Pline).left.IdealSheafData =>
            K.exceptionalDivisor.subscheme) hK))).obj
          ((InvertibleSheaf.pullback K₂.exceptionalDivisor.subschemeι).obj
            h2.toInvertibleSheaf).obj ≅ 𝟙_ I.subscheme.Modules) := by
      rintro K _ rfl h1 h2 s0 ⟨e⟩
      rw [eqToHom_refl, Category.comp_id]
      exact ⟨e⟩
    exact haux hC_eq g.deformationCartier hJ g.zeroSection ⟨e0⟩
  exact ⟨eW, eD, heW_bd, heD_sq, htriv, hmodW, hmodD_e, ⟨hs_w, hmodS⟩⟩

end HodgeAtoms
