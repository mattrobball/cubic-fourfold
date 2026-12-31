module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap.chart_data.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bundle
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Bundle

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "ℤᵘ" => ULift.{0} ℤ
set_option hygiene false in
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) ℤᵘ

/-- The universal action preserves the zero chart and scales its coordinate
by the first torus character, whose value at every torus point is the corresponding unit. -/
theorem projectiveTimeCharacter_explicit :
    let U0 : (Pline).left.Opens :=
      (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0)
    let r : Γ(𝟙_ (Pline).left.Modules, U0) :=
      (Scheme.Modules.pullbackObjUnitIso
        (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))).hom.app U0
        ((pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))).pullbackSectionsLE
          (𝟙_ (Proj 𝒜).Modules) (AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0)) U0 le_rfl
          (AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
              (MvPolynomial.X (1 - (0 : Fin 2)))
              (by simpa using MvPolynomial.isHomogeneous_X ℤᵘ (1 - (0 : Fin 2))))))
    let sndP := (snd (T).X Pline).left
    let fstP := (fst (T).X Pline).left
    let act := (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left
    let W := sndP ⁻¹ᵁ U0
    let χ : Γ((T).X.left, ⊤) :=
      (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : Fin 1) 1)) 1))
    ∃ (hw : W ≤ act ⁻¹ᵁ U0),
      act.appLE U0 W hw r =
        fstP.appLE ⊤ W (le_top.trans fstP.preimage_top.ge) χ * sndP.appLE U0 W le_rfl r ∧
      ∀ t : ℂˣ, (ClosedPointAction.pointsEquiv.symm t).left.appTop.hom χ =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (t : ℂ) := by
  intro U0 r χ
  have happTop : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) (h : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ ⊤)
      (s : Γ(X, ⊤)), f.appLE ⊤ ⊤ h s = f.appTop.hom s := by
    intro Z X f h s
    show f.appLE ⊤ ⊤ le_top s = f.appTop.hom s
    rw [Stacks.Smooth.appLE_top_top]
  have hcomp : ∀ {Z Y X : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) (U : X.Opens) (V' : Y.Opens)
      (W : Z.Opens) (e₁ : V' ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V') (s : Γ(X, U)),
      f.appLE V' W e₂ (g.appLE U V' e₁ s) =
        (f ≫ g).appLE U W (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s := by
    intro Z Y X f g U V' W e₁ e₂ s
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.appLE_comp_appLE f g U V' W e₁ e₂)) s
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h
  have hcompTop : ∀ {Z Y X : Scheme.{0}} (a : Z ⟶ Y) (b : Y ⟶ X) (s : Γ(X, ⊤)),
      (a ≫ b).appTop.hom s = a.appTop.hom (b.appTop.hom s) := by
    intro Z Y X a b s
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.comp_appTop a b)) s
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h
  have happLE_congr' : ∀ {Z X : Scheme.{0}} {f g : Z ⟶ X} (h : f = g) (U : X.Opens)
      (V : Z.Opens) (e₁ : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)),
      f.appLE U V e₁ s = g.appLE U V (h ▸ e₁) s := by
    intro Z X f g h U V e₁ s
    subst h
    rfl
  set π₂ : (Pline).left ⟶ Proj 𝒜 :=
    pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) with hπ₂
  set basic : (Proj 𝒜).Opens := AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0) with hbasic
  set sndP : ((T).X ⊗ Pline).left ⟶ (Pline).left := (snd (T).X Pline).left with hsndP
  set fstP : ((T).X ⊗ Pline).left ⟶ (T).X.left := (fst (T).X Pline).left with hfstP
  set act : ((T).X ⊗ Pline).left ⟶ (Pline).left :=
    (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left with hactdef
  set q : ((T).X ⊗ Pline).left ⟶ Proj 𝒜 := sndP ≫ π₂ with hqdef
  set W0 : ((T).X ⊗ Pline).left.Opens := q ⁻¹ᵁ basic with hW0def
  set 𝒰 := (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
    (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤᵘ) (fun i => MvPolynomial.isHomogeneous_X _ i)
    (fun _ => Nat.zero_lt_one)
    (AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 2) ℤᵘ)).openCover with h𝒰def
  set 𝒱 := 𝒰.pullback₁ q with h𝒱def
  set charR : Γ((T).X.left, ⊤) :=
    (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
      (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of
        (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : Fin 1) 1)) 1))
    with hchardef
  have : IsOpenImmersion (𝒰.f (0 : Fin 2)) :=
    IsOpenImmersion.comp (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 0)
      (MvPolynomial.isHomogeneous_X _ 0) Nat.zero_lt_one).inv
      (Proj.basicOpen 𝒜 (MvPolynomial.X 0)).ι
  have : IsOpenImmersion ((𝒱).f (0 : Fin 2)) :=
    inferInstanceAs (IsOpenImmersion (pullback.fst q (𝒰.f (0 : Fin 2))))
  have : IsOpenImmersion (Proj.awayι 𝒜 (MvPolynomial.X 0)
      (MvPolynomial.isHomogeneous_X _ 0) Nat.zero_lt_one) :=
    IsOpenImmersion.comp (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 0)
      (MvPolynomial.isHomogeneous_X _ 0) Nat.zero_lt_one).inv
      (Proj.basicOpen 𝒜 (MvPolynomial.X 0)).ι
  have hrange : (Proj.awayι 𝒜 (MvPolynomial.X 0)
        (MvPolynomial.isHomogeneous_X _ 0) Nat.zero_lt_one).opensRange =
      AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0) :=
    Proj.opensRange_awayι 𝒜 _ _ _
  have hactL : act = (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left := by
    show (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left = _
    rw [projectiveLineChartAction_smul]
  have hchart : (𝒱).f (0 : Fin 2) ≫ act ≫ π₂ =
      scalingActionChartMap (k := ℂ) (index := Fin 1) 0 := by
    rw [hactL]
    exact projectiveLineScaling_on_chart (0 : Fin 2)
  have hawaymem : ∀ y : Spec (CommRingCat.of
      (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0))),
      Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X _ 0) Nat.zero_lt_one y ∈
        AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0) := by
    intro y
    have hy : Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X _ 0)
        Nat.zero_lt_one y ∈
        (Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X _ 0)
          Nat.zero_lt_one).opensRange := ⟨y, rfl⟩
    rw [hrange] at hy
    exact hy
  have hW0eq : ((𝒱).f (0 : Fin 2)).opensRange = W0 := by
    show (pullback.fst q (𝒰.f (0 : Fin 2))).opensRange = W0
    rw [Scheme.Hom.opensRange_pullbackFst]
    show q ⁻¹ᵁ (Proj.awayι 𝒜 (MvPolynomial.X 0)
      (MvPolynomial.isHomogeneous_X _ 0) Nat.zero_lt_one).opensRange = W0
    rw [hrange, hW0def, hbasic]
  have hW0act : W0 ≤ act ⁻¹ᵁ U0 := by
    intro x hx
    rw [← hW0eq] at hx
    obtain ⟨x0, hx0⟩ := hx
    show π₂ (act x) ∈ basic
    rw [← hx0]
    change ((𝒱).f (0 : Fin 2) ≫ act ≫ π₂) x0 ∈ basic
    rw [hchart, hbasic]
    exact hawaymem _
  have hW0snd_eq : W0 = sndP ⁻¹ᵁ U0 := by
    ext x
    exact Iff.rfl
  have hW0snd : W0 ≤ sndP ⁻¹ᵁ U0 := hW0snd_eq.le
  have hcore : act.appLE U0 W0 hW0act r =
      fstP.appLE ⊤ W0 (le_top.trans fstP.preimage_top.ge) charR *
        sndP.appLE U0 W0 hW0snd r := by
    set frac : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0) :=
      HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
        (MvPolynomial.X (1 - (0 : Fin 2)))
        (by simpa using MvPolynomial.isHomogeneous_X ℤᵘ (1 - (0 : Fin 2))) with hfracdef
    have hr_eq : r = π₂.appLE basic U0 le_rfl
        (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac) :=
      pullbackObjUnitIso_pullbackSectionsLE π₂ basic U0 le_rfl _
    have h1 : W0 ≤ (act ≫ π₂) ⁻¹ᵁ basic := by
      intro x hx
      exact hW0act hx
    have hf0W0 : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤ (𝒱).f (0 : Fin 2) ⁻¹ᵁ W0 := by
      rw [← hW0eq, ← Scheme.Hom.image_top_eq_opensRange]
      exact (Scheme.Hom.preimage_image_eq _ _).ge
    have hinj : Function.Injective (((𝒱).f (0 : Fin 2)).appLE W0 ⊤ hf0W0).hom := by
      have hinj_gen : ∀ {U : ((T).X ⊗ Pline).left.Opens}
          (hU : U = (𝒱).f (0 : Fin 2) ''ᵁ ⊤) (a b : Γ(((T).X ⊗ Pline).left, U)),
          ((𝒱).f (0 : Fin 2)).appLE U ⊤
              (by rw [hU]; exact (Scheme.Hom.preimage_image_eq _ _).ge) a =
            ((𝒱).f (0 : Fin 2)).appLE U ⊤
              (by rw [hU]; exact (Scheme.Hom.preimage_image_eq _ _).ge) b → a = b := by
        intro U hU a b hab
        subst hU
        erw [← Scheme.Hom.appIso_hom'] at hab
        have h2 := congrArg (((𝒱).f (0 : Fin 2)).appIso ⊤).inv.hom hab
        simpa using h2
      intro a b hab
      exact hinj_gen (hW0eq.symm.trans
        (Scheme.Hom.image_top_eq_opensRange ((𝒱).f (0 : Fin 2))).symm) a b hab
    have haw : (Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X _ 0)
          Nat.zero_lt_one).appLE basic ⊤
          (Proj.top_le_awayι_preimage_basicOpen _ _)
          (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac) =
        (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0)))).inv.hom frac := by
      have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Proj.awayToSection_comp_awayι_appLE (MvPolynomial.isHomogeneous_X _ (0 : Fin 2))
          Nat.zero_lt_one)) frac
      simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h
    have hspec : (Spec.map (CommRingCat.ofHom
          (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0))).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of
            (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0)))).inv.hom frac) =
        (Scheme.ΓSpecIso (CommRingCat.of Γ((𝒱).X (0 : Fin 2), ⊤))).inv.hom
          (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 frac) := by
      have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0))).symm) frac
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h2
      exact h2
    have hto : ((𝒱).X (0 : Fin 2)).toSpecΓ.appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of Γ((𝒱).X (0 : Fin 2), ⊤))).inv.hom
            (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 frac)) =
        scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 frac := by
      have e := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Iso.inv_hom_id (Scheme.ΓSpecIso Γ((𝒱).X (0 : Fin 2), ⊤))))
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 frac)
      simpa only [Scheme.toSpecΓ_appTop, CommRingCat.of_carrier, CommRingCat.hom_comp,
        CommRingCat.hom_id, RingHom.comp_apply, RingHom.id_apply] using e
    have hmid : scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 frac =
        ((𝒱).f (0 : Fin 2) ≫ pullback.fst (T).X.hom (Pline).hom ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
              (MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) (if (0 : Fin 2) = 0 then 1 else -1))) 1)) *
          ((𝒰).pullbackHom q (0 : Fin 2)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0)))).inv.hom frac) := by
      have hdata := (scalingActionChartData (k := ℂ) (index := Fin 1) (0 : Fin 2)).2
        1 (MvPolynomial.X (1 - (0 : Fin 2)))
        (by simpa using MvPolynomial.isHomogeneous_X ℤᵘ (1 - (0 : Fin 2)))
      calc scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 frac =
            MvPolynomial.eval₂Hom
              ((Int.castRingHom Γ((𝒱).X (0 : Fin 2), ⊤)).comp ULift.ringEquiv.toRingHom)
              (fun j => if j = (0 : Fin 2) then 1 else
                ((𝒱).f (0 : Fin 2) ≫ pullback.fst (T).X.hom (Pline).hom ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                      (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
                  ((Scheme.ΓSpecIso (CommRingCat.of
                    (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                    (MonoidAlgebra.single (Multiplicative.ofAdd
                      (Finsupp.single (default : Fin 1)
                        (if (0 : Fin 2) = 0 then 1 else -1))) 1)) *
                ((𝒰).pullbackHom q (0 : Fin 2)).appTop.hom
                  ((Scheme.ΓSpecIso (CommRingCat.of
                    (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0)))).inv.hom frac))
              (MvPolynomial.X (1 - (0 : Fin 2))) := hdata
        _ = _ := by
            rw [MvPolynomial.eval₂Hom_X']
            exact ite_eq_right (by decide)
    have hf0act : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤
        ((𝒱).f (0 : Fin 2) ≫ act ≫ π₂) ⁻¹ᵁ basic := by
      intro x _
      change ((𝒱).f (0 : Fin 2) ≫ act ≫ π₂) x ∈ basic
      rw [hchart]
      exact hawaymem _
    have hchartTop : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤
        (scalingActionChartMap (k := ℂ) (index := Fin 1) 0) ⁻¹ᵁ basic := by
      intro x _
      exact hawaymem _
    have hspecTop : (⊤ : (Spec (CommRingCat.of Γ((𝒱).X (0 : Fin 2), ⊤))).Opens) ≤
        (Spec.map (CommRingCat.ofHom
          (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0))) ⁻¹ᵁ ⊤ :=
      (Spec.map (CommRingCat.ofHom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0))).preimage_top.ge
    have htoTop : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤
        ((𝒱).X (0 : Fin 2)).toSpecΓ ⁻¹ᵁ ⊤ :=
      ((𝒱).X (0 : Fin 2)).toSpecΓ.preimage_top.ge
    have hchartdefEq : scalingActionChartMap (k := ℂ) (index := Fin 1) 0 =
        ((𝒱).X (0 : Fin 2)).toSpecΓ ≫
          Spec.map (CommRingCat.ofHom
            (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0)) ≫
          Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X _ 0)
            Nat.zero_lt_one := rfl
    have hL : ((𝒱).f (0 : Fin 2)).appLE W0 ⊤ hf0W0
          ((act ≫ π₂).appLE basic W0 h1 (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac)) =
        scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 frac := by
      calc ((𝒱).f (0 : Fin 2)).appLE W0 ⊤ hf0W0
            ((act ≫ π₂).appLE basic W0 h1 (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac))
          = (((𝒱).f (0 : Fin 2)) ≫ act ≫ π₂).appLE basic ⊤ hf0act
              (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac) :=
            hcomp _ _ _ _ _ _ _ _
        _ = (scalingActionChartMap (k := ℂ) (index := Fin 1) 0).appLE basic ⊤ hchartTop
              (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac) :=
            happLE_congr' hchart _ _ _ _
        _ = ((𝒱).X (0 : Fin 2)).toSpecΓ.appLE ⊤ ⊤ htoTop
              ((Spec.map (CommRingCat.ofHom
                  (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0))).appLE ⊤ ⊤ hspecTop
                ((Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X _ 0)
                    Nat.zero_lt_one).appLE basic ⊤
                    (Proj.top_le_awayι_preimage_basicOpen _ _)
                    (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac))) := by
            rw [happLE_congr' hchartdefEq]
            exact (hcomp _ _ _ _ _ _ _ _).symm.trans
              (congrArg _ (hcomp _ _ _ _ _ _ _ _).symm)
        _ = ((𝒱).X (0 : Fin 2)).toSpecΓ.appTop.hom
              ((Spec.map (CommRingCat.ofHom
                  (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0))).appTop.hom
                ((Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X _ 0)
                    Nat.zero_lt_one).appLE basic ⊤
                    (Proj.top_le_awayι_preimage_basicOpen _ _)
                    (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac))) := by
            rw [happTop, happTop]
        _ = scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 frac := by
            rw [haw, hspec, hto]
    have hf0fst : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤
        ((𝒱).f (0 : Fin 2) ≫ fstP) ⁻¹ᵁ ⊤ :=
      ((𝒱).f (0 : Fin 2) ≫ fstP).preimage_top.ge
    have hf0q : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤ ((𝒱).f (0 : Fin 2) ≫ q) ⁻¹ᵁ basic := by
      intro x _
      have hx2 : ((𝒰).pullbackHom q (0 : Fin 2) ≫ (𝒰).f (0 : Fin 2)) x ∈ basic :=
        hawaymem _
      rw [Scheme.Cover.pullbackHom_map 𝒰 q (0 : Fin 2)] at hx2
      exact hx2
    have hf0q' : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤
        ((𝒰).pullbackHom q (0 : Fin 2) ≫ (𝒰).f (0 : Fin 2)) ⁻¹ᵁ basic := by
      rw [Scheme.Cover.pullbackHom_map 𝒰 q (0 : Fin 2)]
      exact hf0q
    have hpullTop : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤
        ((𝒰).pullbackHom q (0 : Fin 2)) ⁻¹ᵁ ⊤ :=
      ((𝒰).pullbackHom q (0 : Fin 2)).preimage_top.ge
    have h𝒰fTop : (⊤ : ((𝒰).X (0 : Fin 2)).Opens) ≤ (𝒰).f (0 : Fin 2) ⁻¹ᵁ basic := by
      intro x _
      exact hawaymem _
    have h𝒰f0eq : (𝒰).f (0 : Fin 2) =
        Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X _ 0)
          Nat.zero_lt_one := rfl
    have hR : ((𝒱).f (0 : Fin 2)).appLE W0 ⊤ hf0W0
          (fstP.appLE ⊤ W0 (le_top.trans fstP.preimage_top.ge) charR *
            q.appLE basic W0 le_rfl (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac)) =
        ((𝒱).f (0 : Fin 2) ≫ pullback.fst (T).X.hom (Pline).hom ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
              (MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) (if (0 : Fin 2) = 0 then 1 else -1))) 1)) *
          ((𝒰).pullbackHom q (0 : Fin 2)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0)))).inv.hom frac) := by
      calc ((𝒱).f (0 : Fin 2)).appLE W0 ⊤ hf0W0
            (fstP.appLE ⊤ W0 (le_top.trans fstP.preimage_top.ge) charR *
              q.appLE basic W0 le_rfl (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac))
          = ((𝒱).f (0 : Fin 2)).appLE W0 ⊤ hf0W0
                (fstP.appLE ⊤ W0 (le_top.trans fstP.preimage_top.ge) charR) *
              ((𝒱).f (0 : Fin 2)).appLE W0 ⊤ hf0W0
                (q.appLE basic W0 le_rfl (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac)) :=
            map_mul _ _ _
        _ = (((𝒱).f (0 : Fin 2)) ≫ fstP).appLE ⊤ ⊤ hf0fst charR *
              (((𝒱).f (0 : Fin 2)) ≫ q).appLE basic ⊤ hf0q
                (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac) := by
            rw [hcomp, hcomp]
        _ = _ := by
            congr 1
            · rw [happTop, hchardef, ← hcompTop]
              have heq : (((𝒱).f (0 : Fin 2)) ≫ fstP) ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                      (TauCeti.SplitTorus.characterGroup (Fin 1))) =
                  (𝒱).f (0 : Fin 2) ≫ pullback.fst (T).X.hom (Pline).hom ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                      (TauCeti.SplitTorus.characterGroup (Fin 1))) := by
                rw [hfstP, Over.fst_left]
                exact Category.assoc _ _ _
              rw [heq]
              rfl
            · calc (((𝒱).f (0 : Fin 2)) ≫ q).appLE basic ⊤ hf0q
                    (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac)
                  = ((𝒰).pullbackHom q (0 : Fin 2) ≫ (𝒰).f (0 : Fin 2)).appLE basic ⊤ hf0q'
                      (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac) :=
                    happLE_congr' (Scheme.Cover.pullbackHom_map 𝒰 q (0 : Fin 2)).symm
                      _ _ _ _
                _ = ((𝒰).pullbackHom q (0 : Fin 2)).appLE ⊤ ⊤ hpullTop
                      (((𝒰).f (0 : Fin 2)).appLE basic ⊤ h𝒰fTop
                        (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac)) :=
                    (hcomp _ _ _ _ _ _ _ _).symm
                _ = ((𝒰).pullbackHom q (0 : Fin 2)).appTop.hom
                      ((Scheme.ΓSpecIso (CommRingCat.of
                        (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0)))).inv.hom
                        frac) := by
                    rw [happTop]
                    congr 1
                _ = _ := rfl
    have hcore' : (act ≫ π₂).appLE basic W0 h1
          (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac) =
        fstP.appLE ⊤ W0 (le_top.trans fstP.preimage_top.ge) charR *
          q.appLE basic W0 le_rfl (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac) := by
      apply hinj
      show ((𝒱).f (0 : Fin 2)).appLE W0 ⊤ hf0W0
            ((act ≫ π₂).appLE basic W0 h1 (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac)) =
          ((𝒱).f (0 : Fin 2)).appLE W0 ⊤ hf0W0
            (fstP.appLE ⊤ W0 (le_top.trans fstP.preimage_top.ge) charR *
              q.appLE basic W0 le_rfl (Proj.awayToSection 𝒜 (MvPolynomial.X 0) frac))
      rw [hL, hR, hmid]
    rw [hr_eq, hcomp, hcomp]
    exact hcore'
  refine ⟨hW0act, hcore, ?_⟩
  intro t
  let tPoint : ComplexPoint (T).X :=
    toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
  have heval : tPoint.left.appTop.hom charR =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (t : ℂ) := by
    rw [hchardef, ← hcompTop]
    have hpt : tPoint.left ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1))) =
        Spec.map (CommRingCat.ofHom
          (ClosedPointAction.firstStage
            (ClosedPointAction.pointsEquiv.symm t)).ofConv.toRingHom) := by
      have hptleft : tPoint.left =
          (ClosedPointAction.pointsEquiv.symm t).left := by
        show (toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t).left =
          (ClosedPointAction.pointsEquiv.symm t).left
        rw [Over.comp_left, Over.toUnit_left]
        exact Category.id_comp _
      rw [hptleft]
      have hp := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
        (TauCeti.SplitTorus.characterGroup (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ ClosedPointAction.pointsEquiv.symm t)
      rw [Over.comp_left, show ClosedPointAction.baseIso.hom.left = 𝟙 S from rfl] at hp
      exact hp
    rw [hpt]
    have hnat : (Spec.map (CommRingCat.ofHom
            (ClosedPointAction.firstStage
              (ClosedPointAction.pointsEquiv.symm t)).ofConv.toRingHom)).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) 1)) 1)) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
          ((ClosedPointAction.firstStage
            (ClosedPointAction.pointsEquiv.symm t)).ofConv
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) 1)) 1)) := by
      have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (ClosedPointAction.firstStage
            (ClosedPointAction.pointsEquiv.symm t)).ofConv.toRingHom)).symm)
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (Finsupp.single (default : Fin 1) 1)) 1)
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2
      exact h2
    rw [hnat]
    congr 1
    show (ClosedPointAction.firstStage (ClosedPointAction.pointsEquiv.symm t)).ofConv
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) 1)) 1) =
      (t : ℂ)
    rw [ClosedPointAction.monomial_pullback, Finsupp.single_eq_same, zpow_one]
  have hleft : tPoint.left = (ClosedPointAction.pointsEquiv.symm t).left := by
    rw [show tPoint = toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t from rfl,
      Over.comp_left, Over.toUnit_left]
    exact Category.id_comp _
  rw [hleft] at heval
  exact heval

/-- The universal action preserves the zero chart and scales its coordinate
by a character whose value at every torus point is the corresponding unit. -/
theorem projectiveTimeCharacter :
    let U0 : (Pline).left.Opens :=
      (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0)
    let r : Γ(𝟙_ (Pline).left.Modules, U0) :=
      (Scheme.Modules.pullbackObjUnitIso
        (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))).hom.app U0
        ((pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))).pullbackSectionsLE
          (𝟙_ (Proj 𝒜).Modules) (AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0)) U0 le_rfl
          (AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
              (MvPolynomial.X (1 - (0 : Fin 2)))
              (by simpa using MvPolynomial.isHomogeneous_X ℤᵘ (1 - (0 : Fin 2))))))
    let sndP := (snd (T).X Pline).left
    let fstP := (fst (T).X Pline).left
    let act := (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left
    let W := sndP ⁻¹ᵁ U0
    ∃ (χ : Γ((T).X.left, ⊤)) (hw : W ≤ act ⁻¹ᵁ U0),
      act.appLE U0 W hw r =
        fstP.appLE ⊤ W (le_top.trans fstP.preimage_top.ge) χ * sndP.appLE U0 W le_rfl r ∧
      ∀ t : ℂˣ, (ClosedPointAction.pointsEquiv.symm t).left.appTop.hom χ =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (t : ℂ) := by
  intro U0 r sndP fstP act W
  obtain ⟨hw, h, ht⟩ := projectiveTimeCharacter_explicit
  exact ⟨_, hw, h, ht⟩

/-- The chart-0 coordinate `r = X₁/X₀` on the projective line scales by the
first torus character under any equivariant map to the projective line:
its pullback along the action is the character times its pullback along
the projection, and the character pulls back to `t` at the point `(t, y)`. -/
@[blueprint "chart_character_scaling"]
theorem chartCharacterScaling
    {Y : Over S} (aY : ModObj (T).X Y) (F : Y ⟶ Pline)
    (hF : aY.smul ≫ F =
      ((T).X ◁ F) ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul) :
    let U0 : (Pline).left.Opens :=
      (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0)
    let r : Γ(𝟙_ (Pline).left.Modules, U0) :=
      (Scheme.Modules.pullbackObjUnitIso
        (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))).hom.app U0
        ((pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))).pullbackSectionsLE
          (𝟙_ (Proj 𝒜).Modules) (AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0)) U0 le_rfl
          (AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
              (MvPolynomial.X (1 - (0 : Fin 2)))
              (by simpa using MvPolynomial.isHomogeneous_X ℤᵘ (1 - (0 : Fin 2))))))
    ∀ (V : Y.left.Opens) (hV : V ≤ F.left ⁻¹ᵁ U0),
      ∃ b : Γ(((T).X ⊗ Y).left,
          (snd (T).X Y).left ⁻¹ᵁ V ⊓ aY.smul.left ⁻¹ᵁ V),
        (Scheme.Modules.pullbackObjUnitIso aY.smul.left).hom.app
            ((snd (T).X Y).left ⁻¹ᵁ V ⊓ aY.smul.left ⁻¹ᵁ V)
            (aY.smul.left.pullbackSectionsLE (𝟙_ Y.left.Modules) V
              ((snd (T).X Y).left ⁻¹ᵁ V ⊓ aY.smul.left ⁻¹ᵁ V) inf_le_right
              ((Scheme.Modules.pullbackObjUnitIso F.left).hom.app V (F.left.pullbackSectionsLE (𝟙_ (Pline).left.Modules) U0 V hV r))) =
          b • (Scheme.Modules.pullbackObjUnitIso (snd (T).X Y).left).hom.app
            ((snd (T).X Y).left ⁻¹ᵁ V ⊓ aY.smul.left ⁻¹ᵁ V)
            ((snd (T).X Y).left.pullbackSectionsLE (𝟙_ Y.left.Modules) V
              ((snd (T).X Y).left ⁻¹ᵁ V ⊓ aY.smul.left ⁻¹ᵁ V) inf_le_left
              ((Scheme.Modules.pullbackObjUnitIso F.left).hom.app V (F.left.pullbackSectionsLE (𝟙_ (Pline).left.Modules) U0 V hV r))) ∧
        ∀ (t : ℂˣ) (y : ComplexPoint Y),
          let tPoint : ComplexPoint (T).X :=
            toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
          let p : ComplexPoint ((T).X ⊗ Y) := CartesianMonoidalCategory.lift tPoint y
          ∀ hz : (⊤ : (S).Opens) ≤
              p.left ⁻¹ᵁ ((snd (T).X Y).left ⁻¹ᵁ V ⊓ aY.smul.left ⁻¹ᵁ V),
            (Scheme.Modules.pullbackObjUnitIso p.left).hom.app ⊤
                (p.left.pullbackSectionsLE (𝟙_ ((T).X ⊗ Y).left.Modules)
                  ((snd (T).X Y).left ⁻¹ᵁ V ⊓ aY.smul.left ⁻¹ᵁ V) ⊤ hz b) =
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (t : ℂ) := by
  intro U0 r V hV
  have happTop : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) (h : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ ⊤)
      (s : Γ(X, ⊤)), f.appLE ⊤ ⊤ h s = f.appTop.hom s := by
    intro Z X f h s
    show f.appLE ⊤ ⊤ le_top s = f.appTop.hom s
    rw [Stacks.Smooth.appLE_top_top]
  have hcomp : ∀ {Z Y X : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) (U : X.Opens) (V' : Y.Opens)
      (W : Z.Opens) (e₁ : V' ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V') (s : Γ(X, U)),
      f.appLE V' W e₂ (g.appLE U V' e₁ s) =
        (f ≫ g).appLE U W (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s := by
    intro Z Y X f g U V' W e₁ e₂ s
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.appLE_comp_appLE f g U V' W e₁ e₂)) s
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h
  have happLE_congr' : ∀ {Z X : Scheme.{0}} {f g : Z ⟶ X} (h : f = g) (U : X.Opens)
      (V : Z.Opens) (e₁ : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)),
      f.appLE U V e₁ s = g.appLE U V (h ▸ e₁) s := by
    intro Z X f g h U V e₁ s
    subst h
    rfl
  set π₂ : (Pline).left ⟶ Proj 𝒜 :=
    pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) with hπ₂
  set sndY : ((T).X ⊗ Y).left ⟶ Y.left := (snd (T).X Y).left with hsndY
  set fstY : ((T).X ⊗ Y).left ⟶ (T).X.left := (fst (T).X Y).left with hfstY
  set actY : ((T).X ⊗ Y).left ⟶ Y.left := aY.smul.left with hactY
  set W : ((T).X ⊗ Y).left.Opens := sndY ⁻¹ᵁ V ⊓ actY ⁻¹ᵁ V with hWdef
  set basic : (Proj 𝒜).Opens := AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0) with hbasic
  set sndP : ((T).X ⊗ Pline).left ⟶ (Pline).left := (snd (T).X Pline).left with hsndP
  set fstP : ((T).X ⊗ Pline).left ⟶ (T).X.left := (fst (T).X Pline).left with hfstP
  set act : ((T).X ⊗ Pline).left ⟶ (Pline).left :=
    (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left with hactdef
  set TF : ((T).X ⊗ Y).left ⟶ ((T).X ⊗ Pline).left := ((T).X ◁ F).left with hTFdef
  set q : ((T).X ⊗ Pline).left ⟶ Proj 𝒜 := sndP ≫ π₂ with hqdef
  set W0 : ((T).X ⊗ Pline).left.Opens := q ⁻¹ᵁ basic with hW0def
  have hW0snd : W0 ≤ sndP ⁻¹ᵁ U0 := le_rfl
  obtain ⟨charR, hW0act, hcore, hevalT⟩ := projectiveTimeCharacter
  have hTFsnd : TF ≫ sndP = sndY ≫ F.left := by
    show ((T).X ◁ F).left ≫ (snd (T).X Pline).left = (snd (T).X Y).left ≫ F.left
    rw [Over.snd_left, Over.snd_left]
    exact Over.whiskerLeft_left_snd F
  have hTFfst : TF ≫ fstP = fstY := by
    show ((T).X ◁ F).left ≫ (fst (T).X Pline).left = (fst (T).X Y).left
    rw [Over.fst_left, Over.fst_left]
    exact Over.whiskerLeft_left_fst F
  have hWTF : W ≤ TF ⁻¹ᵁ W0 := by
    refine inf_le_left.trans ?_
    intro x hx
    have hxU : F.left (sndY x) ∈ U0 := hV hx
    have hpt : sndP (TF x) = F.left (sndY x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hTFsnd]
    show π₂ (sndP (TF x)) ∈ basic
    rw [hpt]
    exact hxU
  have hbW : W ≤ fstY ⁻¹ᵁ ⊤ := le_top.trans fstY.preimage_top.ge
  have hb_eq : (Scheme.Modules.pullbackObjUnitIso fstY).hom.app W
        (fstY.pullbackSectionsLE (𝟙_ (T).X.left.Modules) ⊤ W hbW charR) =
      fstY.appLE ⊤ W hbW charR :=
    pullbackObjUnitIso_pullbackSectionsLE fstY ⊤ W hbW charR
  refine ⟨(Scheme.Modules.pullbackObjUnitIso fstY).hom.app W
    (fstY.pullbackSectionsLE (𝟙_ (T).X.left.Modules) ⊤ W hbW charR), ?_, ?_⟩
  · erw [hb_eq, pullbackObjUnitIso_pullbackSectionsLE, pullbackObjUnitIso_pullbackSectionsLE, pullbackObjUnitIso_pullbackSectionsLE]
    have hactYF : actY ≫ F.left = TF ≫ act := by
      show aY.smul.left ≫ F.left =
        ((T).X ◁ F).left ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left
      rw [← Over.comp_left, ← Over.comp_left, hF]
    calc actY.appLE V W inf_le_right (F.left.appLE U0 V hV r)
        = (actY ≫ F.left).appLE U0 W (inf_le_right.trans (Set.preimage_mono hV)) r :=
          hcomp _ _ _ _ _ _ _ _
      _ = (TF ≫ act).appLE U0 W
            (by rw [← hactYF]; exact inf_le_right.trans (Set.preimage_mono hV)) r :=
          happLE_congr' hactYF _ _ _ _
      _ = TF.appLE W0 W hWTF (act.appLE U0 W0 hW0act r) :=
          (hcomp _ _ _ _ _ _ _ _).symm
      _ = TF.appLE W0 W hWTF
            (fstP.appLE ⊤ W0 (le_top.trans fstP.preimage_top.ge) charR *
              sndP.appLE U0 W0 hW0snd r) := by
          exact congrArg (TF.appLE W0 W hWTF).hom hcore
      _ = TF.appLE W0 W hWTF (fstP.appLE ⊤ W0 (le_top.trans fstP.preimage_top.ge) charR) *
            TF.appLE W0 W hWTF (sndP.appLE U0 W0 hW0snd r) :=
          map_mul _ _ _
      _ = (TF ≫ fstP).appLE ⊤ W (le_top.trans (TF ≫ fstP).preimage_top.ge) charR *
            (TF ≫ sndP).appLE U0 W
              (by rw [hTFsnd]; exact inf_le_left.trans (Set.preimage_mono hV)) r :=
          congrArg₂ (· * ·) (hcomp _ _ _ _ _ _ _ _) (hcomp _ _ _ _ _ _ _ _)
      _ = fstY.appLE ⊤ W hbW charR *
            (sndY ≫ F.left).appLE U0 W (inf_le_left.trans (Set.preimage_mono hV)) r :=
          congrArg₂ (· * ·) (happLE_congr' hTFfst _ _ _ _) (happLE_congr' hTFsnd _ _ _ _)
      _ = fstY.appLE ⊤ W hbW charR *
            sndY.appLE V W inf_le_left (F.left.appLE U0 V hV r) :=
          congrArg _ (hcomp _ _ _ _ _ _ _ _).symm
      _ = fstY.appLE ⊤ W hbW charR •
            sndY.appLE V W inf_le_left (F.left.appLE U0 V hV r) := rfl
  · intro t y tPoint p hz
    erw [hb_eq, pullbackObjUnitIso_pullbackSectionsLE]
    have hpfst : p.left ≫ fstY = tPoint.left := by
      show (CartesianMonoidalCategory.lift tPoint y).left ≫ (fst (T).X Y).left =
        tPoint.left
      rw [Over.lift_left, Over.fst_left, pullback.lift_fst]
    have heval : tPoint.left.appTop.hom charR =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (t : ℂ) := by
      have hleft : tPoint.left = (ClosedPointAction.pointsEquiv.symm t).left := by
        change (toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t).left = _
        rw [Over.comp_left, Over.toUnit_left]
        exact Category.id_comp _
      rw [hleft]
      exact hevalT t
    calc p.left.appLE W ⊤ hz (fstY.appLE ⊤ W hbW charR)
        = (p.left ≫ fstY).appLE ⊤ ⊤
            (hz.trans (Set.preimage_mono (le_top.trans fstY.preimage_top.ge))) charR :=
          hcomp _ _ _ _ _ _ _ _
      _ = tPoint.left.appLE ⊤ ⊤
            (by rw [← hpfst]
                exact hz.trans (Set.preimage_mono (le_top.trans fstY.preimage_top.ge))) charR :=
          happLE_congr' hpfst _ _ _ _
      _ = tPoint.left.appTop.hom charR := happTop _ _ _
      _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (t : ℂ) := heval

end HodgeAtoms
