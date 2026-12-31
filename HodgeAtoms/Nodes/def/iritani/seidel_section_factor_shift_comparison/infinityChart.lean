module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap.chart_data.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineProjModel
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent
import StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.ChartBasicOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry Polynomial MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "ℤᵘ" => ULift.{0} ℤ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) ℤᵘ
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
local notation "U₁" => Proj.basicOpen 𝒜 (MvPolynomial.X 1)
local notation "s₁" => Proj.awayToSection 𝒜 (MvPolynomial.X 1)
  (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 1) 1
    (MvPolynomial.X (R := ℤᵘ) (0 : Fin 2)) (MvPolynomial.isHomogeneous_X ℤᵘ (0 : Fin 2)))

/-- The reciprocal coordinate identifies the infinity chart with the
affine line and vanishes at the infinity endpoint. -/
theorem projectiveInfinityChart :
    let z := (scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫ π₂
    ∃ (k : Spec (CommRingCat.of ℤ[X]) ⟶ Proj 𝒜) (_ : IsOpenImmersion k)
      (hk : ⊤ ≤ k ⁻¹ᵁ U₁) (hz : ⊤ ≤ z ⁻¹ᵁ U₁),
      k.opensRange = U₁ ∧
      k.appLE U₁ ⊤ hk s₁ = (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv Polynomial.X ∧
      z.appLE U₁ ⊤ hz s₁ = 0 := by
  intro z
  let R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 1))
  let chartMap : Spec R ⟶ Proj 𝒜 :=
    Proj.awayι 𝒜 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X _ 1) Nat.zero_lt_one
  have : IsOpenImmersion chartMap :=
    IsOpenImmersion.comp (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 1)
      (MvPolynomial.isHomogeneous_X _ 1) Nat.zero_lt_one).inv (U₁).ι
  let frac : R := HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 1) 1
    (MvPolynomial.X (R := ℤᵘ) (0 : Fin 2)) (MvPolynomial.isHomogeneous_X ℤᵘ (0 : Fin 2))
  have hι : ⊤ ≤ chartMap ⁻¹ᵁ U₁ := Proj.top_le_awayι_preimage_basicOpen _ _
  have haw : chartMap.appLE U₁ ⊤ hι s₁ = (Scheme.ΓSpecIso R).inv frac :=
    ConcreteCategory.congr_hom
      (Proj.awayToSection_comp_awayι_appLE (MvPolynomial.isHomogeneous_X ℤᵘ (1 : Fin 2))
        Nat.zero_lt_one) frac
  let E : ℤ[X] ≃+* R := (Polynomial.mapEquiv (ULift.ringEquiv : ℤᵘ ≃+* ℤ).symm).trans
    (Stacks.AlgebraicGeometry.projectiveLineProjChartRingEquiv ℤᵘ 1)
  have hE : E Polynomial.X = frac := by
    dsimp only [E]
    rw [RingEquiv.trans_apply, Polynomial.mapEquiv_apply, Polynomial.map_X,
      Stacks.AlgebraicGeometry.projectiveLineProjChartRingEquiv_X]
    rfl
  let e : CommRingCat.of ℤ[X] ≅ R := E.toCommRingCatIso
  let φ := e.inv
  have hk : ⊤ ≤ (Spec.map φ ≫ chartMap) ⁻¹ᵁ U₁ :=
    (show ⊤ ≤ (Spec.map φ) ⁻¹ᵁ ⊤ from le_top).trans ((Spec.map φ).preimage_mono hι)
  have hz : ⊤ ≤ z ⁻¹ᵁ U₁ := by
    dsimp only [z]
    rw [scalingActionEndpoint_preimage_basicOpen, ite_eq_left rfl, Scheme.basicOpen_one]
  refine ⟨Spec.map φ ≫ chartMap, inferInstance, hk, hz, ?_, ?_, ?_⟩
  · rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact Proj.opensRange_awayι 𝒜 _ _ _
  · have he : (Spec.map φ ≫ chartMap).appLE U₁ ⊤ hk s₁ =
        (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv frac) := by
      erw [← haw, ← Stacks.Smooth.appLE_top_top, ← ConcreteCategory.comp_apply (chartMap.appLE U₁ ⊤ hι),
        Scheme.Hom.appLE_comp_appLE]
    refine he.trans ((ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality φ).symm frac).trans ?_)
    change (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv (E.symm frac) = _
    rw [← hE, E.symm_apply_apply]
  · have : AlgebraicGeometry.IsReduced (𝟙_ (Over S)).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced S)
    apply AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot
    refine (Stacks.ProjChartBasicOpen.basicOpen_appLE_awayToSection_mk 𝒜 z
      (MvPolynomial.isHomogeneous_X _ 1) Nat.zero_lt_one 1 (MvPolynomial.X (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X _ 0) hz).trans ?_
    dsimp only [z]
    rw [scalingActionEndpoint_preimage_basicOpen, ite_eq_right (by decide), Scheme.basicOpen_zero,
      inf_bot_eq]

/-- A relation between two chart pullbacks can be tested after
parametrizing the entire inverse image of the chart by an open immersion. -/
theorem weightEquation_of_openChart {Y V Q A : Scheme.{0}}
    (a q : Y ⟶ Q) (b : V ⟶ Y) [IsOpenImmersion b]
    (chartMap : A ⟶ Q) (p r : V ⟶ A) (ha : b ≫ a = p ≫ chartMap) (hq : b ≫ q = r ≫ chartMap)
    (U : Q.Opens) (hb : b.opensRange = q ⁻¹ᵁ U) (hi : ⊤ ≤ chartMap ⁻¹ᵁ U)
    (s : Γ(Q, U)) (w : Γ(Y, ⊤))
    (h : p.appTop (chartMap.appLE U ⊤ hi s) = b.appTop w * r.appTop (chartMap.appLE U ⊤ hi s)) :
    ∃ hle : q ⁻¹ᵁ U ≤ a ⁻¹ᵁ U,
      a.appLE U (q ⁻¹ᵁ U) hle s =
        Y.presheaf.map (q ⁻¹ᵁ U).leTop.op w * q.appLE U (q ⁻¹ᵁ U) le_rfl s := by
  have hle : q ⁻¹ᵁ U ≤ a ⁻¹ᵁ U := by
    rw [← hb]
    rintro _ ⟨x, rfl⟩
    change (b ≫ a) x ∈ U
    rw [ha]
    exact hi (show p x ∈ (⊤ : A.Opens) from trivial)
  have ht : ⊤ ≤ b ⁻¹ᵁ (q ⁻¹ᵁ U) := by
    rw [← hb, ← Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.preimage_image_eq]
  have inj {O : Y.Opens} (e : O = b ''ᵁ ⊤) (ho : ⊤ ≤ b ⁻¹ᵁ O) :
      Function.Injective (b.appLE O ⊤ ho).hom := by
    subst O
    intro x y he
    erw [← Scheme.Hom.appIso_hom'] at he
    have hxy := congrArg (b.appIso ⊤).inv.hom he
    simpa using hxy
  have trans (f : Y ⟶ Q) (g : V ⟶ A) (he : b ≫ f = g ≫ chartMap) (hf : q ⁻¹ᵁ U ≤ f ⁻¹ᵁ U) :
      b.appLE (q ⁻¹ᵁ U) ⊤ ht (f.appLE U (q ⁻¹ᵁ U) hf s) = g.appTop (chartMap.appLE U ⊤ hi s) := by
    erw [← Stacks.Smooth.appLE_top_top, ← ConcreteCategory.comp_apply (f.appLE _ _ _),
      Scheme.Hom.appLE_comp_appLE, ← ConcreteCategory.comp_apply (chartMap.appLE _ _ _),
      Scheme.Hom.appLE_comp_appLE, Stacks.AlgebraicGeometry.Scheme.Hom.appLE_congr_hom he]
  have hw : b.appLE (q ⁻¹ᵁ U) ⊤ ht (Y.presheaf.map (q ⁻¹ᵁ U).leTop.op w) = b.appTop w := by
    erw [← ConcreteCategory.comp_apply (Y.presheaf.map (q ⁻¹ᵁ U).leTop.op),
      Scheme.Hom.map_appLE, Stacks.Smooth.appLE_top_top]
  refine ⟨hle, inj (hb.symm.trans (Scheme.Hom.image_top_eq_opensRange b).symm) ht ?_⟩
  rw [map_mul, trans a p ha hle, trans q r hq le_rfl, hw, h]

/-- On the chart at infinity the scaling action multiplies the
reciprocal coordinate by the inverse character. -/
theorem projectiveInfinityCharacter :
    let χ : Γ((T).left, ⊤) :=
      (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1))) 1))
    let a := (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left ≫ π₂
    let q := (snd T Pline).left ≫ π₂
    ∃ hle : q ⁻¹ᵁ U₁ ≤ a ⁻¹ᵁ U₁,
      a.appLE U₁ (q ⁻¹ᵁ U₁) hle s₁ =
        (T ⊗ Pline).left.presheaf.map (q ⁻¹ᵁ U₁).leTop.op ((fst T Pline).left.appTop χ) *
          q.appLE U₁ (q ⁻¹ᵁ U₁) le_rfl s₁ := by
  intro χ a q
  let 𝒰 := (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
    (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤᵘ) (fun i => MvPolynomial.isHomogeneous_X _ i)
    (fun _ => Nat.zero_lt_one)
    (AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 2) ℤᵘ)).openCover
  let 𝒱 := 𝒰.pullback₁ q
  let b := 𝒱.f (1 : Fin 2)
  let chartMap := 𝒰.f (1 : Fin 2)
  let r := 𝒰.pullbackHom q (1 : Fin 2)
  let R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 1))
  let frac : R := HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 1) 1
    (MvPolynomial.X (R := ℤᵘ) (0 : Fin 2)) (MvPolynomial.isHomogeneous_X ℤᵘ (0 : Fin 2))
  let φ : R ⟶ CommRingCat.of Γ(𝒱.X (1 : Fin 2), ⊤) :=
    CommRingCat.ofHom (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 1)
  let p := (𝒱.X (1 : Fin 2)).toSpecΓ ≫ Spec.map φ
  have ha : b ≫ a = p ≫ chartMap := by
    dsimp only [a, p]
    erw [projectiveLineChartAction_smul, Category.assoc _ (Spec.map φ)]
    exact (projectiveLineScaling_on_chart (k := ℂ) (index := Fin 1) 1).trans
      (scalingActionChartData (k := ℂ) (index := Fin 1) 1).1
  have hq : b ≫ q = r ≫ chartMap := (Scheme.Cover.pullbackHom_map 𝒰 q (1 : Fin 2)).symm
  have : IsOpenImmersion chartMap := IsOpenImmersion.comp
    (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 1)
      (MvPolynomial.isHomogeneous_X _ 1) Nat.zero_lt_one).inv (U₁).ι
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.fst q chartMap))
  have hb : b.opensRange = q ⁻¹ᵁ U₁ := by
    change (pullback.fst q chartMap).opensRange = _
    rw [Scheme.Hom.opensRange_pullbackFst]
    exact congrArg (fun O => q ⁻¹ᵁ O) (Proj.opensRange_awayι 𝒜 (MvPolynomial.X 1)
      (MvPolynomial.isHomogeneous_X _ 1) Nat.zero_lt_one)
  have hi : ⊤ ≤ chartMap ⁻¹ᵁ U₁ := Proj.top_le_awayι_preimage_basicOpen _ _
  refine weightEquation_of_openChart a q b chartMap p r ha hq U₁ hb hi s₁ _ ?_
  have haw : chartMap.appLE U₁ ⊤ hi s₁ = (Scheme.ΓSpecIso R).inv frac :=
    ConcreteCategory.congr_hom
      (Proj.awayToSection_comp_awayι_appLE (MvPolynomial.isHomogeneous_X ℤᵘ (1 : Fin 2))
        Nat.zero_lt_one) frac
  have hp : p.appTop ((Scheme.ΓSpecIso R).inv frac) = φ frac := by
    dsimp only [p]
    rw [Scheme.Hom.comp_appTop, ← ConcreteCategory.comp_apply (Scheme.ΓSpecIso R).inv,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
  rw [haw]
  refine hp.trans ?_
  have he := (scalingActionChartData (k := ℂ) (index := Fin 1) 1).2 1
    (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.isHomogeneous_X _ 0)
  rw [MvPolynomial.eval₂Hom_X', ite_eq_right (by decide : (0 : Fin 2) ≠ 1)] at he
  refine he.trans ?_
  erw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  rfl

end HodgeAtoms
