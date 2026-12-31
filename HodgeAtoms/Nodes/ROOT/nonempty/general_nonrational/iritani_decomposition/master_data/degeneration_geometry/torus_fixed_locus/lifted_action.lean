module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.def.scheme_theoretic_invariance_of_zero_section_center
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_actionChild1
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import Hironaka.Scheme.BlowUp.BlowUpMap
import Hironaka.Scheme.BlowUp.FlatBaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Hironaka.Scheme.BlowUp.FlatBaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.def.scheme_theoretic_invariance_of_zero_section_center.api

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

private theorem liftedActionProof
    (X : Over S)
    (_hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    {H : Prop} (_hcodim : H)
    (_hH : H → ∀ z : Z.subscheme, Order.coheight z = 0 →
      Order.coheight (Z.subschemeι z) = r) :
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let Y : Over S := X ⊗ P
    let Zover : Over S := Over.mk (Z.subschemeι ≫ X.hom)
    let i : Zover ⊗ 𝟙_ (Over S) ⟶ X ⊗ P :=
      Over.homMk Z.subschemeι rfl ⊗ₘ scalingActionEndpoint 0
    let I_C : Y.left.IdealSheafData := i.left.ker
    let blowupData := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
      Y.left I_C
    let W : Over S := Over.mk (blowupData.2.1 ≫ Y.hom)
    let φ : W ⟶ Y := Over.homMk blowupData.2.1 (by rfl)
    let α : T ⊗ Y ⟶ Y :=
      (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul
    let pY : T ⊗ Y ⟶ Y := snd T Y
    I_C.comap α.left = I_C.comap pY.left →
    ∃ (lifted : ModObj T W),
      letI : ModObj T W := lifted
      letI : ModObj T Y := projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))
      IsModHom T φ := by
  intro P Y Zover i I_C blowupData W φ α pY hinvar
  have hφ : φ.left = I_C.blowUpπ := rfl
  have hInv : (I_C.comap ((T ◁ φ).left ≫ α.left)).IsInvertible := by
    have e1 : I_C.comap ((T ◁ φ).left ≫ α.left) =
        (I_C.comap φ.left).comap (snd T W).left := by
      have hmorph : (T ◁ φ).left ≫ pY.left = (snd T W).left ≫ φ.left := by
        simpa [pY] using congrArg Over.Hom.left (whiskerLeft_snd T φ)
      rw [Scheme.IdealSheafData.comap_comp, hinvar,
        ← Scheme.IdealSheafData.comap_comp, hmorph,
        Scheme.IdealSheafData.comap_comp]
    haveI : Flat (snd T W).left := inferInstanceAs (Flat (pullback.snd ((Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))).hom) W.hom))
    rw [e1, hφ]
    exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _
      (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I_C)
  let actS : (T ⊗ W).left ⟶ W.left :=
    Scheme.IdealSheafData.blowUp.lift I_C ((T ◁ φ).left ≫ α.left) hInv
  have hactπ : actS ≫ φ.left = (T ◁ φ).left ≫ α.left := by
    rw [hφ]
    exact Scheme.IdealSheafData.blowUp.lift_π I_C ((T ◁ φ).left ≫ α.left) hInv
  let act : T ⊗ W ⟶ W := Over.homMk actS (by
    have hW : W.hom = φ.left ≫ Y.hom := rfl
    calc actS ≫ W.hom = (actS ≫ φ.left) ≫ Y.hom := by rw [hW, Category.assoc]
      _ = ((T ◁ φ).left ≫ α.left) ≫ Y.hom := by rw [hactπ]
      _ = (T ⊗ W).hom := by rw [Category.assoc]; simp [Over.w])
  have hActφ : act ≫ φ = (T ◁ φ) ≫ α := by
    apply Over.OverMorphism.ext
    exact hactπ
  letI : ModObj T Y := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have key1 : ((MonObj.one (X := T)) ▷ W) ≫ (T ◁ φ) ≫ α = (λ_ W).hom ≫ φ := by
    have h1 : ((MonObj.one (X := T)) ▷ W) ≫ (T ◁ φ) =
        (𝟙_ (Over S) ◁ φ) ≫ ((MonObj.one (X := T)) ▷ Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
        exact congrArg (· ≫ _) (toUnit_unique _ _)
      · simp [leftUnitor_hom]
    have hone : ((MonObj.one (X := T)) ▷ Y) ≫ α = (λ_ Y).hom := ModObj.one_smul_self T Y
    rw [← Category.assoc, h1, Category.assoc, hone]
    simp [leftUnitor_hom, whiskerLeft_snd]
  have hα2 : α = projectiveLineScalingProductMorphism X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1)) := rfl
  have key2 : ((MonObj.mul (X := T)) ▷ W) ≫ (T ◁ φ) ≫ α =
      (α_ T T W).hom ≫ (T ◁ act) ≫ (T ◁ φ) ≫ α := by
    rw [← Category.assoc (T ◁ act) (T ◁ φ) α, ← whiskerLeft_comp, hActφ]
    have hnat1 : ((MonObj.mul (X := T)) ▷ W) ≫ (T ◁ φ) =
        (α_ T T W).hom ≫ (T ◁ (T ◁ φ)) ≫ (α_ T T Y).inv ≫ ((MonObj.mul (X := T)) ▷ Y) := by
      calc ((MonObj.mul (X := T)) ▷ W) ≫ (T ◁ φ)
          = ((T ⊗ T) ◁ φ) ≫ ((MonObj.mul (X := T)) ▷ Y) := (whisker_exchange _ _).symm
        _ = (((T ⊗ T) ◁ φ) ≫ (α_ T T Y).hom) ≫ (α_ T T Y).inv ≫
              ((MonObj.mul (X := T)) ▷ Y) := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
        _ = (α_ T T W).hom ≫ (T ◁ (T ◁ φ)) ≫ (α_ T T Y).inv ≫
              ((MonObj.mul (X := T)) ▷ Y) := by
            rw [associator_naturality_right]
            simp only [Category.assoc]
    have hmul : ((MonObj.mul (X := T)) ▷ Y) ≫ α =
        (α_ T T Y).hom ≫ (T ◁ α) ≫ α := ModObj.mul_smul_self T Y
    calc ((MonObj.mul (X := T)) ▷ W) ≫ (T ◁ φ) ≫ α
        = (α_ T T W).hom ≫ (T ◁ (T ◁ φ)) ≫ (α_ T T Y).inv ≫
            ((MonObj.mul (X := T)) ▷ Y) ≫ α := by
          rw [← Category.assoc, hnat1]
          simp only [Category.assoc]
      _ = (α_ T T W).hom ≫ (T ◁ (T ◁ φ)) ≫ (α_ T T Y).inv ≫ (α_ T T Y).hom ≫
            (T ◁ α) ≫ α := by rw [hmul]
      _ = (α_ T T W).hom ≫ (T ◁ (T ◁ φ)) ≫ (T ◁ α) ≫ α := by
          rw [← Category.assoc (α_ T T Y).inv (α_ T T Y).hom ((T ◁ α) ≫ α),
            Iso.inv_hom_id, Category.id_comp]
      _ = (α_ T T W).hom ≫ (T ◁ ((T ◁ φ) ≫ α)) ≫ α := by
          rw [← Category.assoc (T ◁ (T ◁ φ)) (T ◁ α) α, ← whiskerLeft_comp]
  have honeAct : ((MonObj.one (X := T)) ▷ W) ≫ act = (λ_ W).hom := by
    apply Over.OverMorphism.ext
    obtain ⟨g, hg, huniq⟩ := AlgebraicGeometry.Scheme.IdealSheafData.blowUp.existsUnique_lift (I := I_C)
      ((λ_ W).hom.left ≫ φ.left) (by
        rw [Scheme.IdealSheafData.comap_comp, hφ]
        exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _
          (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I_C))
    apply (huniq _ ?_).trans (huniq _ ?_).symm
    · show (((MonObj.one (X := T)) ▷ W).left ≫ actS) ≫ I_C.blowUpπ =
        (λ_ W).hom.left ≫ φ.left
      rw [← hφ, Category.assoc, hactπ]
      simp only [← Over.comp_left]
      exact congrArg Over.Hom.left key1
    · show (λ_ W).hom.left ≫ I_C.blowUpπ = (λ_ W).hom.left ≫ φ.left
      rw [← hφ]
  have hmulAct : ((MonObj.mul (X := T)) ▷ W) ≫ act = (α_ T T W).hom ≫ (T ◁ act) ≫ act := by
    apply Over.OverMorphism.ext
    obtain ⟨g, hg, huniq⟩ := AlgebraicGeometry.Scheme.IdealSheafData.blowUp.existsUnique_lift (I := I_C)
      ((((MonObj.mul (X := T)) ▷ W) ≫ (T ◁ φ)).left ≫ α.left) (by
        haveI : Flat (snd (T ⊗ T) W).left := inferInstanceAs (Flat (pullback.snd ((T ⊗ T)).hom W.hom))
        have e2 : I_C.comap ((((MonObj.mul (X := T)) ▷ W) ≫ (T ◁ φ)).left ≫ α.left) =
            (I_C.comap φ.left).comap (snd (T ⊗ T) W).left := by
          have h2 : (((MonObj.mul (X := T)) ▷ W) ≫ (T ◁ φ)) ≫ snd T Y =
              snd (T ⊗ T) W ≫ φ := by
            rw [Category.assoc, whiskerLeft_snd]
            simp [tensorHom_snd]
          have hmorph2 : ((((MonObj.mul (X := T)) ▷ W) ≫ (T ◁ φ)).left ≫ pY.left) =
              (snd (T ⊗ T) W).left ≫ φ.left := by
            simpa [pY] using congrArg Over.Hom.left h2
          rw [Scheme.IdealSheafData.comap_comp, hinvar,
            ← Scheme.IdealSheafData.comap_comp, hmorph2,
            Scheme.IdealSheafData.comap_comp]
        rw [e2, hφ]
        exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _
          (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I_C))
    apply (huniq _ ?_).trans (huniq _ ?_).symm
    · show ((((MonObj.mul (X := T)) ▷ W).left ≫ actS)) ≫ I_C.blowUpπ =
        (((MonObj.mul (X := T)) ▷ W) ≫ (T ◁ φ)).left ≫ α.left
      rw [← hφ, Category.assoc, hactπ]
      simp only [← Over.comp_left, Category.assoc]
    · show (((α_ T T W).hom ≫ (T ◁ act)) ≫ act).left ≫ I_C.blowUpπ =
        (((MonObj.mul (X := T)) ▷ W) ≫ (T ◁ φ)).left ≫ α.left
      rw [← hφ]
      simp only [← Over.comp_left, Category.assoc, hActφ]
      exact congrArg Over.Hom.left key2.symm
  let liftedAct : ModObj T W := ⟨act, honeAct, hmulAct⟩
  refine ⟨liftedAct, ?_⟩
  exact ⟨hActφ⟩

private theorem schemeTheoreticInvarianceProof
    (X : Over S)
    (_hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    {H : Prop} (_hcodim : H)
    (_hH : H → ∀ z : Z.subscheme, Order.coheight z = 0 →
      Order.coheight (Z.subschemeι z) = r) :
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let Y : Over S := X ⊗ P
    let Zover : Over S := Over.mk (Z.subschemeι ≫ X.hom)
    let i : Zover ⊗ 𝟙_ (Over S) ⟶ X ⊗ P :=
      Over.homMk Z.subschemeι rfl ⊗ₘ scalingActionEndpoint 0
    let I_C : Y.left.IdealSheafData := i.left.ker
    let blowupData := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
      Y.left I_C
    let W : Over S := Over.mk (blowupData.2.1 ≫ Y.hom)
    let φ : W ⟶ Y := Over.homMk blowupData.2.1 (by rfl)
    let α : T ⊗ Y ⟶ Y :=
      (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul
    let pY : T ⊗ Y ⟶ Y := snd T Y
    I_C.comap α.left = I_C.comap pY.left := by
  intro P Y Zover i I_C blowupData W φ α pY
  let C : Over S := Zover ⊗ 𝟙_ (Over S)
  have hα : α = projectiveLineScalingProductMorphism X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1)) := rfl
  have hchart : (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul =
      projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := rfl
  have hfix : (T ◁ i) ≫ α = snd T C ≫ i := by
    rw [hα]
    apply CartesianMonoidalCategory.hom_ext
    · rw [projectiveLineScalingProductMorphism_def, comp_lift, lift_fst, whiskerLeft_snd_assoc,
        Category.assoc]
    · rw [projectiveLineScalingProductMorphism_def, comp_lift, lift_snd, ← Category.assoc, comp_lift,
        whiskerLeft_fst, whiskerLeft_snd_assoc, tensorHom_snd, hchart]
      have hE : (T ◁ scalingActionEndpoint 0) ≫ projectiveLineScalingMorphism =
          snd T (𝟙_ (Over S)) ≫ scalingActionEndpoint 0 :=
        scalingActionEndpoint_fixed 0
      have hwhisk : lift (fst T C)
          (snd T C ≫ snd Zover (𝟙_ (Over S)) ≫ scalingActionEndpoint 0) =
          (T ◁ snd Zover (𝟙_ (Over S))) ≫ (T ◁ scalingActionEndpoint 0) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, Category.assoc, whiskerLeft_fst, whiskerLeft_fst]
        · rw [lift_snd, Category.assoc, whiskerLeft_snd]
          have h2 : (T ◁ snd Zover (𝟙_ (Over S)) ≫ snd T (𝟙_ (Over S))) ≫
              scalingActionEndpoint 0 =
              (snd T C ≫ snd Zover (𝟙_ (Over S))) ≫ scalingActionEndpoint 0 := by
            rw [whiskerLeft_snd]
          conv_rhs => rw [← Category.assoc]
          exact h2.symm
      rw [hwhisk, Category.assoc, hE, ← Category.assoc, whiskerLeft_snd, Category.assoc]
      have hsnd : i ≫ snd X P =
          snd Zover (𝟙_ (Over S)) ≫ scalingActionEndpoint 0 := by
        dsimp only [i]
        rw [tensorHom_snd]
      rw [← hsnd, ← Category.assoc]
  have hinvar : I_C.comap α.left = I_C.comap pY.left := by
    have hcomm : (T ◁ i) ≫ snd T Y = snd T C ≫ i := whiskerLeft_snd T i
    have hpb_over : IsPullback (T ◁ i) (snd T C) (snd T Y) i := by
      let e : (T ⊗ C) ≅ pullback (snd T Y) i := {
        hom := pullback.lift (T ◁ i) (snd T C) hcomm
        inv := lift (pullback.fst (snd T Y) i ≫ fst T Y) (pullback.snd (snd T Y) i)
        hom_inv_id := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [whiskerLeft_fst]
          · simp
        inv_hom_id := by
          apply pullback.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · simp [whiskerLeft_fst]
            · simp [hcomm, pullback.condition]
          · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
            exact lift_snd _ _ }
      exact IsPullback.of_iso_pullback ⟨hcomm⟩ e (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have hpb_s : IsPullback (T ◁ i).left (snd T C).left (snd T Y).left i.left :=
      (Stacks.CategoryTheory.Over.isPullback_iff_left _ _ _ _ hcomm).1 hpb_over
    haveI : IsClosedImmersion i.left := by
      let a1 := (Over.homMk Z.subschemeι rfl : Zover ⟶ X).left
      let b1 := (scalingActionEndpoint (B := S) 0).left
      have ha1 : IsClosedImmersion a1 :=
        inferInstanceAs (IsClosedImmersion Z.subschemeι)
      have hb1 : IsClosedImmersion b1 := inferInstance
      let m1 := pullback.map Zover.hom (𝟙_ (Over S)).hom X.hom (𝟙_ (Over S)).hom a1 (𝟙 _)
        (𝟙 _) (by rw [Category.comp_id]; exact (Over.w (Over.homMk Z.subschemeι rfl : Zover ⟶ X)).symm) (by simp)
      let m2 := pullback.map X.hom (𝟙_ (Over S)).hom X.hom P.hom (𝟙 _) b1 (𝟙 _)
        (by simp) (by rw [Category.comp_id]; exact (Over.w (scalingActionEndpoint (B := S) 0)).symm)
      have sqA : IsPullback m1 (pullback.fst Zover.hom (𝟙_ (Over S)).hom)
          (pullback.fst X.hom (𝟙_ (Over S)).hom) a1 :=
        IsPullback.of_right (h₁₂ := pullback.snd X.hom (𝟙_ (Over S)).hom)
          (by simpa only [m1, a1, Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id, Over.w] using
            (IsPullback.of_hasPullback Zover.hom (𝟙_ (Over S)).hom).flip)
          (by simp [m1]) (IsPullback.of_hasPullback X.hom (𝟙_ (Over S)).hom).flip
      have sqB : IsPullback m2 (pullback.snd X.hom (𝟙_ (Over S)).hom)
          (pullback.snd X.hom P.hom) b1 :=
        IsPullback.of_right (h₁₂ := pullback.fst X.hom P.hom)
          (by have hbw : b1 ≫ P.hom = (𝟙_ (Over S)).hom := Over.w _; simpa only [m2, b1, Stacks.CategoryTheory.Limits.pullback.map_fst, Category.comp_id, hbw] using IsPullback.of_hasPullback X.hom (𝟙_ (Over S)).hom)
          (by simp [m2]) (IsPullback.of_hasPullback X.hom P.hom)
      haveI : IsClosedImmersion m1 := MorphismProperty.of_isPullback sqA.flip ha1
      haveI : IsClosedImmersion m2 := MorphismProperty.of_isPullback sqB.flip hb1
      have hi_eq : i.left = m1 ≫ m2 := by
        dsimp only [i]
        rw [Over.tensorHom_left]
        apply pullback.hom_ext <;> simp [m1, m2, a1] <;> rfl <;> rfl
      rw [hi_eq]
      infer_instance
    have hkerp : (T ◁ i).left.ker = I_C.comap pY.left :=
      Scheme.IdealSheafData.ker_eq_comap_of_isPullback i.left hpb_s
    letI : ModObj T Y := projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    let gA : T ⊗ Y ⟶ T ⊗ Y := lift (fst T Y) α
    let dA : T ⊗ Y ⟶ T ⊗ Y :=
      lift (fst T Y) (lift (fst T Y ≫ GrpObj.inv) (snd T Y) ≫ α)
    have hgAdA : gA ≫ dA = 𝟙 (T ⊗ Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [gA, dA]
      · have h1 : gA ≫ dA ≫ snd T Y =
            (fst T Y ≫ GrpObj.inv) • (fst T Y • snd T Y) := by
          simp only [gA, dA, ← Category.assoc, comp_lift, lift_fst, lift_snd,
            CategoryTheory.ModObj.comp_smul, CategoryTheory.Hom.smul_def, lift_fst_snd,
            Category.id_comp]; rfl
        rw [Category.assoc, h1, Category.id_comp]
        exact inv_smul_smul _ _
    have hugA : (T ◁ i) ≫ gA = (T ◁ i) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [gA, whiskerLeft_fst]
      · simp only [gA, Category.assoc, lift_snd]
        rw [hfix, hcomm]
    have hfixpt : (fst T C) • (snd T C ≫ i) = snd T C ≫ i := by
      have hlift : lift (fst T C) (snd T C ≫ i) = (T ◁ i) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, whiskerLeft_fst]
          rfl
        · simp only [lift_snd]
          exact hcomm.symm
      rw [CategoryTheory.Hom.smul_def, hlift]
      exact hfix
    have hudA : (T ◁ i) ≫ dA = (T ◁ i) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [dA, whiskerLeft_fst]
      · have h1 : (T ◁ i) ≫ dA ≫ snd T Y =
            (fst T C ≫ GrpObj.inv) • (snd T C ≫ i) := by
          simp only [dA, ← Category.assoc, comp_lift, lift_snd, whiskerLeft_fst_assoc, hcomm,
            CategoryTheory.Hom.smul_def]; rw [whiskerLeft_fst T i]
        rw [Category.assoc, h1, ← hfixpt, hcomm]
        exact inv_smul_smul _ _
    have hgAle : ((T ◁ i).left.ker).comap gA.left ≤ (T ◁ i).left.ker :=
      Scheme.IdealSheafData.comap_le_ker_of_le_ker
        (p := 𝟙 (T ⊗ C).left) (φ := (T ◁ i).left) (φ' := (T ◁ i).left) (g := gA.left)
        (by simpa using congrArg Over.Hom.left hugA) le_rfl
    have hker_le : (T ◁ i).left.ker ≤ ((T ◁ i).left.ker).comap gA.left := by
      have hdAle : ((T ◁ i).left.ker).comap dA.left ≤ (T ◁ i).left.ker :=
        Scheme.IdealSheafData.comap_le_ker_of_le_ker
          (p := 𝟙 (T ⊗ C).left) (φ := (T ◁ i).left) (φ' := (T ◁ i).left) (g := dA.left)
          (by simpa using congrArg Over.Hom.left hudA) le_rfl
      have h2 : (((T ◁ i).left.ker).comap dA.left).comap gA.left ≤
          ((T ◁ i).left.ker).comap gA.left :=
        Scheme.IdealSheafData.comap_mono gA.left hdAle
      rw [← Scheme.IdealSheafData.comap_comp] at h2
      have hgAdAs : gA.left ≫ dA.left = 𝟙 (T ⊗ Y).left := by
        simpa using congrArg Over.Hom.left hgAdA
      rw [hgAdAs] at h2
      simpa using h2
    have hαgA : α = gA ≫ pY := by simp [gA, pY]
    calc I_C.comap α.left = ((T ◁ i).left.ker).comap gA.left := by
          rw [hαgA]
          simp only [Over.comp_left, Scheme.IdealSheafData.comap_comp]
          rw [← hkerp]
      _ = (T ◁ i).left.ker := le_antisymm hgAle hker_le
      _ = I_C.comap pY.left := hkerp
  exact hinvar


/-- Let `S = Spec ℂ`, let `X → S` be smooth and connected projective, and let `Z ↪ X` be
smooth and connected of codimension `r ≥ 2`. Formally, the codimension input may be any `H : Prop`
with evidence `_hcodim : H` and a map `_hH` to the assertion that every generic scheme point
`z : Z` (that is, `Order.coheight z = 0`) has ambient codimension
`Order.coheight (Z.subschemeι z) = r`; the default proof also accepts this assertion directly
and the pointwise finite-coheight formulation established by `coheight_subscheme_add_codimension`.
Let `T = Gₘ` act trivially on `X` and by the standard scaling `a · [v₀:v₁] = [v₀:a v₁]` on
`P = ℙ¹_S`, and put `Y = X ×_S P`. Let `i : Z ×_S {0} ↪ Y` be the product closed immersion
using the canonical endpoint `[1:0]`, and let `I_C = ker(i_*)` be its defining ideal sheaf. For
the canonical blowup `W = Bl_(I_C)(Y)` and blowdown `φ̂ : W → Y` supplied by
`ROOT.nonempty.general_nonrational.blowup`, the product action preserves the center
scheme-theoretically (`I_C.comap α = I_C.comap p`) and there exists a native algebraic `T`-action
`ModObj T W` for which `φ̂` is an equivariant morphism (`IsModHom T φ̂`). This states existence
of the lift on this specified blowup and the canonical blowdown, not on an arbitrary replacement. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action"]
theorem liftedActionOnZeroSectionBlowup
    (X : Over S)
    (_hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    {H : Prop} (_hcodim : H)
    (_hH : H → ∀ z : Z.subscheme, Order.coheight z = 0 →
      Order.coheight (Z.subschemeι z) = r := by
      first
        | exact id
        | exact fun h z hz => by
            obtain ⟨m, hm, hm'⟩ := h z
            have hm0 : m = 0 := by
              rw [hz] at hm
              exact_mod_cast hm
            subst hm0
            simpa using hm'.symm) :
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let Y : Over S := X ⊗ P
    let Zover : Over S := Over.mk (Z.subschemeι ≫ X.hom)
    let i : Zover ⊗ 𝟙_ (Over S) ⟶ X ⊗ P :=
      Over.homMk Z.subschemeι rfl ⊗ₘ scalingActionEndpoint 0
    let I_C : Y.left.IdealSheafData := i.left.ker
    let blowupData := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
      Y.left I_C
    let W : Over S := Over.mk (blowupData.2.1 ≫ Y.hom)
    let φ : W ⟶ Y := Over.homMk blowupData.2.1 (by rfl)
    HodgeAtoms.schemeTheoreticInvarianceOfZeroSectionCenter X _hX Z r _hr
        (HodgeAtoms.coheight_subscheme_add_codimension X _hX Z r (_hH _hcodim)) ∧
      ∃ (lifted : ModObj T W),
        letI : ModObj T W := lifted
        letI : ModObj T Y := projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1))
        IsModHom T φ := by
  intro P Y Zover i I_C blowupData W φ
  let α : T ⊗ Y ⟶ Y :=
    (projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul
  let pY : T ⊗ Y ⟶ Y := snd T Y
  have hinvar : I_C.comap α.left = I_C.comap pY.left :=
    schemeTheoreticInvarianceProof X _hX Z r _hr _hcodim _hH
  constructor
  · exact (schemeTheoreticInvarianceOfZeroSectionCenter_iff X _hX Z r _hr _).mpr hinvar
  · exact liftedActionProof X _hX Z r _hr _hcodim _hH hinvar

end HodgeAtoms
