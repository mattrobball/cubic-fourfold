module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorPullbackFst_isModHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.torsor_hom
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Each section of W over q is induced by a point of the second base and an identification of the pulled-back torsors. -/
theorem overlap_section_surjective {t : ℕ} {v d : ℤ} (a c : EdidinGrahamStablePair (K := K) t v d)
    (W : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ c.pair.torsorObject.E ⟶ (Over.map a.pair.quotient.hom).obj W)
    (w : (Over.map a.pair.quotient.hom).obj W ⟶ c.pair.quotient)
    (hW : letI := a.pair.torsorObject.act
      letI := c.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := T t) (X := a.pair.torsorObject.E))
        (ModObj.smul (M := T t) (X := c.pair.torsorObject.E)) a.pair.torsorObject.π W cover)
    (hw : IsPullback cover (snd a.pair.torsorObject.E c.pair.torsorObject.E) w c.pair.torsorObject.π)
    {U : Scheme.{u}} (q : U ⟶ a.pair.quotient.left) :
    let A := a.pair.torsorObject
    let C := c.pair.torsorObject
    let b : Over.mk (q ≫ a.pair.quotient.hom) ⟶ a.pair.quotient := Over.homMk q rfl
    let I := Σ t' : Over.mk (q ≫ a.pair.quotient.hom) ⟶ c.pair.quotient,
      QuotientStackHom (QuotientStack.pullbackObj b A) (QuotientStack.pullbackObj t' C)
    let R := fun (z : I) (σ : Over.mk q ⟶ W) =>
      let φ := (z.2.u ≫ pullback.fst C.π z.1) ≫ 𝟙 C.E
      pullback.lift (pullback.fst A.π b).left φ.left
        ((pullback.fst A.π b).w.trans φ.w.symm) ≫ cover.left =
        (pullback.snd A.π b).left ≫ σ.left
    ∀ σ : Over.mk q ⟶ W, ∃ z : I, R z σ := by
  dsimp only
  intro σ
  let A := a.pair.torsorObject
  let C := c.pair.torsorObject
  let T' : Over S := Over.mk (q ≫ a.pair.quotient.hom)
  let b : T' ⟶ a.pair.quotient := Over.homMk q rfl
  let σ' : T' ⟶ (Over.map a.pair.quotient.hom).obj W :=
    Over.homMk σ.left (by
      rw [Over.map_obj_hom, ← Category.assoc, Over.w σ]
      rfl)
  have hσ'_left : σ'.left = σ.left := rfl
  let W_hom : (Over.map a.pair.quotient.hom).obj W ⟶ a.pair.quotient :=
    Over.homMk W.hom rfl
  have hσW : σ' ≫ W_hom = b := by
    apply Over.OverMorphism.ext
    change σ.left ≫ W.hom = q
    exact Over.w σ
  let tC : T' ⟶ c.pair.quotient := σ' ≫ w
  letI : ModObj (T t) A.E := A.act
  letI : ModObj (T t) C.E := C.act
  obtain ⟨hpb, hInv⟩ :=
    (HodgeAtoms.isAlgebraicAssociatedBundle_iff
      (ModObj.smul (M := T t) (X := A.E))
      (ModObj.smul (M := T t) (X := C.E)) A.π W cover).mp hW
  let L : pullback A.π b ⟶ A.E ⊗ C.E :=
    hpb.lift (pullback.snd A.π b ≫ σ') (pullback.fst A.π b) (by
      rw [Category.assoc, hσW, pullback.condition])
  have hL_cover : L ≫ cover = pullback.snd A.π b ≫ σ' := hpb.lift_fst _ _ _
  have hL_fst : L ≫ fst A.E C.E = pullback.fst A.π b := hpb.lift_snd _ _ _
  let diagAct : (T t) ⊗ (A.E ⊗ C.E) ⟶ A.E ⊗ C.E :=
    lift ((T t) ◁ fst A.E C.E ≫ ModObj.smul (M := T t) (X := A.E))
      ((T t) ◁ snd A.E C.E ≫ ModObj.smul (M := T t) (X := C.E))
  have hdiag_fst : diagAct ≫ fst A.E C.E =
      ((T t) ◁ fst A.E C.E) ≫ ModObj.smul (M := T t) (X := A.E) := by
    dsimp only [diagAct]
    exact CartesianMonoidalCategory.lift_fst _ _
  have hdiag_snd : diagAct ≫ snd A.E C.E =
      ((T t) ◁ snd A.E C.E) ≫ ModObj.smul (M := T t) (X := C.E) := by
    dsimp only [diagAct]
    exact CartesianMonoidalCategory.lift_snd _ _
  have hdiag_cover : diagAct ≫ cover =
      snd (T t) (A.E ⊗ C.E) ≫ cover := hInv
  letI : ModObj (T t) (pullback A.π b) := pullbackModObj A.π b A.isTorsor.actOver
  letI : ModObj (T t) (pullback C.π tC) := pullbackModObj C.π tC C.isTorsor.actOver
  have hModA : IsModHom (T t) (pullback.fst A.π b) :=
    torsorPullbackFst_isModHom
      (G := TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) A b
  have hModC : IsModHom (T t) (pullback.fst C.π tC) :=
    torsorPullbackFst_isModHom
      (G := TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) C tC
  have hModC_whisker :
      ModObj.smul (M := T t) (X := pullback C.π tC) ≫ pullback.fst C.π tC =
        ((T t) ◁ pullback.fst C.π tC) ≫ ModObj.smul (M := T t) (X := C.E) := by
    simpa only [CategoryTheory.MonoidalCategory.selfLeftAction_actionHomRight] using hModC.smul_hom
  have hActZ_snd :
      ModObj.smul (M := T t) (X := pullback A.π b) ≫ pullback.snd A.π b =
        snd (T t) (pullback A.π b) ≫ pullback.snd A.π b :=
    (QuotientStack.pullback_isFppfGTorsor b A).1.actOver
  have hActW_snd :
      ModObj.smul (M := T t) (X := pullback C.π tC) ≫ pullback.snd C.π tC =
        snd (T t) (pullback C.π tC) ≫ pullback.snd C.π tC :=
    (QuotientStack.pullback_isFppfGTorsor tC C).1.actOver
  have hLcover_eq :
      (ModObj.smul (M := T t) (X := pullback A.π b) ≫ L) ≫ cover =
        snd (T t) (pullback A.π b) ≫ (pullback.snd A.π b ≫ σ') := by
    calc
      (ModObj.smul (M := T t) (X := pullback A.π b) ≫ L) ≫ cover
          = ModObj.smul (M := T t) (X := pullback A.π b) ≫ (L ≫ cover) := by
              rw [Category.assoc]
      _ = ModObj.smul (M := T t) (X := pullback A.π b) ≫
            (pullback.snd A.π b ≫ σ') := by rw [hL_cover]
      _ = (ModObj.smul (M := T t) (X := pullback A.π b) ≫
            pullback.snd A.π b) ≫ σ' := by rw [← Category.assoc]
      _ = (snd (T t) (pullback A.π b) ≫ pullback.snd A.π b) ≫ σ' := by
            rw [hActZ_snd]
      _ = snd (T t) (pullback A.π b) ≫ (pullback.snd A.π b ≫ σ') := by
            rw [Category.assoc]
  have hLfst_eq :
      (ModObj.smul (M := T t) (X := pullback A.π b) ≫ L) ≫ fst A.E C.E =
        ((T t) ◁ pullback.fst A.π b) ≫ ModObj.smul (M := T t) (X := A.E) := by
    calc
      (ModObj.smul (M := T t) (X := pullback A.π b) ≫ L) ≫ fst A.E C.E
          = ModObj.smul (M := T t) (X := pullback A.π b) ≫ (L ≫ fst A.E C.E) := by
              rw [Category.assoc]
      _ = ModObj.smul (M := T t) (X := pullback A.π b) ≫ pullback.fst A.π b := by
              rw [hL_fst]
      _ = ((T t) ◁ pullback.fst A.π b) ≫ ModObj.smul (M := T t) (X := A.E) := by
              exact hModA.smul_hom
  have hRcover :
      (((T t) ◁ L) ≫ diagAct) ≫ cover =
        snd (T t) (pullback A.π b) ≫ (pullback.snd A.π b ≫ σ') := by
    rw [Category.assoc, hdiag_cover, ← Category.assoc, whiskerLeft_snd,
      Category.assoc, hL_cover]
  have hRfst :
      (((T t) ◁ L) ≫ diagAct) ≫ fst A.E C.E =
        ((T t) ◁ pullback.fst A.π b) ≫ ModObj.smul (M := T t) (X := A.E) := by
    calc
      (((T t) ◁ L) ≫ diagAct) ≫ fst A.E C.E
          = ((T t) ◁ L) ≫ (diagAct ≫ fst A.E C.E) := by rw [Category.assoc]
      _ = ((T t) ◁ L) ≫
            (((T t) ◁ fst A.E C.E) ≫ ModObj.smul (M := T t) (X := A.E)) := by
              rw [hdiag_fst]
      _ = (((T t) ◁ L) ≫ ((T t) ◁ fst A.E C.E)) ≫
            ModObj.smul (M := T t) (X := A.E) := by rw [← Category.assoc]
      _ = ((T t) ◁ (L ≫ fst A.E C.E)) ≫
            ModObj.smul (M := T t) (X := A.E) := by rw [← whiskerLeft_comp]
      _ = ((T t) ◁ pullback.fst A.π b) ≫
            ModObj.smul (M := T t) (X := A.E) := by rw [hL_fst]
  have hL_smul :
      ModObj.smul (M := T t) (X := pullback A.π b) ≫ L =
        ((T t) ◁ L) ≫ diagAct := by
    apply hpb.hom_ext
    · rw [hLcover_eq, hRcover]
    · rw [hLfst_eq, hRfst]
  have ht : (L ≫ snd A.E C.E) ≫ C.π = pullback.snd A.π b ≫ tC := by
    calc
      (L ≫ snd A.E C.E) ≫ C.π
          = L ≫ (snd A.E C.E ≫ C.π) := by rw [Category.assoc]
      _ = L ≫ (cover ≫ w) := by rw [hw.w.symm]
      _ = (L ≫ cover) ≫ w := by rw [← Category.assoc]
      _ = (pullback.snd A.π b ≫ σ') ≫ w := by rw [hL_cover]
      _ = pullback.snd A.π b ≫ tC := by rw [Category.assoc]
  let u : pullback A.π b ⟶ pullback C.π tC :=
    pullback.lift (L ≫ snd A.E C.E) (pullback.snd A.π b) ht
  have hu_fst : u ≫ pullback.fst C.π tC = L ≫ snd A.E C.E := by
    dsimp only [u]
    rw [pullback.lift_fst]
  have hu_snd : u ≫ pullback.snd C.π tC = pullback.snd A.π b := by
    dsimp only [u]
    rw [pullback.lift_snd]
  have hu_equiv : IsModHom (T t) u := by
    refine ⟨?_⟩
    apply pullback.hom_ext
    · calc
        (ModObj.smul (M := T t) (X := pullback A.π b) ≫ u) ≫
            pullback.fst C.π tC
            = ModObj.smul (M := T t) (X := pullback A.π b) ≫
                (u ≫ pullback.fst C.π tC) := by rw [Category.assoc]
        _ = ModObj.smul (M := T t) (X := pullback A.π b) ≫
              (L ≫ snd A.E C.E) := by rw [hu_fst]
        _ = (ModObj.smul (M := T t) (X := pullback A.π b) ≫ L) ≫
              snd A.E C.E := by rw [← Category.assoc]
        _ = (((T t) ◁ L) ≫ diagAct) ≫ snd A.E C.E := by rw [hL_smul]
        _ = ((T t) ◁ L) ≫ (diagAct ≫ snd A.E C.E) := by rw [Category.assoc]
        _ = ((T t) ◁ L) ≫
              (((T t) ◁ snd A.E C.E) ≫ ModObj.smul (M := T t) (X := C.E)) := by
                rw [hdiag_snd]
        _ = (((T t) ◁ L) ≫ ((T t) ◁ snd A.E C.E)) ≫
              ModObj.smul (M := T t) (X := C.E) := by rw [← Category.assoc]
        _ = ((T t) ◁ (L ≫ snd A.E C.E)) ≫
              ModObj.smul (M := T t) (X := C.E) := by rw [← whiskerLeft_comp]
        _ = ((T t) ◁ (u ≫ pullback.fst C.π tC)) ≫
              ModObj.smul (M := T t) (X := C.E) := by rw [← hu_fst]
        _ = (((T t) ◁ u) ≫ ModObj.smul (M := T t) (X := pullback C.π tC)) ≫
              pullback.fst C.π tC := by
            rw [whiskerLeft_comp, Category.assoc, ← hModC_whisker,
              ← Category.assoc]
    · calc
        (ModObj.smul (M := T t) (X := pullback A.π b) ≫ u) ≫
            pullback.snd C.π tC
            = ModObj.smul (M := T t) (X := pullback A.π b) ≫
                (u ≫ pullback.snd C.π tC) := by rw [Category.assoc]
        _ = ModObj.smul (M := T t) (X := pullback A.π b) ≫
              pullback.snd A.π b := by rw [hu_snd]
        _ = snd (T t) (pullback A.π b) ≫ pullback.snd A.π b := hActZ_snd
        _ = snd (T t) (pullback A.π b) ≫ (u ≫ pullback.snd C.π tC) := by
              rw [← hu_snd]
        _ = (((T t) ◁ u) ≫ ModObj.smul (M := T t) (X := pullback C.π tC)) ≫
              pullback.snd C.π tC := by
            rw [← Category.assoc, ← whiskerLeft_snd, Category.assoc,
              ← hActW_snd, Category.assoc]
  letI : IsFppfGTorsor (G := T t) (pullback.snd A.π b) :=
    (QuotientStack.pullback_isFppfGTorsor b A).1
  letI : IsFppfGTorsor (G := T t) (pullback.snd C.π tC) :=
    (QuotientStack.pullback_isFppfGTorsor tC C).1
  haveI : IsModHom (T t) u := hu_equiv
  have hIso : IsIso u :=
    isIso_of_torsor_hom (S0 := S) (G := T t) (E := pullback A.π b)
      (E' := pullback C.π tC) (π := pullback.snd A.π b)
      (π' := pullback.snd C.π tC) (κ := u) (hκ := hu_snd)
      (heq := fun X g l => IsModHom.map_smul u g l)
  have hterm : ∀ {Z : Over S} (f g : Z ⟶ Over.mk (𝟙 S)), f = g := by
    intro Z f g
    apply Over.OverMorphism.ext
    have hf : f.left ≫ 𝟙 S = Z.hom := Over.w f
    have hg : g.left ≫ 𝟙 S = Z.hom := Over.w g
    simpa using hf.trans hg.symm
  have hEpsC : (QuotientStack.pullbackObj tC C).eps =
      pullback.fst C.π tC ≫ C.eps := rfl
  have hEpsA : (QuotientStack.pullbackObj b A).eps =
      pullback.fst A.π b ≫ A.eps := rfl
  have hu_eps : u ≫ (QuotientStack.pullbackObj tC C).eps =
      (QuotientStack.pullbackObj b A).eps := by
    rw [hEpsC, hEpsA]
    calc
      u ≫ (pullback.fst C.π tC ≫ C.eps)
          = (u ≫ pullback.fst C.π tC) ≫ C.eps := by rw [← Category.assoc]
      _ = (L ≫ snd A.E C.E) ≫ C.eps := by rw [hu_fst]
      _ = L ≫ (snd A.E C.E ≫ C.eps) := by rw [Category.assoc]
      _ = L ≫ (fst A.E C.E ≫ A.eps) := by
            rw [hterm (snd A.E C.E ≫ C.eps) (fst A.E C.E ≫ A.eps)]
      _ = (L ≫ fst A.E C.E) ≫ A.eps := by rw [← Category.assoc]
      _ = pullback.fst A.π b ≫ A.eps := by rw [hL_fst]
  let uHom : QuotientStackHom (QuotientStack.pullbackObj b A)
      (QuotientStack.pullbackObj tC C) :=
    { u := u
      overT := hu_snd
      isIso := hIso
      equivariant := hu_equiv
      commutes := hu_eps }
  refine ⟨⟨tC, uHom⟩, ?_⟩
  let φ : pullback A.π b ⟶ C.E := (u ≫ pullback.fst C.π tC) ≫ 𝟙 C.E
  change pullback.lift (pullback.fst A.π b).left φ.left
      ((pullback.fst A.π b).w.trans φ.w.symm) ≫ cover.left =
    (pullback.snd A.π b).left ≫ σ.left
  have hφ_left : φ.left = (u ≫ pullback.fst C.π tC).left := by
    dsimp only [φ]
    rw [Over.comp_left, Over.id_left, Category.comp_id]
  have hL_left : L.left =
      pullback.lift (pullback.fst A.π b).left φ.left
        ((pullback.fst A.π b).w.trans φ.w.symm) := by
    apply Over.tensorObj_ext
    · trans (pullback.fst A.π b).left
      · have h := congrArg (fun f : pullback A.π b ⟶ A.E => f.left) hL_fst
        simpa only [Over.comp_left, Over.fst_left] using h
      · exact (pullback.lift_fst _ _ _).symm
    · trans φ.left
      · have h1 : (L ≫ snd A.E C.E).left =
            L.left ≫ pullback.snd A.E.hom C.E.hom := by
          rw [Over.comp_left, Over.snd_left]
        calc
          L.left ≫ pullback.snd A.E.hom C.E.hom
              = (L ≫ snd A.E C.E).left := h1.symm
          _ = (u ≫ pullback.fst C.π tC).left := by rw [← hu_fst]
          _ = φ.left := hφ_left.symm
      · exact (pullback.lift_snd _ _ _).symm
  calc
    pullback.lift (pullback.fst A.π b).left φ.left
        ((pullback.fst A.π b).w.trans φ.w.symm) ≫ cover.left
        = L.left ≫ cover.left := by rw [← hL_left]
    _ = (L ≫ cover).left := by rw [Over.comp_left]
    _ = (pullback.snd A.π b ≫ σ').left := by rw [hL_cover]
    _ = (pullback.snd A.π b).left ≫ σ'.left := by rw [Over.comp_left]
    _ = (pullback.snd A.π b).left ≫ σ.left := by rw [hσ'_left]

end HodgeAtoms.Stack
