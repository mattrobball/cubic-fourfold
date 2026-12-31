module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_total_public.torsorPullbackFst_isModHom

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

/-- Each point of the second base and identification of the pulled-back torsors yields a unique
section of `W` over `q` by composing the resulting pair of maps on the first torsor with the
quotient map. This is the pullback-torsor form of
`HodgeAtoms.Stack.overlap_section_exists`. -/
theorem overlap_section_exists_of_pullback {t : ℕ} {v d : ℤ}
    (a c : EdidinGrahamStablePair (K := K) t v d)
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
    ∀ z : I, ∃! σ, R z σ := by
  dsimp only
  rintro ⟨t', φz⟩
  let A := a.pair.torsorObject
  let C := c.pair.torsorObject
  let T' : Over S := Over.mk (q ≫ a.pair.quotient.hom)
  let b : T' ⟶ a.pair.quotient := Over.homMk q rfl
  let W' : Over S := (Over.map a.pair.quotient.hom).obj W
  let Pobj := QuotientStack.pullbackObj b A
  let Qobj := QuotientStack.pullbackObj t' C
  let P : Over S := pullback A.π b
  let Q : Over S := pullback C.π t'
  letI : ModObj (T t) (pullback A.π b) := Pobj.act
  letI : ModObj (T t) (pullback C.π t') := Qobj.act
  letI : ModObj (T t) A.E := A.act
  letI : ModObj (T t) C.E := C.act
  let p : P ⟶ A.E := pullback.fst A.π b
  let φ : P ⟶ C.E := (φz.u ≫ pullback.fst C.π t') ≫ 𝟙 C.E
  haveI hTorsP : IsFppfGTorsor (G := T t) (E := P) (pullback.snd A.π b) := Pobj.isTorsor
  have hp : IsModHom (T t) p := by
    exact torsorPullbackFst_isModHom (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) A b
  have hC : IsModHom (T t) (pullback.fst C.π t') := by
    exact torsorPullbackFst_isModHom (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) C t'
  have hzu : IsModHom (T t) φz.u := φz.equivariant
  have hφ : IsModHom (T t) φ := by
    dsimp only [φ]
    infer_instance
  obtain ⟨hWpb, hWinv⟩ := (HodgeAtoms.isAlgebraicAssociatedBundle_iff
    (ModObj.smul (M := T t) (X := A.E))
    (ModObj.smul (M := T t) (X := C.E))
    A.π W cover).mp hW
  have hΦ_act : γ[T t, P] ≫ lift p φ =
      MonoidalCategoryStruct.whiskerLeft (T t) (lift p φ) ≫
        lift
          (MonoidalCategoryStruct.whiskerLeft (T t) (fst A.E C.E) ≫ γ[T t, A.E])
          (MonoidalCategoryStruct.whiskerLeft (T t) (snd A.E C.E) ≫ γ[T t, C.E]) := by
    apply hom_ext
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
      have hsmul : γ[T t, P] ≫ p =
          MonoidalCategoryStruct.whiskerLeft (T t) p ≫ γ[T t, A.E] :=
        IsModHom.smul_hom (A := T t) (f := p)
      have hw : MonoidalCategoryStruct.whiskerLeft (T t) p =
          MonoidalCategoryStruct.whiskerLeft (T t) (lift p φ) ≫
            MonoidalCategoryStruct.whiskerLeft (T t) (fst A.E C.E) := by
        rw [← MonoidalCategory.whiskerLeft_comp, lift_fst]
      rw [hsmul, hw, Category.assoc]
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
      have hsmul : γ[T t, P] ≫ φ =
          MonoidalCategoryStruct.whiskerLeft (T t) φ ≫ γ[T t, C.E] :=
        IsModHom.smul_hom (A := T t) (f := φ)
      have hw : MonoidalCategoryStruct.whiskerLeft (T t) φ =
          MonoidalCategoryStruct.whiskerLeft (T t) (lift p φ) ≫
            MonoidalCategoryStruct.whiskerLeft (T t) (snd A.E C.E) := by
        rw [← MonoidalCategory.whiskerLeft_comp, lift_snd]
      rw [hsmul, hw, Category.assoc]
  let g : P ⟶ W' := lift p φ ≫ cover
  have hInv : γ[T t, P] ≫ g = snd (T t) P ≫ g := by
    dsimp only [g]
    rw [← Category.assoc, hΦ_act, Category.assoc, hWinv, whiskerLeft_snd_assoc]
  obtain ⟨h, hh, huniq⟩ :=
    IsFppfGTorsor.existsUnique_descend (G := T t)
      (pullback.snd A.π b) g hInv
  let πW : W' ⟶ a.pair.quotient := Over.homMk W.hom rfl
  have hcover_w : cover ≫ πW = fst A.E C.E ≫ A.π := by
    simpa [πW] using hWpb.w
  have h_over_q : h ≫ πW = b := by
    apply Over.OverMorphism.ext
    have hcomp : (pullback.snd A.π b) ≫ (h ≫ πW) =
        (pullback.snd A.π b) ≫ b := by
      rw [← Category.assoc, hh]
      dsimp only [g]
      rw [Category.assoc, hcover_w, ← Category.assoc, lift_fst]
      exact pullback.condition
    have hleft := congrArg Over.Hom.left hcomp
    simp only [Over.comp_left] at hleft
    have hc := (cancel_epi (pullback.snd A.π b).left).mp hleft
    simpa only [Over.comp_left] using hc
  have hσw : h.left ≫ W.hom = q := by
    have hleft := congrArg Over.Hom.left h_over_q
    simpa [b, πW, Over.comp_left, Over.homMk_left] using hleft
  let σ : Over.mk q ⟶ W := Over.homMk h.left hσw
  have hR : pullback.lift (pullback.fst A.π b).left φ.left
      ((pullback.fst A.π b).w.trans φ.w.symm) ≫ cover.left =
      (pullback.snd A.π b).left ≫ σ.left := by
    have hleft := congrArg Over.Hom.left hh
    simp only [Over.comp_left] at hleft
    dsimp only [g, p] at hleft
    rw [Over.comp_left, Over.lift_left] at hleft
    change pullback.lift (pullback.fst A.π b).left φ.left
      ((pullback.fst A.π b).w.trans φ.w.symm) ≫ cover.left =
      (pullback.snd A.π b).left ≫ h.left
    exact hleft.symm
  refine ⟨σ, ?_, ?_⟩
  · change pullback.lift (pullback.fst A.π b).left φ.left
      ((pullback.fst A.π b).w.trans φ.w.symm) ≫ cover.left =
      (pullback.snd A.π b).left ≫ σ.left
    exact hR
  · intro σ' hR'
    let h' : T' ⟶ W' := Over.homMk σ'.left (by
      change σ'.left ≫ (W.hom ≫ a.pair.quotient.hom) = q ≫ a.pair.quotient.hom
      rw [← Category.assoc, σ'.w]
      rfl)
    have hh' : (pullback.snd A.π b) ≫ h' = g := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left]
      change (pullback.snd A.π b).left ≫ σ'.left = g.left
      dsimp only [g, p]
      rw [Over.comp_left, Over.lift_left]
      exact hR'.symm
    have heq : h' = h := huniq h' hh'
    apply Over.OverMorphism.ext
    change σ'.left = h.left
    exact congrArg Over.Hom.left heq

end HodgeAtoms.Stack

