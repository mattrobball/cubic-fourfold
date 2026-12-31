module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.api
import all HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.api
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_bridge.api
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_iter
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_proj_product_bridge
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.rebracket
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.replace
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.overProd.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "ProdSt(" A "," B ")" => StackOver.twoFibreProduct (toBaseHomL A) (toBaseHomL B)
local notation "pr₁(" A "," B ")" => (StackOver.twoFibreProductFst (toBaseHomL A) (toBaseHomL B)).left
local notation "pr₂(" A "," B ")" => (StackOver.twoFibreProductSnd (toBaseHomL A) (toBaseHomL B)).left

theorem exists_projectiveCoordinates_equiv (K : Type) [Field K] (n : ℕ)
    (X : StackOver (Spec (CommRingCat.of K))) (r : ℕ) :
    let P := Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n K)
    let D := fun _ : ULift.{0} (Fin r) => P
    let A : StackOver (Spec (CommRingCat.of K)) := ⟨schemeStack (∏ᶜ D).left, schemeStackMap (∏ᶜ D).hom⟩
    ∃ e : StackOver.Hom ProdSt(A,X) (projProductIter K (List.replicate r n) X),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (projProductIter_proj K (List.replicate r n) X).left) pr₂(A,X)) ∧
      ∀ i : Fin r, Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (projProductIter_coordinate K n r X i).left)
        (pr₁(A,X).vcomp (schemeStackMap (Pi.π D (ULift.up i)).left))) := by
  let paste : ∀ {A B C D : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (b : B ⟶ D) (a : A ⟶ D),
      (v ≫ w ≅ b) → (u ≫ b ≅ a) → ((u ≫ v) ≫ w ≅ a) :=
    fun u v w b a h j => Bicategory.associator u v w ≪≫ Bicategory.whiskerLeftIso u h ≪≫ j
  let middle : ∀ {A B C D E : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (s : A ⟶ E) (t : E ⟶ C) (z : E ⟶ D),
      (u ≫ v ≅ s ≫ t) → (t ≫ w ≅ z) → (u ≫ (v ≫ w) ≅ s ≫ z) :=
    fun u v w s t z h j => (Bicategory.associator u v w).symm ≪≫
      Bicategory.whiskerRightIso h w ≪≫ Bicategory.associator s t w ≪≫ Bicategory.whiskerLeftIso s j
  induction r with
  | zero =>
    intro P D A
    obtain ⟨a, ha, -, ⟨sa⟩⟩ := exists_schemeProduct_equiv_over_iso (piConstFinIso P 0) X
    obtain ⟨b, hb, ⟨sb⟩⟩ := exists_constOverProd_projProductIter_equiv K n X 0
    let T := projProductIter K (List.replicate 0 n) X
    let e : StackOver.Hom ProdSt(A,X) T := (show (ProdSt(A,X)).toOver ⟶ T.toOver from a ≫ b)
    exact ⟨e, ha.comp hb, ⟨paste a.left b.left _ _ _ sb sa⟩, fun i => i.elim0⟩
  | succ r ih =>
    intro P D A
    let D' := fun _ : ULift.{0} (Fin r) => P
    let Q := ∏ᶜ D'
    let B : StackOver (Spec (CommRingCat.of K)) := ⟨schemeStack Q.left, schemeStackMap Q.hom⟩
    let V := projStack K n
    let Y := ProdSt(B,X)
    let W := projProductIter K (List.replicate r n) X
    obtain ⟨i, hi, ⟨si⟩, ci⟩ := ih
    obtain ⟨g, hg, hg'⟩ := overProd_coordinates_iso P r
    obtain ⟨a, ha, ⟨sa⟩, ⟨pa⟩, ⟨qa⟩⟩ :=
      exists_overProd_rebracket_coordinates (∏ᶜ D) P Q g X
    obtain ⟨b, hb, ⟨pb⟩, ⟨sb⟩⟩ := exists_twoFibreProduct_replace_snd (X := V) i hi
    let e : StackOver.Hom ProdSt(A,X) ProdSt(V,W) :=
      (show (ProdSt(A,X)).toOver ⟶ (ProdSt(V,W)).toOver from a ≫ b)
    refine ⟨e, ha.comp hb, ⟨?_⟩, ?_⟩
    · exact paste a.left b.left _ _ _
        (middle b.left pr₂(V,W) _ pr₂(V,Y) i.left _ sb si) sa
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [← hg]
      exact ⟨paste a.left b.left _ _ _ pb pa⟩
    obtain ⟨cl⟩ := ci l
    let z := schemeStackMap (Pi.π D' (ULift.up l)).left
    let f := schemeStackMap (g.hom.left ≫ pullback.snd P.hom Q.hom)
    have hj : schemeStackMap (Pi.π D (ULift.up l.succ)).left = f.vcomp z := by
      rw [← hg' l, ← Category.assoc, schemeStackMap_comp_eq]
    rw [hj]
    refine ⟨paste a.left b.left _ _ _
      (middle b.left pr₂(V,W) _ pr₂(V,Y) i.left _ sb cl) ?_⟩
    let right : ∀ {A B C D E R : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
        (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (s : A ⟶ E) (t : E ⟶ D) (z : D ⟶ R),
        (u ≫ (v ≫ w) ≅ s ≫ t) → (u ≫ (v ≫ (w ≫ z)) ≅ s ≫ (t ≫ z)) :=
      fun u v w s t z h => Bicategory.whiskerLeftIso u (Bicategory.associator v w z).symm ≪≫
        (Bicategory.associator u (v ≫ w) z).symm ≪≫ Bicategory.whiskerRightIso h z ≪≫
        Bicategory.associator s t z
    exact right a.left pr₂(V,Y) pr₁(B,X) pr₁(A,X) f z qa

end HodgeAtoms.Stack
