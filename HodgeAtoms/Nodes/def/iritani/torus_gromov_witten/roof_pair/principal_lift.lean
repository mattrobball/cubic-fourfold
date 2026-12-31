module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.mixed_descend
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- A map of mixed spaces over a map of the bases lifts to the principal covers, with the given
map of torsors as parameter. -/
theorem exists_principalCover_lift {m r : ℕ} {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) m v d) (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    {Q Q' : StackOver S}
    (p : StackOver.Hom Q (quotientStackOver (Grp.X GT(m)) (Over.mk (𝟙 S))))
    (q : StackOver.Hom Q' (quotientStackOver (Grp.X GT(r)) (Over.mk (𝟙 S))))
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E)
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hl : l.left ≫ b.pair.torsorObject.π.left = a.pair.torsorObject.π.left ≫ b₀)
    (g : (a.mixed p).X.toSchPseudofunctor ⟶ (b.mixed q).X.toSchPseudofunctor)
    (hg : g ≫ (StackOver.twoFibreProductSnd q b.classifying).left =
      (StackOver.twoFibreProductSnd p a.classifying).left ≫ schemeStackMap b₀) :
    ∃ Λ : (a.principalCover p).X.toSchPseudofunctor ⟶ (b.principalCover q).X.toSchPseudofunctor,
      Λ ≫ (b.principalProjection q).left = (a.principalProjection p).left ≫ g ∧
      ∀ x : (a.principalCover p).X.toSchPseudofunctor.CoGrothendieck,
        (show x.base ⟶ b.pair.torsorObject.E.left from ((map Λ).obj x).fiber.snd.down.as) =
          (show x.base ⟶ a.pair.torsorObject.E.left from x.fiber.snd.down.as) ≫ l.left := by
  let bmA := (StackOver.twoFibreProductSnd p a.classifying).left
  let bmB := (StackOver.twoFibreProductSnd q b.classifying).left
  let zA := (a.principalProjection p).left
  let πA := schemeStackMap a.pair.torsorObject.π.left
  let πB := schemeStackMap b.pair.torsorObject.π.left
  let sA := TauCeti.Stack.twoFiberProduct.snd.{1, 0} bmA πA
  obtain ⟨j⟩ : Nonempty (((zA ≫ g) ≫ bmB :
      (a.principalCover p).X.toSchPseudofunctor ⟶ _) ≅ ((sA ≫ schemeStackMap l.left) ≫ πB)) := by
    refine ⟨eqToIso (strongTrans_eq_of_pt (P := yoneda.obj b.pair.quotient.left) fun V x => ?_)⟩
    have h₁ := congrArg (fun F : (a.mixed p).X.toSchPseudofunctor ⟶
        (schemeStack b.pair.quotient.left).toSchPseudofunctor =>
      pt (yoneda.obj b.pair.quotient.left)
        ((F.app ⟨op V⟩).toFunctor.obj ((zA.app ⟨op V⟩).toFunctor.obj x))) hg
    have h₂ : (show V ⟶ a.pair.quotient.left from x.fst.snd.down.as) =
        (show V ⟶ a.pair.torsorObject.E.left from x.snd.down.as) ≫ a.pair.torsorObject.π.left :=
      hom_eq (yoneda.obj a.pair.quotient.left) x.iso.hom
    refine h₁.trans ?_
    change (show V ⟶ a.pair.quotient.left from x.fst.snd.down.as) ≫ b₀ =
      ((show V ⟶ a.pair.torsorObject.E.left from x.snd.down.as) ≫ l.left) ≫ b.pair.torsorObject.π.left
    rw [h₂, Category.assoc, Category.assoc, hl]
  exact ⟨TauCeti.Stack.twoFiberProduct.lift.{1, 0} bmB πB (zA ≫ g) (sA ≫ schemeStackMap l.left) j,
    twoFiberProductLift_fst _ _ _ _ _, fun _ => rfl⟩

/-- Families carried to one another over a map of bases have isomorphic base maps on covers. -/
theorem family_base_iso {P P' A B D E Y Z : SchPseudofunctor.{0}} (zA : P ⟶ A) (zB : P' ⟶ B)
    (Λ : P ⟶ P') (Φ : A ⟶ D) (Ψ : B ⟶ E) (α : D ⟶ E) (sY : D ⟶ Y) (sZ : E ⟶ Z) (b : Y ⟶ Z)
    (bmA : A ⟶ Y) (bmB : B ⟶ Z) (g : A ⟶ B) (ia : Φ ≫ sY ≅ bmA) (ib : Ψ ≫ sZ ≅ bmB)
    (hbase : α ≫ sZ ≅ sY ≫ b) (hΛ : Λ ≫ zB = zA ≫ g) (hg : g ≫ bmB = bmA ≫ b) :
    Nonempty ((Λ ≫ zB ≫ Ψ) ≫ sZ ≅ (zA ≫ Φ ≫ α) ≫ sZ) := by
  have e₁ : (Λ ≫ zB ≫ Ψ) ≫ sZ ≅ (Λ ≫ zB) ≫ bmB :=
    Bicategory.whiskerRightIso (Bicategory.associator Λ zB Ψ).symm sZ ≪≫
      Bicategory.associator (Λ ≫ zB) Ψ sZ ≪≫ Bicategory.whiskerLeftIso (Λ ≫ zB) ib
  have e₂ : (zA ≫ Φ ≫ α) ≫ sZ ≅ zA ≫ (bmA ≫ b) :=
    Bicategory.associator zA (Φ ≫ α) sZ ≪≫ Bicategory.whiskerLeftIso zA
      (Bicategory.associator Φ α sZ ≪≫ Bicategory.whiskerLeftIso Φ hbase ≪≫
        (Bicategory.associator Φ sY _).symm ≪≫ Bicategory.whiskerRightIso ia _)
  have e₃ : (Λ ≫ zB) ≫ bmB ≅ zA ≫ (bmA ≫ b) :=
    eqToIso (congrArg (· ≫ bmB) hΛ) ≪≫ Bicategory.associator zA g bmB ≪≫
      Bicategory.whiskerLeftIso zA (eqToIso hg)
  exact ⟨e₁ ≪≫ e₃ ≪≫ e₂.symm⟩

/-- Two maps carrying one family to isomorphic families on a cover, composed with the family. -/
theorem family_cover_iso {P P' A B D E : SchPseudofunctor.{0}} (zA : P ⟶ A) (zB : P' ⟶ B)
    (Λ : P ⟶ P') (Φ : A ⟶ D) (Ψ : B ⟶ E) (α : D ⟶ E) (f g : A ⟶ B)
    (i : f ≫ Ψ ≅ Φ ≫ α) (hΛ : Λ ≫ zB = zA ≫ g) (c : Λ ≫ zB ≫ Ψ ≅ zA ≫ Φ ≫ α) :
    Nonempty ((zA ≫ f) ≫ Ψ ≅ (zA ≫ g) ≫ Ψ) :=
  ⟨Bicategory.associator zA f Ψ ≪≫ Bicategory.whiskerLeftIso zA i ≪≫ c.symm ≪≫
    (Bicategory.associator Λ zB Ψ).symm ≪≫ eqToIso (congrArg (· ≫ Ψ) hΛ)⟩

end HodgeAtoms
