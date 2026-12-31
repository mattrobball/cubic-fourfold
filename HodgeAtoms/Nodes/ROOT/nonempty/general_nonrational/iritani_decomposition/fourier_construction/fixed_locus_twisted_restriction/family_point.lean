module
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {S : Scheme.{u}} {G T : Over S} {Q F : StackOver S}

/-- The change of group followed by the product map has the change of group on the group
coordinate. -/
theorem bigJFixed_family_point_fst (σ : G ⟶ T) (w : StackOver.Hom Q F) :
    (groupSchemeActionProductChangeGroup σ Q ≫ₛ (groupSchemeActionProductMap T w).left) ≫ₛ
        actFst (G := T) F.toBase =
      actFst (G := G) Q.toBase ≫ₛ schemeStackMap σ.left := by
  have h1 : (groupSchemeActionProductChangeGroup σ Q ≫ₛ (groupSchemeActionProductMap T w).left) ≫ₛ
      actFst (G := T) F.toBase = groupSchemeActionProductChangeGroup σ Q ≫ₛ
        ((groupSchemeActionProductMap T w).left ≫ₛ actFst (G := T) F.toBase) :=
    Category.assoc (obj := StackInGroupoids.{u}) _ _ _
  have h2 : (groupSchemeActionProductMap T w).left ≫ₛ actFst (G := T) F.toBase =
      actFst (G := T) Q.toBase := groupSchemeActionProductMap_left_fst T w
  exact h1.trans ((congrArg (fun k => groupSchemeActionProductChangeGroup σ Q ≫ₛ k) h2).trans
    (groupSchemeActionProductChangeGroup_fst σ Q))

/-- The change of group followed by the product map has the given map on the second
coordinate. -/
theorem bigJFixed_family_point_snd (σ : G ⟶ T) (w : StackOver.Hom Q F) :
    (groupSchemeActionProductChangeGroup σ Q ≫ₛ (groupSchemeActionProductMap T w).left) ≫ₛ
        groupSchemeActionProjectionPseudofunctor T F =
      groupSchemeActionProjectionPseudofunctor G Q ≫ₛ (w.left : StackInGroupoids.Hom Q.X F.X) := by
  have h1 : (groupSchemeActionProductChangeGroup σ Q ≫ₛ (groupSchemeActionProductMap T w).left) ≫ₛ
      groupSchemeActionProjectionPseudofunctor T F = groupSchemeActionProductChangeGroup σ Q ≫ₛ
        ((groupSchemeActionProductMap T w).left ≫ₛ groupSchemeActionProjectionPseudofunctor T F) :=
    Category.assoc (obj := StackInGroupoids.{u}) _ _ _
  have h2 : (groupSchemeActionProductMap T w).left ≫ₛ groupSchemeActionProjectionPseudofunctor T F =
      groupSchemeActionProjectionPseudofunctor T Q ≫ₛ (w.left : StackInGroupoids.Hom Q.X F.X) :=
    groupSchemeActionProductMap_left_snd T w
  have h3 : groupSchemeActionProductChangeGroup σ Q ≫ₛ
      (groupSchemeActionProjectionPseudofunctor T Q ≫ₛ (w.left : StackInGroupoids.Hom Q.X F.X)) =
      (groupSchemeActionProductChangeGroup σ Q ≫ₛ groupSchemeActionProjectionPseudofunctor T Q) ≫ₛ
        (w.left : StackInGroupoids.Hom Q.X F.X) :=
    (Category.assoc (obj := StackInGroupoids.{u}) _ _ _).symm
  exact h1.trans ((congrArg (fun k => groupSchemeActionProductChangeGroup σ Q ≫ₛ k) h2).trans
    (h3.trans (congrArg (fun k => k ≫ₛ (w.left : StackInGroupoids.Hom Q.X F.X))
      (groupSchemeActionProductChangeGroup_snd σ Q))))

/-- Sections of the two action products over the identity, with group points `z` and its
image under the change of group, are carried to each other by the change of group followed
by the product map. -/
theorem bigJFixed_family_point (σ : G ⟶ T) (w : StackOver.Hom Q F) (z : Over.mk (𝟙 S) ⟶ G)
    (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G Q).X)
    (sF : StackInGroupoids.Hom F.X (groupSchemeActionProduct T F).X)
    (hQ : sQ ≫ₛ actFst (G := G) Q.toBase = Q.toBase ≫ₛ schemeStackMap z.left)
    (hQ' : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor G Q =
      Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor)
    (hF : sF ≫ₛ actFst (G := T) F.toBase = F.toBase ≫ₛ schemeStackMap (z ≫ σ).left)
    (hF' : sF ≫ₛ groupSchemeActionProjectionPseudofunctor T F =
      Pseudofunctor.StrongTrans.id F.X.toSchPseudofunctor) :
    sQ ≫ₛ (groupSchemeActionProductChangeGroup σ Q ≫ₛ (groupSchemeActionProductMap T w).left) =
      (w.left : StackInGroupoids.Hom Q.X F.X) ≫ₛ sF := by
  have va : ∀ {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D),
      (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) :=
    fun a b c => Category.assoc (obj := StackInGroupoids.{u}) a b c
  have hw : (w.left : StackInGroupoids.Hom Q.X F.X) ≫ₛ F.toBase = Q.toBase := Over.w w
  have e1 : (sQ ≫ₛ (groupSchemeActionProductChangeGroup σ Q ≫ₛ
      (groupSchemeActionProductMap T w).left)) ≫ₛ actFst (G := T) F.toBase =
      Q.toBase ≫ₛ schemeStackMap (z.left ≫ σ.left) :=
    (va _ _ _).trans ((congrArg (fun k => sQ ≫ₛ k) (bigJFixed_family_point_fst σ w)).trans
      ((va _ _ _).symm.trans ((congrArg (fun k => k ≫ₛ schemeStackMap σ.left) hQ).trans
        ((va _ _ _).trans (congrArg (fun k => Q.toBase ≫ₛ k)
          (schemeStackMap_comp_eq z.left σ.left).symm)))))
  have e2 : ((w.left : StackInGroupoids.Hom Q.X F.X) ≫ₛ sF) ≫ₛ actFst (G := T) F.toBase =
      Q.toBase ≫ₛ schemeStackMap (z.left ≫ σ.left) :=
    (va _ _ _).trans ((congrArg (fun k => (w.left : StackInGroupoids.Hom Q.X F.X) ≫ₛ k) hF).trans
      ((va _ _ _).symm.trans (congrArg (fun k => k ≫ₛ schemeStackMap (z ≫ σ).left) hw)))
  have e3 : (sQ ≫ₛ (groupSchemeActionProductChangeGroup σ Q ≫ₛ
      (groupSchemeActionProductMap T w).left)) ≫ₛ groupSchemeActionProjectionPseudofunctor T F =
      (w.left : StackInGroupoids.Hom Q.X F.X) :=
    (va _ _ _).trans ((congrArg (fun k => sQ ≫ₛ k) (bigJFixed_family_point_snd σ w)).trans
      ((va _ _ _).symm.trans ((congrArg
        (fun k => k ≫ₛ (w.left : StackInGroupoids.Hom Q.X F.X)) hQ').trans
        (Category.id_comp (obj := StackInGroupoids.{u}) _))))
  have e4 : ((w.left : StackInGroupoids.Hom Q.X F.X) ≫ₛ sF) ≫ₛ
      groupSchemeActionProjectionPseudofunctor T F = (w.left : StackInGroupoids.Hom Q.X F.X) :=
    (va _ _ _).trans ((congrArg (fun k => (w.left : StackInGroupoids.Hom Q.X F.X) ≫ₛ k) hF').trans
      (Category.comp_id (obj := StackInGroupoids.{u}) _))
  exact equivariantLinearization_hbq_action_product_hom_ext (S := S) (G := T)
    (toBase := F.toBase) (e1.trans e2.symm) (e3.trans e4.symm)

/-- The comparison cell between the two composites of the family point is an equality
arrow on the second coordinate at every point. -/
theorem bigJFixed_family_point_cell (σ : G ⟶ T) (w : StackOver.Hom Q F) (z : Over.mk (𝟙 S) ⟶ G)
    (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G Q).X)
    (sF : StackInGroupoids.Hom F.X (groupSchemeActionProduct T F).X)
    (hQ : sQ ≫ₛ actFst (G := G) Q.toBase = Q.toBase ≫ₛ schemeStackMap z.left)
    (hQ' : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor G Q =
      Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor)
    (hF : sF ≫ₛ actFst (G := T) F.toBase = F.toBase ≫ₛ schemeStackMap (z ≫ σ).left)
    (hF' : sF ≫ₛ groupSchemeActionProjectionPseudofunctor T F =
      Pseudofunctor.StrongTrans.id F.X.toSchPseudofunctor) :
    ∃ α : Cell(Q.X,(groupSchemeActionProduct T F).X;
        sQ ≫ₛ (groupSchemeActionProductChangeGroup σ Q ≫ₛ (groupSchemeActionProductMap T w).left),
        (w.left : StackInGroupoids.Hom Q.X F.X) ≫ₛ sF),
      ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Q.X.toSchPseudofunctor.obj V),
        ∃ p, fib[groupSchemeActionProjectionPseudofunctor T F,V].map (cellAt α.hom V x) =
          eqToHom p := by
  have aux : ∀ {a b : StackInGroupoids.Hom Q.X (groupSchemeActionProduct T F).X} (H : a = b)
      (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Q.X.toSchPseudofunctor.obj V),
      ∃ p, fib[groupSchemeActionProjectionPseudofunctor T F,V].map
        (cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ H).hom V x) = eqToHom p := by
    intro a b H V x
    subst H
    refine ⟨rfl, ?_⟩
    rw [eqToIso_refl, eqToHom_refl]
    exact (fib[groupSchemeActionProjectionPseudofunctor T F,V]).map_id _
  exact ⟨@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
    (bigJFixed_family_point σ w z sQ sF hQ hQ' hF hF'), aux _⟩

end HodgeAtoms.Stack
