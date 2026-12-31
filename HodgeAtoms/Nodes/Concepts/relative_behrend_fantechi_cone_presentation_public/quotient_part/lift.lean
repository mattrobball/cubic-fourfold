module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_part.total_model
import HodgeAtoms.Nodes.def.stack_layer.total_square_transport
import HodgeAtoms.Nodes.def.stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- A lift of a functor between total categories to a morphism of stacks
into the ambient of a total model, with its triangle and commutation
identifications and their coherence law. -/
structure TotalModelLift {X : StackInGroupoids.{0}}
    {Q₀ : Pseudofunctor (LocallyDiscrete (X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ)
      Cat.{1, 1}} (T : TotalModel X Q₀) (V : StackInGroupoids.{0})
    (pV : StackInGroupoids.Hom V X)
    (G : V.toSchPseudofunctor.CoGrothendieck ⥤ Q₀.CoGrothendieck)
    (hG : G ⋙ Pseudofunctor.CoGrothendieck.forget Q₀ =
      Pseudofunctor.CoGrothendieck.map pV) : Type 2 where
  map : StackInGroupoids.Hom V T.ambient
  triangle : ((map ≫ T.proj) : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ pV
  comm : Pseudofunctor.CoGrothendieck.map map ⋙ T.equiv.functor ≅ G
  law : ∀ y, (Pseudofunctor.CoGrothendieck.forget Q₀).map (comm.hom.app y) ≫
      eqToHom (Functor.congr_obj hG y) =
    (eqToIso T.over).hom.app ((Pseudofunctor.CoGrothendieck.map map).obj y) ≫
      (totalModificationComponent triangle y).hom

/-- Every functor between total categories over `X` lifts to a morphism of
stacks into the ambient of a total model. -/
theorem lift_nonempty {X : StackInGroupoids.{0}}
    {Q₀ : Pseudofunctor (LocallyDiscrete (X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ)
      Cat.{1, 1}} (T : TotalModel X Q₀) (V : StackInGroupoids.{0})
    [∀ b, LocallySmall.{0} (Q₀.obj b)] [∀ b, IsGroupoid (Q₀.obj b)]
    (pV : StackInGroupoids.Hom V X)
    (G : V.toSchPseudofunctor.CoGrothendieck ⥤ Q₀.CoGrothendieck)
    (hG : G ⋙ Pseudofunctor.CoGrothendieck.forget Q₀ =
      Pseudofunctor.CoGrothendieck.map pV) :
    Nonempty (TotalModelLift T V pV G hG) := by
  classical
  have hc : T.equiv.functor ⋙ (Pseudofunctor.CoGrothendieck.forget Q₀ ⋙
        Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) =
      Pseudofunctor.CoGrothendieck.forget T.ambient.toSchPseudofunctor := by
    rw [← Functor.assoc, T.over]
    exact Pseudofunctor.CoGrothendieck.map_comp_forget T.proj
  have hg : G ⋙ (Pseudofunctor.CoGrothendieck.forget Q₀ ⋙
        Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) =
      Pseudofunctor.CoGrothendieck.forget V.toSchPseudofunctor := by
    rw [← Functor.assoc, hG]
    exact Pseudofunctor.CoGrothendieck.map_comp_forget pV
  obtain ⟨α, e, he⟩ := exists_strongTrans_of_model (fun U => T.ambient.isGroupoid U.unop)
    (Pseudofunctor.CoGrothendieck.forget Q₀ ⋙
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    T.equiv.functor hc G hg
  let η : Pseudofunctor.CoGrothendieck.map (α ≫ T.proj) ≅
      Pseudofunctor.CoGrothendieck.map pV :=
    Pseudofunctor.CoGrothendieck.mapCompIso α T.proj ≪≫
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map α) (eqToIso T.over).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e (Pseudofunctor.CoGrothendieck.forget Q₀) ≪≫
      eqToIso hG
  have hηexpand : ∀ y, η.hom.app y =
      (Pseudofunctor.CoGrothendieck.mapCompIso α T.proj).hom.app y ≫
        (eqToIso T.over).inv.app ((Pseudofunctor.CoGrothendieck.map α).obj y) ≫
        (Pseudofunctor.CoGrothendieck.forget Q₀).map (e.hom.app y) ≫
        eqToHom (Functor.congr_obj hG y) := by
    intro y
    have hwl : (Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map α)
          (eqToIso T.over).symm).hom.app y =
        (eqToIso T.over).inv.app ((Pseudofunctor.CoGrothendieck.map α).obj y) := rfl
    have hwr : (Functor.isoWhiskerRight e (Pseudofunctor.CoGrothendieck.forget
          Q₀)).hom.app y =
        (Pseudofunctor.CoGrothendieck.forget Q₀).map (e.hom.app y) := rfl
    have h5 : (eqToIso hG).hom.app y = eqToHom (Functor.congr_obj hG y) :=
      eqToHom_app hG y
    show (Pseudofunctor.CoGrothendieck.mapCompIso α T.proj ≪≫
        Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map α)
          (eqToIso T.over).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e (Pseudofunctor.CoGrothendieck.forget Q₀) ≪≫
        eqToIso hG).hom.app y = _
    simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
      Functor.associator_inv_app, Category.id_comp, hwl, hwr, h5]
  have hηvert : ∀ x, ∃ h : (Pseudofunctor.CoGrothendieck.forget
        X.toSchPseudofunctor).obj
        ((Pseudofunctor.CoGrothendieck.map (α ≫ T.proj)).obj x) =
      (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj
        ((Pseudofunctor.CoGrothendieck.map pV).obj x),
      (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
        (η.hom.app x) = eqToHom h := by
    intro x
    have hcomp : ∀ {a b c : X.toSchPseudofunctor.CoGrothendieck} {m : a ⟶ b}
        {n : b ⟶ c},
        (∃ h : (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj a =
          (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj b,
          (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map m =
            eqToHom h) →
        (∃ h : (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj b =
          (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj c,
          (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map n =
            eqToHom h) →
        ∃ h : (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj a =
          (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj c,
          (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
            (m ≫ n) = eqToHom h := by
      intro a b c m n hm hn
      obtain ⟨h₁, e₁⟩ := hm
      obtain ⟨h₂, e₂⟩ := hn
      exact ⟨h₁.trans h₂, by
        rw [(Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map_comp,
          e₁, e₂, eqToHom_trans]⟩
    have hid : ∀ a, ∃ h : (Pseudofunctor.CoGrothendieck.forget
          X.toSchPseudofunctor).obj a =
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj a,
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map (𝟙 a) =
          eqToHom h :=
      fun a => ⟨rfl, by rw [CategoryTheory.Functor.map_id, eqToHom_refl]⟩
    have heq : ∀ {a b : X.toSchPseudofunctor.CoGrothendieck} (h : a = b),
        ∃ hh : (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj a =
          (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj b,
          (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
            (eqToHom h) = eqToHom hh :=
      fun h => ⟨congrArg _ h, eqToHom_map _ h⟩
    have hs1 : ∃ h : (Pseudofunctor.CoGrothendieck.forget
          X.toSchPseudofunctor).obj
          ((Pseudofunctor.CoGrothendieck.map (α ≫ T.proj)).obj x) =
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj
          (((Pseudofunctor.CoGrothendieck.map α) ⋙
            (Pseudofunctor.CoGrothendieck.map T.proj)).obj x),
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
          ((Pseudofunctor.CoGrothendieck.mapCompIso α T.proj).hom.app x) =
          eqToHom h := hid _
    have hs2 : ∃ h : (Pseudofunctor.CoGrothendieck.forget
          X.toSchPseudofunctor).obj
          (((Pseudofunctor.CoGrothendieck.map α) ⋙
            (Pseudofunctor.CoGrothendieck.map T.proj)).obj x) =
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj
          (((Pseudofunctor.CoGrothendieck.map α) ⋙ T.equiv.functor ⋙
            Pseudofunctor.CoGrothendieck.forget Q₀).obj x),
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
          ((eqToIso T.over).inv.app ((Pseudofunctor.CoGrothendieck.map α).obj x)) =
          eqToHom h := by
      have hinv : (eqToIso T.over).inv.app
            ((Pseudofunctor.CoGrothendieck.map α).obj x) =
          eqToHom (Functor.congr_obj T.over.symm
            ((Pseudofunctor.CoGrothendieck.map α).obj x)) :=
        eqToHom_app T.over.symm _
      rw [hinv]
      exact heq _
    have hs4 : ∃ h : (Pseudofunctor.CoGrothendieck.forget
          X.toSchPseudofunctor).obj
          (((Pseudofunctor.CoGrothendieck.map α) ⋙ T.equiv.functor ⋙
            Pseudofunctor.CoGrothendieck.forget Q₀).obj x) =
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj
          ((G ⋙ Pseudofunctor.CoGrothendieck.forget Q₀).obj x),
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
          ((Pseudofunctor.CoGrothendieck.forget Q₀).map (e.hom.app x)) =
          eqToHom h := he x
    have hs5 : ∃ h : (Pseudofunctor.CoGrothendieck.forget
          X.toSchPseudofunctor).obj ((G ⋙
            Pseudofunctor.CoGrothendieck.forget Q₀).obj x) =
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj
          ((Pseudofunctor.CoGrothendieck.map pV).obj x),
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
          (eqToHom (Functor.congr_obj hG x)) = eqToHom h := heq _
    rw [hηexpand x]
    exact hcomp hs1 (hcomp hs2 (hcomp hs4 hs5))
  have hηbase : ∀ x, (η.hom.app x).base = 𝟙 x.base := by
    intro x
    obtain ⟨h, hh⟩ := hηvert x
    have hbase : (η.hom.app x).base = eqToHom h := hh
    rw [hbase]
    have hr : h = Eq.refl _ := Subsingleton.elim _ _
    rw [hr]
    exact eqToHom_refl _ _
  obtain ⟨triangle, htriangle⟩ := exists_strongTransIso_of_total (α ≫ T.proj) pV η hηbase
  refine ⟨⟨α, triangle, e, fun y => ?_⟩⟩
  have hy : η.hom.app ⟨y.base, y.fiber⟩ = η.hom.app y := rfl
  rw [totalModificationComponent_hom, htriangle y.base y.fiber, hy, hηexpand y]
  have hs1id : (Pseudofunctor.CoGrothendieck.mapCompIso α T.proj).hom.app y =
      𝟙 _ := rfl
  rw [hs1id]
  simp only [Category.id_comp, Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
