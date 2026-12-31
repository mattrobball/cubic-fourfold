module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

universe u

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

/-- The 2-cell of the 2-fibre product of two charts of a map to a stack, built by pasting the
identifications of the two charts with the target and their structure maps. -/
def compositeCell
    {S : StackInGroupoids.{0}} {W P Va Vb Qa Qb : Scheme.{0}}
    (p : SS P ⟶ S.toSchPseudofunctor)
    (va : SS Va ⟶ S.toSchPseudofunctor) (vb : SS Vb ⟶ S.toSchPseudofunctor)
    (ra : Qa ⟶ P) (sa : Qa ⟶ Va)
    (comma : (show SS Qa ⟶ SS P from schemeStackMap ra) ≫ p ≅
      (show SS Qa ⟶ SS Va from schemeStackMap sa) ≫ va)
    (rb : Qb ⟶ P) (sb : Qb ⟶ Vb)
    (commb : (show SS Qb ⟶ SS P from schemeStackMap rb) ≫ p ≅
      (show SS Qb ⟶ SS Vb from schemeStackMap sb) ≫ vb)
    (pr1 : W ⟶ Qa) (pr2 : W ⟶ Qb) (hpr : pr1 ≫ ra = pr2 ≫ rb) :
    (show SS W ⟶ SS Va from schemeStackMap (pr1 ≫ sa)) ≫ va ≅
      (show SS W ⟶ SS Vb from schemeStackMap (pr2 ≫ sb)) ≫ vb :=
  let α : (show SS W ⟶ SS Qa from schemeStackMap pr1) ≫
        (show SS Qa ⟶ SS P from schemeStackMap ra) ≅
      (show SS W ⟶ SS Qb from schemeStackMap pr2) ≫
        (show SS Qb ⟶ SS P from schemeStackMap rb) :=
    eqToIso ((schemeStackMap_comp_eq pr1 ra).symm.trans
      ((congrArg schemeStackMap hpr).trans (schemeStackMap_comp_eq pr2 rb)))
  Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (C := SS W ⟶ SS Va) (schemeStackMap_comp_eq pr1 sa)) va ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) (schemeStackMap pr1)
      (schemeStackMap sa) va ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap pr1) comma.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) (schemeStackMap pr1)
      (schemeStackMap ra) p).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) (schemeStackMap pr2)
      (schemeStackMap rb) p ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap pr2) commb ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) (schemeStackMap pr2)
      (schemeStackMap sb) vb).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (C := SS W ⟶ SS Vb) (schemeStackMap_comp_eq pr2 sb)).symm vb

set_option backward.isDefEq.respectTransparency false in
/-- The value of `compositeCell` at an object `F : b ⟶ W`: the two cells `comma` and `commb`
determine `compositeCell` at `F` up to the canonical identifications of the objects. -/
theorem compositeCell_value
    {S : StackInGroupoids.{0}} {W P Va Vb Qa Qb : Scheme.{0}}
    (p : SS P ⟶ S.toSchPseudofunctor)
    (va : SS Va ⟶ S.toSchPseudofunctor) (vb : SS Vb ⟶ S.toSchPseudofunctor)
    (ra : Qa ⟶ P) (sa : Qa ⟶ Va)
    (comma : (show SS Qa ⟶ SS P from schemeStackMap ra) ≫ p ≅
      (show SS Qa ⟶ SS Va from schemeStackMap sa) ≫ va)
    (rb : Qb ⟶ P) (sb : Qb ⟶ Vb)
    (commb : (show SS Qb ⟶ SS P from schemeStackMap rb) ≫ p ≅
      (show SS Qb ⟶ SS Vb from schemeStackMap sb) ≫ vb)
    (pr1 : W ⟶ Qa) (pr2 : W ⟶ Qb) (hpr : pr1 ≫ ra = pr2 ≫ rb)
    (b : Scheme.{0}) (F : b ⟶ W) :
    ∃ (e₁ : (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap ra).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (F ≫ pr1)))) =
        (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap rb).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (F ≫ pr2)))))
      (e₂ : (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sa).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (F ≫ pr1)))) =
        (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap (pr1 ≫ sa)).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk F))))
      (e₃ : (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap (pr2 ≫ sb)).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk F))) =
        (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sb).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (F ≫ pr2))))),
      eqToHom e₁ ≫
          (commb.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (F ≫ pr2))) =
        (comma.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (F ≫ pr1))) ≫
          eqToHom e₂ ≫
          ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app ⟨op b⟩).toNatTrans.app
            (ULift.up (Discrete.mk F)) ≫
          eqToHom e₃ := by
  have hssm : ∀ {S S' : Scheme.{0}} (φ : S ⟶ S') {b : Scheme.{0}ᵒᵖ} (ψ : b.unop ⟶ S),
      ((schemeStackMap φ).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ψ)) =
        ULift.up (Discrete.mk (ψ ≫ φ)) := by
    intro S S' φ b ψ
    have h := schemeStackMap_app_obj_point (φ := φ) (b := b) (ψ := ψ)
    dsimp only [Pseudofunctor.ofPresheaf.objEquiv] at h
    exact h
  have e₁ : (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap ra).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (F ≫ pr1)))) =
        (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap rb).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (F ≫ pr2)))) := by
    rw [hssm ra (b := op b) (ψ := F ≫ pr1), hssm rb (b := op b) (ψ := F ≫ pr2)]
    have hm : (F ≫ pr1) ≫ ra = (F ≫ pr2) ≫ rb := by
      calc (F ≫ pr1) ≫ ra = F ≫ (pr1 ≫ ra) := Category.assoc _ _ _
        _ = F ≫ (pr2 ≫ rb) := by rw [hpr]
        _ = (F ≫ pr2) ≫ rb := (Category.assoc _ _ _).symm
    exact congrArg (fun m => (p.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk m))) hm
  have e₂ : (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sa).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (F ≫ pr1)))) =
        (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap (pr1 ≫ sa)).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk F))) := by
    rw [hssm sa (b := op b) (ψ := F ≫ pr1), hssm (pr1 ≫ sa) (b := op b) (ψ := F)]
    have hm : (F ≫ pr1) ≫ sa = F ≫ (pr1 ≫ sa) := Category.assoc _ _ _
    exact congrArg (fun m => (va.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk m))) hm
  have e₃ : (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap (pr2 ≫ sb)).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk F))) =
        (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sb).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (F ≫ pr2)))) := by
    rw [hssm (pr2 ≫ sb) (b := op b) (ψ := F), hssm sb (b := op b) (ψ := F ≫ pr2)]
    have hm : F ≫ (pr2 ≫ sb) = (F ≫ pr2) ≫ sb := (Category.assoc _ _ _).symm
    exact congrArg (fun m => (vb.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk m))) hm
  have comp_eqToHom_self : ∀ {A B : (S.toSchPseudofunctor).obj ⟨op b⟩}
      (f : A ⟶ B) (h : B = B), f ≫ eqToHom h = f := by
    intro A B f h
    rw [CategoryTheory.eqToHom_refl, Category.comp_id]
  have eqToHom_self_comp : ∀ {A B : (S.toSchPseudofunctor).obj ⟨op b⟩}
      (h : A = A) (f : A ⟶ B), eqToHom h ≫ f = f := by
    intro A B h f
    rw [CategoryTheory.eqToHom_refl, Category.id_comp]
  have hcancel : ∀ (X : (SS Qa).obj ⟨op b⟩),
      (comma.hom.as.app ⟨op b⟩).toNatTrans.app X ≫
        (comma.inv.as.app ⟨op b⟩).toNatTrans.app X = 𝟙 _ := by
    intro X
    have h := congrArg (fun Γ => (Γ.as.app ⟨op b⟩).toNatTrans.app X) comma.hom_inv_id
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.homCategory_id_as_app,
      CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at h
    exact h
  refine ⟨e₁, e₂, e₃, ?_⟩
  dsimp only [compositeCell]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Pseudofunctor.StrongTrans.eqToHom_as_app]
  simp only [Cat.Hom.toNatTrans_comp, CategoryTheory.NatTrans.comp_app]
  simp only [Cat.whiskerRight_app, Cat.whiskerLeft_app,
    CategoryTheory.Cat.associator_hom_app, CategoryTheory.Cat.associator_inv_app,
    CategoryTheory.Cat.Hom₂.eqToHom_toNatTrans, CategoryTheory.eqToHom_app,
    CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_trans]
  simp only [eqToHom_self_comp, comp_eqToHom_self]
  have hcomma_cancel :
      (comma.hom.as.app ⟨op b⟩).toNatTrans.app
          (ULift.up (Discrete.mk (F ≫ pr1))) ≫
        (comma.inv.as.app ⟨op b⟩).toNatTrans.app
          (((schemeStackMap pr1).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk F))) = 𝟙 _ :=
    hcancel (ULift.up (Discrete.mk (F ≫ pr1)))
  rw [← Category.assoc]
  rw [hcomma_cancel]
  rw [Category.id_comp]
  rfl

end HodgeAtoms.Stack
