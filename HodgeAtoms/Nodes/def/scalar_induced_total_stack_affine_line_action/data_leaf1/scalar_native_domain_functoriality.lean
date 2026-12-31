module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_domain_arrow

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "B" T => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp
  (scalarProdPseudofunctor ((forget X).op ⋙ R) P))

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_native_domain_functoriality"]
theorem scalarActionDomainMap_laws :
    (∀ (T : C) (a : (D).obj ⟨op T⟩),
      scalarActionDomainMap T (𝟙 a) = 𝟙 (scalarActionDomainObj T a)) ∧
    (∀ (T : C) {a b c : (D).obj ⟨op T⟩} (k : a ⟶ b) (l : b ⟶ c),
      scalarActionDomainMap T (k ≫ l) = scalarActionDomainMap T k ≫ scalarActionDomainMap T l) := by
  have hId :
      ∀ (T : C) (a : (D).obj ⟨op T⟩),
        scalarActionDomainMap T (𝟙 a) = 𝟙 (scalarActionDomainObj T a) := by
    intro T a
    ext
    · rfl
    · apply CategoryTheory.Prod.hom_ext
      · apply Subsingleton.elim
      · change Pseudofunctor.CoGrothendieck.Hom.fiber (CategoryStruct.id a.snd) = _
        rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
        rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
        simp [-CategoryTheory.Functor.toPseudofunctor_mapComp,
          scalarActionDomainMap, scalarActionDomainObj,
          scalarProdPseudofunctor, LocallyDiscrete.mkPseudofunctor,
          CategoryTheory.pseudofunctorOfIsLocallyDiscrete,
          CategoryTheory.Functor.prod, Cat.Hom.toFunctor]
        repeat rw [CategoryTheory.prod_comp_snd]
        rw [CategoryTheory.PrelaxFunctor.map₂_eqToHom]
        rw [Cat.eqToHom_app]
        rw [CategoryTheory.eqToHom_snd]
        rw [CategoryTheory.NatTrans.prod_app_snd]
  have hComp :
      ∀ (T : C) {a b c : (D).obj ⟨op T⟩} (k : a ⟶ b) (l : b ⟶ c),
        scalarActionDomainMap T (k ≫ l) = scalarActionDomainMap T k ≫ scalarActionDomainMap T l := by
    intro T a b c k l
    let Q := (ι X T).op.toPseudofunctor
    have hCell {x y z : LocallyDiscrete (↑(X.obj ⟨op T⟩))ᵒᵖ}
        (f : x ⟶ y) (g : y ⟶ z) :
        (P.map₂ (Q.mapComp f g).inv).toNatTrans = eqToHom (by
          cases f with
          | mk f =>
            cases g with
            | mk g =>
              have hfg : Q.map (⟨f⟩) ≫ Q.map (⟨g⟩) =
                  Q.map (⟨f⟩ ≫ ⟨g⟩) := by
                change ((ι X T).op.map f).toLoc ≫ ((ι X T).op.map g).toLoc =
                  ((ι X T).op.map (f ≫ g)).toLoc
                rw [← Quiver.Hom.comp_toLoc]
                exact congrArg (fun h => h.toLoc)
                  (((ι X T).op).map_comp f g).symm
              exact congrArg (fun h => (P.map h).toFunctor) hfg) := by
      cases f with
      | mk f =>
        cases g with
        | mk g =>
          have hfg : Q.map (⟨f⟩) ≫ Q.map (⟨g⟩) =
              Q.map (⟨f⟩ ≫ ⟨g⟩) := by
            change ((ι X T).op.map f).toLoc ≫ ((ι X T).op.map g).toLoc =
              ((ι X T).op.map (f ≫ g)).toLoc
            rw [← Quiver.Hom.comp_toLoc]
            exact congrArg (fun h => h.toLoc)
              (((ι X T).op).map_comp f g).symm
          change (P.map₂ (eqToHom hfg)).toNatTrans =
            eqToHom (congrArg (fun h => (P.map h).toFunctor) hfg)
          rw [CategoryTheory.PrelaxFunctor.map₂_eqToHom]
          apply NatTrans.ext
          funext u
          simp [Cat.eqToHom_app]
    ext
    · rfl
    · apply CategoryTheory.Prod.hom_ext
      · apply Subsingleton.elim
      · change Pseudofunctor.CoGrothendieck.Hom.fiber
          (CategoryStruct.comp k.snd l.snd) = _
        rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
        rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
        simp [scalarActionDomainMap, scalarActionDomainObj,
          scalarProdPseudofunctor, LocallyDiscrete.mkPseudofunctor]
        have hCell' := hCell (l.snd.base.op.toLoc) (k.snd.base.op.toLoc)
        simp only [Q, CategoryTheory.Functor.toPseudofunctor,
          CategoryTheory.pseudofunctorOfIsLocallyDiscrete] at hCell'
        have hCellApp := congrArg (fun η => η.app c.snd.fiber) hCell'
        erw [hCellApp]
        simp [CategoryTheory.Functor.prod, CategoryTheory.NatTrans.prod,
          CategoryTheory.Functor.toPseudofunctor_mapComp,
          CategoryTheory.pseudofunctorOfIsLocallyDiscrete,
          CategoryTheory.PrelaxFunctor.comp,
          CategoryTheory.PrelaxFunctorStruct.comp,
          Prefunctor.comp,
          eqToIso.inv,
          CategoryTheory.PrelaxFunctor.map₂_eqToHom,
          CategoryTheory.eqToHom_snd, CategoryTheory.NatIso.prod_inv,
          CategoryTheory.NatTrans.prod_app_snd,
          CategoryTheory.Pseudofunctor.comp]
        rfl
  exact ⟨hId, hComp⟩

end HodgeAtoms.Stack
