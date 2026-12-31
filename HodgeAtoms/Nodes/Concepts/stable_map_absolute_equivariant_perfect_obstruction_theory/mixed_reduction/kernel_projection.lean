module

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.category
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.cartesian

public section

open CategoryTheory Limits Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Both kernel pair projections are preserved by a Cartesian square, with
comparison cells whose components are identities. -/
theorem kernelPairProjectionCartesian {V P U Z : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom V U) (q : StackInGroupoids.Hom P Z)
    (π : StackInGroupoids.Hom V P) (ρ : StackInGroupoids.Hom U Z)
    (c : Cell(V, Z; f ≫ ρ, π ≫ q)) (hc : IsTwoCartesianWithCell ρ q f π c) :
    let k : StackInGroupoids.Hom (twoFibreProductStack f f) (twoFibreProductStack q q) := twoFiberProductCubeMap q q f f π π ρ c.symm c.symm
    ∃ (ea : Cell(twoFibreProductStack f f, P; TauCeti.Stack.twoFiberProduct.fst f f ≫ π, k ≫ TauCeti.Stack.twoFiberProduct.fst q q))
      (eb : Cell(twoFibreProductStack f f, P; TauCeti.Stack.twoFiberProduct.snd f f ≫ π, k ≫ TauCeti.Stack.twoFiberProduct.snd q q)),
      IsTwoCartesianWithCell (F' := twoFibreProductStack f f) (X' := twoFibreProductStack q q)
        π (TauCeti.Stack.twoFiberProduct.fst q q) (TauCeti.Stack.twoFiberProduct.fst f f) k ea ∧
      IsTwoCartesianWithCell (F' := twoFibreProductStack f f) (X' := twoFibreProductStack q q)
        π (TauCeti.Stack.twoFiberProduct.snd q q) (TauCeti.Stack.twoFiberProduct.snd f f) k eb ∧
      (∀ T x, ∃ h, cellAt ea.hom T x = eqToHom h) ∧
      (∀ T x, ∃ h, cellAt eb.hom T x = eqToHom h) := by
  obtain ⟨⟨_, _, _, A, g, l, w, hw⟩, hA, hg, hl, hcell⟩ := hc.exists_square
  change A = V.toSchPseudofunctor at hA
  subst A
  change HEq g f at hg
  change HEq l π at hl
  cases eq_of_heq hg
  cases eq_of_heq hl
  change HEq w c at hcell
  cases eq_of_heq hcell
  rw [twoFiberProductCubeMap_def]
  let e := c.symm
  have key_hcell : ∀ (T : Scheme.{0}) (x : (twoFibreProductStack f f).toSchPseudofunctor.obj
        (.mk (op T))),
      ((twoFiberProductCubeCell q q f f π π ρ e e).hom.as.app (.mk (op T))).toNatTrans.app x =
        (((e.hom.as.app (.mk (op T))).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst f f).app (.mk (op T))).toFunctor.obj x) ≫
            (ρ.app (.mk (op T))).toFunctor.map x.iso.hom) ≫
          (e.inv.as.app (.mk (op T))).toNatTrans.app
            (((TauCeti.Stack.twoFiberProduct.snd f f).app (.mk (op T))).toFunctor.obj x)) := by
    intro T x
    rw [twoFiberProductCubeCell_def]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
      Functor.associator_hom_app, Functor.associator_inv_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Category.assoc]
    simp
  let L : StackInGroupoids.Hom (twoFibreProductStack f f) (twoFibreProductStack q q) :=
    TauCeti.Stack.twoFiberProduct.lift q q
      (TauCeti.Stack.twoFiberProduct.fst f f ≫ π)
      (TauCeti.Stack.twoFiberProduct.snd f f ≫ π)
      (twoFiberProductCubeCell q q f f π π ρ e e)
  let eρ := TauCeti.Stack.twoFiberProduct.liftCompSnd q q
    (TauCeti.Stack.twoFiberProduct.fst f f ≫ π) (TauCeti.Stack.twoFiberProduct.snd f f ≫ π)
    (twoFiberProductCubeCell q q f f π π ρ e e)
  let commFst := TauCeti.Stack.twoFiberProduct.liftCompFst q q
    (TauCeti.Stack.twoFiberProduct.fst f f ≫ π) (TauCeti.Stack.twoFiberProduct.snd f f ≫ π)
    (twoFiberProductCubeCell q q f f π π ρ e e)
  have both (T : Scheme.{0}ᵒᵖ) :=
    letI := P.isGroupoid T.unop
    letI := V.isGroupoid T.unop
    letI := U.isGroupoid T.unop
    letI := Z.isGroupoid T.unop
    let h := squareComparison_symm_isEquivalence (f.app ⟨T⟩).toFunctor (π.app ⟨T⟩).toFunctor
      (ρ.app ⟨T⟩).toFunctor (q.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨T⟩)) (hw T)
    categoricalPullback_cube (q.app ⟨T⟩).toFunctor (q.app ⟨T⟩).toFunctor
      (f.app ⟨T⟩).toFunctor (f.app ⟨T⟩).toFunctor
      (π.app ⟨T⟩).toFunctor (π.app ⟨T⟩).toFunctor (ρ.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨T⟩)).symm
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨T⟩)).symm
      (L.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commFst ⟨T⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eρ ⟨T⟩))
      (by
        simp only [Iso.symm_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
          Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
        intro x
        change (q.app ⟨T⟩).toFunctor.map (𝟙 ((π.app ⟨T⟩).toFunctor.obj x.fst)) ≫
          cellAt e.hom ⟨T⟩ x.fst ≫ (ρ.app ⟨T⟩).toFunctor.map x.iso.hom =
          cellAt (twoFiberProductCubeCell q q f f π π ρ e e).hom ⟨T⟩ x ≫
          (q.app ⟨T⟩).toFunctor.map (𝟙 ((π.app ⟨T⟩).toFunctor.obj x.snd)) ≫ cellAt e.hom ⟨T⟩ x.snd
        have hi : cellAt e.inv ⟨T⟩ x.snd ≫ cellAt e.hom ⟨T⟩ x.snd = 𝟙 _ :=
          congrArg (fun mm => (mm.as.app ⟨T⟩).toNatTrans.app x.snd) e.inv_hom_id
        erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
        unfold cellAt at hi ⊢
        erw [key_hcell T.unop x]
        erw [Category.assoc, Category.assoc, hi, Category.comp_id]
        rfl) h h
  have flip {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (v : a ≅ b)
      (T : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      Pseudofunctor.StrongTrans.isoApp v.symm T = (Pseudofunctor.StrongTrans.isoApp v T).symm := by
    apply Iso.ext
    rw [Pseudofunctor.StrongTrans.isoApp_hom, Iso.symm_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.isoApp_inv]
  refine ⟨commFst.symm, eρ.symm, ?_, ?_, fun T x => ⟨rfl, rfl⟩, fun T x => ⟨rfl, rfl⟩⟩
  · refine IsTwoCartesianWithCell.of_square
      ⟨V.isGroupoid, P.isGroupoid, (twoFibreProductStack q q).isGroupoid, _,
       TauCeti.Stack.twoFiberProduct.fst f f, L, commFst.symm, ?_⟩ rfl HEq.rfl HEq.rfl HEq.rfl
    intro T
    rw [flip]
    exact squareComparison_symm_isEquivalence (L.app ⟨T⟩).toFunctor
      ((TauCeti.Stack.twoFiberProduct.fst f f).app ⟨T⟩).toFunctor
      ((TauCeti.Stack.twoFiberProduct.fst q q).app ⟨T⟩).toFunctor (π.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commFst ⟨T⟩)) (both T).1
  · refine IsTwoCartesianWithCell.of_square
      ⟨V.isGroupoid, P.isGroupoid, (twoFibreProductStack q q).isGroupoid, _,
       TauCeti.Stack.twoFiberProduct.snd f f, L, eρ.symm, ?_⟩ rfl HEq.rfl HEq.rfl HEq.rfl
    intro T
    rw [flip]
    exact squareComparison_symm_isEquivalence (L.app ⟨T⟩).toFunctor
      ((TauCeti.Stack.twoFiberProduct.snd f f).app ⟨T⟩).toFunctor
      ((TauCeti.Stack.twoFiberProduct.snd q q).app ⟨T⟩).toFunctor (π.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eρ ⟨T⟩)) (both T).2

end HodgeAtoms.Stack
