module

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_strict
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.pasted_square_at

public section

open CategoryTheory Limits Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The strict projection squares share a pasted outer square. The first
uses the two kernel pair arrows, the second uses identity cells. -/
theorem kernelPairNodalPaste {V P U Z : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom V U) (q : StackInGroupoids.Hom P Z)
    (π : StackInGroupoids.Hom V P) (ρ : StackInGroupoids.Hom U Z)
    (sqY : TwoCartesianSquareAt ρ q f π) :
    let c := cartesianSquareCell sqY
    let k : StackInGroupoids.Hom (twoFibreProductStack f f) (twoFibreProductStack q q) := twoFiberProductCubeMap q q f f π π ρ c.symm c.symm
    ∃ (ha : @Eq ((TauCeti.Stack.twoFiberProduct f f) ⟶ P.toSchPseudofunctor) ((TauCeti.Stack.twoFiberProduct.fst f f).vcomp π)
        (k.vcomp (TauCeti.Stack.twoFiberProduct.fst q q)))
      (hb : @Eq ((TauCeti.Stack.twoFiberProduct f f) ⟶ P.toSchPseudofunctor) ((TauCeti.Stack.twoFiberProduct.snd f f).vcomp π)
        (k.vcomp (TauCeti.Stack.twoFiberProduct.snd q q)))
      (sa : TwoCartesianSquareAt π (TauCeti.Stack.twoFiberProduct.fst q q)
        (TauCeti.Stack.twoFiberProduct.fst f f) k)
      (sb : TwoCartesianSquareAt π (TauCeti.Stack.twoFiberProduct.snd q q)
        (TauCeti.Stack.twoFiberProduct.snd f f) k)
      (outer : TwoCartesianSquareAt ρ ((TauCeti.Stack.twoFiberProduct.snd q q).vcomp q)
        ((TauCeti.Stack.twoFiberProduct.snd f f).vcomp f) k),
      cartesianSquareCell sa = eqToIso ha ∧ cartesianSquareCell sb = eqToIso hb ∧
      IsNodalPasting (Z := twoFibreProductStack f f) (W := twoFibreProductStack q q)
        sqY sa outer (twoFibreProductComm f f) (twoFibreProductComm q q) ∧
      IsNodalPasting (Z := twoFibreProductStack f f) (W := twoFibreProductStack q q)
        sqY sb outer (Iso.refl _) (Iso.refl _) ∧
      ∀ T (x : (TauCeti.Stack.twoFiberProduct f f).obj T),
        (ρ.app T).toFunctor.map x.iso.hom ≫ cellAt c.hom T x.snd =
        cellAt c.hom T x.fst ≫ (q.app T).toFunctor.map (cellAt (eqToIso ha).hom T x) ≫
        ((k.app T).toFunctor.obj x).iso.hom ≫
        (q.app T).toFunctor.map (cellAt (eqToIso hb).inv T x) := by
  intro c k
  have hc : IsTwoCartesianWithCell ρ q f π c := by
    refine IsTwoCartesianWithCell.of_square sqY.square sqY.apex_eq sqY.fst_heq sqY.snd_heq ?_
    unfold c
    rw [cartesianSquareCell_eq_comm]
    exact sqY.comm_heq.symm
  have pack {A B C D : StackInGroupoids.{0}}
      {t : StackInGroupoids.Hom A B} {l : StackInGroupoids.Hom A C}
      {r : StackInGroupoids.Hom B D} {b : StackInGroupoids.Hom C D}
      {e : Cell(A, D; t ≫ r, l ≫ b)} (h : IsTwoCartesianWithCell r b t l e) :
      ∃ s : TwoCartesianSquareAt r b t l, cartesianSquareCell s = e := by
    obtain ⟨⟨ha, hb, hd, P, g, m, w, hw⟩, hp, hg, hm, he⟩ := h.exists_square
    change P = A.toSchPseudofunctor at hp
    subst P
    change HEq g t at hg
    change HEq m l at hm
    cases eq_of_heq hg
    cases eq_of_heq hm
    change HEq w e at he
    cases eq_of_heq he
    let Q : TwoCartesianSquare r b := ⟨ha, hb, hd, _, t, l, e, hw⟩
    refine ⟨TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl, ?_⟩
    rw [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]
  obtain ⟨ha, hb, ca, cb, hp⟩ := kernelPairProjectionPaste f q π ρ c hc
  obtain ⟨sa, ea⟩ := pack ca
  obtain ⟨sb, eb⟩ := pack cb
  obtain ⟨outer, out⟩ := exists_pastedSquareAt
    (A' := twoFibreProductStack f f) (C' := twoFibreProductStack q q) sqY sb
  have ass {A B C D : SchPseudofunctor.{0}} (a : A ⟶ B) (b : B ⟶ C) (d : C ⟶ D) :
      Pseudofunctor.StrongTrans.associator a b d = α_ a b d := rfl
  refine ⟨ha, hb, sa, sb, outer, ea, eb, ?_, ?_, hp⟩
  · unfold IsNodalPasting
    rw [out, ea, eb]
    apply Iso.ext
    ext T x
    simp only [ass, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
      Functor.associator_hom_app, Functor.associator_inv_app,
      twoFibreProductComm, TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Category.assoc]
    have h := hp T x
    unfold cellAt at h
    have hi : cellAt (eqToIso hb).inv T x ≫ cellAt (eqToIso hb).hom T x = 𝟙 _ :=
      congrArg (fun m => (m.as.app T).toNatTrans.app x) (eqToIso hb).inv_hom_id
    unfold cellAt at hi
    repeat first | erw [Category.id_comp] | erw [Category.comp_id]
    erw [← Category.assoc, h, Category.assoc, Category.assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp, hi, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  · unfold IsNodalPasting
    rw [out]
    apply Iso.ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
      Bicategory.id_whiskerRight, Category.id_comp]
    erw [Bicategory.whiskerLeft_id, Category.comp_id]

end HodgeAtoms.Stack
