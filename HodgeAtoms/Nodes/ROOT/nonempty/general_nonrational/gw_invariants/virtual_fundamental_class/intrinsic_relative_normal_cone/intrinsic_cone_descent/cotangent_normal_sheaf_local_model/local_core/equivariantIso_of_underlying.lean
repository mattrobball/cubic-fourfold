module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_restriction_coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal
open HodgeAtoms.Cones

set_option quotPrecheck false in
local notation "atT(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor

theorem actMod_assoc_transport {D H : Type*} [Category D] [Category H]
    (a b c : D ⥤ D) (u v w : H ⥤ H)
    (α : c ⟶ b ⋙ a) (β : w ⟶ v ⋙ u) {F G : D ⥤ H} (e : F ≅ G)
    (fa : a ⋙ F ≅ F ⋙ u) (fb : b ⋙ F ≅ F ⋙ v) (fc : c ⋙ F ≅ F ⋙ w)
    (ga : a ⋙ G ≅ G ⋙ u) (gb : b ⋙ G ≅ G ⋙ v) (gc : c ⋙ G ≅ G ⋙ w)
    (z : D)
    (ha : fa.hom.app (b.obj z) ≫ u.map (e.hom.app (b.obj z)) =
      e.hom.app (a.obj (b.obj z)) ≫ ga.hom.app (b.obj z))
    (hb : fb.hom.app z ≫ v.map (e.hom.app z) = e.hom.app (b.obj z) ≫ gb.hom.app z)
    (hc : fc.hom.app z ≫ w.map (e.hom.app z) = e.hom.app (c.obj z) ≫ gc.hom.app z)
    (h : gc.hom.app z ≫ β.app (G.obj z) =
      G.map (α.app z) ≫ ga.hom.app (b.obj z) ≫ u.map (gb.hom.app z)) :
    fc.hom.app z ≫ β.app (F.obj z) =
      F.map (α.app z) ≫ fa.hom.app (b.obj z) ≫ u.map (fb.hom.app z) := by
  apply (cancel_mono (u.map (v.map (e.hom.app z)))).mp
  have hn : w.map (e.hom.app z) ≫ β.app (G.obj z) =
      β.app (F.obj z) ≫ u.map (v.map (e.hom.app z)) := β.naturality _
  rw [Category.assoc, ← hn, ← Category.assoc, hc, Category.assoc, h,
    ← Category.assoc, ← e.hom.naturality (α.app z)]
  simp only [Category.assoc]
  rw [← u.map_comp, hb, u.map_comp, ← Category.assoc (fa.hom.app _), ha, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem equivariantIso_of_underlying
    {S : Scheme.{0}} {X Z W : StackInGroupoids.{0}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {r : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z q p} {B : PointedContractingA1Action X W r p}
    (M : EquivariantMorphism A B) (f : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (e : f ≅ M.φ) : ∃ L : EquivariantMorphism A B, L.φ = f ∧ Nonempty (EquivariantIso L M) := by
  let E (T : Scheme.{0}) : atT(f, T) ≅ atT(M.φ, T) :=
    Cat.Hom.toNatIso (Iso.mk (e.hom.as.app ⟨op T⟩)
      (e.inv.as.app ⟨op T⟩) (congrArg (fun k => k.as.app ⟨op T⟩) e.hom_inv_id)
      (congrArg (fun k => k.as.app ⟨op T⟩) e.inv_hom_id))
  let C (T : Scheme.{0}) (s : Γ(T, ⊤)) : A.m T s ⋙ atT(f, T) ≅ atT(f, T) ⋙ B.m T s :=
    Functor.isoWhiskerLeft (A.m T s) (E T) ≪≫ M.actMod T s ≪≫
      Functor.isoWhiskerRight (E T).symm (B.m T s)
  have comp (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩) :
      (C T s).hom.app z ≫ (B.m T s).map ((E T).hom.app z) =
        (E T).hom.app ((A.m T s).obj z) ≫ (M.actMod T s).hom.app z := by
    change (_ ≫ _ ≫ (B.m T s).map ((E T).inv.app z)) ≫ _ = _
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  refine ⟨{ φ := f
            overX := whiskerRightIso e r ≪≫ M.overX
            zeroMod := whiskerLeftIso A.zeroSection e ≪≫ M.zeroMod
            actMod := C
            actMod_natural := ?nat
            respectUnit := ?unit
            respectZero := ?zero
            respectAssoc := ?assoc }, rfl, ⟨⟨e, rfl, comp⟩⟩⟩
  case unit =>
    as_aux_lemma =>
      intro T z
      apply (cancel_mono ((B.m T 1).map ((E T).hom.app z))).mp
      have h := (B.unitIso T).hom.naturality ((E T).hom.app z)
      erw [Category.assoc, comp, ← Category.assoc,
        (E T).hom.naturality ((A.unitIso T).hom.app z), Category.assoc,
        M.respectUnit]
      exact h
  case zero =>
    as_aux_lemma =>
      intro T z
      let x := (q.app ⟨op T⟩).toFunctor.obj z
      let t := (M.overX.hom.as.app ⟨op T⟩).toNatTrans.app z
      let g := (E T).hom.app z
      change atT(f, T).map ((A.zeroIso T).hom.app z) ≫
        (E T).hom.app (atT(A.zeroSection, T).obj x) ≫
        (M.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app x =
        (C T 0).hom.app z ≫ (B.zeroIso T).hom.app (atT(f, T).obj z) ≫
          atT(B.zeroSection, T).map (atT(r, T).map g ≫ t)
      have h := (B.zeroIso T).hom.naturality g
      erw [← Category.assoc, (E T).hom.naturality ((A.zeroIso T).hom.app z),
        Category.assoc, M.respectZero, Functor.map_comp, ← Category.assoc
          ((B.zeroIso T).hom.app _), ← h]
      simp only [Category.assoc]
      erw [← Category.assoc ((C T 0).hom.app z), comp, Category.assoc]
      rfl
  case assoc =>
    intro T s t z
    exact actMod_assoc_transport (A.m T s) (A.m T t) (A.m T (s * t))
      (B.m T s) (B.m T t) (B.m T (s * t)) (A.assocIso T s t).hom
      (B.assocIso T s t).hom (E T) (C T s) (C T t) (C T (s * t))
      (M.actMod T s) (M.actMod T t) (M.actMod T (s * t)) z
      (comp T s _) (comp T t _) (comp T (s * t) _) (M.respectAssoc T s t z)
  case nat =>
    as_aux_lemma =>
      intro T T' i s z
      let u := (Z.toSchPseudofunctor.map i.op.toLoc).toFunctor
      let v := (W.toSchPseudofunctor.map i.op.toLoc).toFunctor
      let g := (E T).hom.app z
      dsimp only
      apply (cancel_mono (v.map ((B.m T s).map g))).mp
      have hb := scalarActionPullbackAt_naturality B i s g
      have he := modification_naturality_app e.hom.as i.op.toLoc z
      have he' := modification_naturality_app e.hom.as i.op.toLoc ((A.m T s).obj z)
      have ha := (E T').hom.naturality
        (scalarActionPullbackAt q p A.action i s (A.restrictSection i s) z)
      have hm := M.actMod_natural i s z
      dsimp only at hm
      simp only [Category.assoc]
      erw [hb, ← Category.assoc ((B.m T' _).map _), ← Functor.map_comp, ← he,
        Functor.map_comp]
      simp only [Category.assoc]
      erw [← Category.assoc ((C T' _).hom.app _), comp]
      simp only [Category.assoc]
      erw [hm, ← v.map_comp, comp, v.map_comp, ← Category.assoc
        ((f.naturality i.op.toLoc).hom.toNatTrans.app _), ← he']
      simp only [Category.assoc]
      erw [← Category.assoc ((E T').hom.app _), ← ha, Category.assoc]
      rfl

end HodgeAtoms.Stack.CotangentLocal
