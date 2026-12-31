module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic

public noncomputable section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A natural bilinear pairing determines a unique map to the internal Hom. -/
theorem existsUnique_ihom_of_section_pairing
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (M N P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    (b : ∀ U : C, N.val.obj (op U) → (M.val.obj (op U) ⟶ P.val.obj (op U)))
    (ha : ∀ U s t x, b U (s + t) x = b U s x + b U t x)
    (hs : ∀ U (r : R.obj.obj (op U)) s x, b U (r • s) x = r • b U s x)
    (hn : ∀ {U V : C} (f : V ⟶ U) s x,
      b V (N.val.map f.op s) (M.val.map f.op x) = P.val.map f.op (b U s x)) :
    ∃! e : N ⟶ (ihom M).obj P, ∀ U s (x : M.val.obj (op U)),
      (M.ihomObjEquiv P U (e.val.app (op U) s)).val.app (op (Over.mk (𝟙 U))) x =
        b U s x := by
  let l (U : C) (s : N.val.obj (op U)) : M.over U ⟶ P.over U :=
    ⟨{ app := fun V => b V.unop.left (N.val.map V.unop.hom.op s)
       naturality := by
         intro V W f
         ext x
         have h : N.val.map W.unop.hom.op s =
             N.val.map f.unop.left.op (N.val.map V.unop.hom.op s) := by
           rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w]
         exact (congrArg (fun z => b W.unop.left z (M.val.map f.unop.left.op x)) h).trans
           (hn f.unop.left _ _) }⟩
  let a (U : C) (s : N.val.obj (op U)) := (M.ihomObjEquiv P U).symm (l U s)
  have ev (U : C) (s : N.val.obj (op U)) {V : C} (f : V ⟶ U) (x : M.val.obj (op V)) :
      (M.ihomObjEquiv P U (a U s)).val.app (op (Over.mk f)) x =
        b V (N.val.map f.op s) x := by
    unfold a
    rw [Equiv.apply_symm_apply]
    rfl
  have extH (U : C) (s t : ((ihom M).obj P).val.obj (op U))
      (h : ∀ {V : C} (f : V ⟶ U) (x : M.val.obj (op V)),
        (M.ihomObjEquiv P U s).val.app (op (Over.mk f)) x =
        (M.ihomObjEquiv P U t).val.app (op (Over.mk f)) x) : s = t := by
    apply (M.ihomObjEquiv P U).injective
    ext V x
    exact h V.unop.hom x
  let A (U : C) : N.val.obj (op U) ⟶ ((ihom M).obj P).val.obj (op U) :=
    ModuleCat.ofHom (X := ↥(N.val.obj (op U))) (Y := ↥(((ihom M).obj P).val.obj (op U)))
      { toFun := a U
        map_add' := by
          intro s t
          apply extH
          intro V f x
          rw [ev, SheafOfModules.ihomObjEquiv_add_app, ev, ev, map_add, ha]
        map_smul' := by
          intro r s
          change a U (r • s) = r • a U s
          apply extH
          intro V f x
          exact (ev U _ f x).trans ((congrArg (fun z => b V z x)
            (N.val.map_smul f.op r s)).trans ((hs V _ _ x).trans
              ((congrArg (fun z : P.val.obj (op V) => R.obj.map f.op r • z)
                (ev U s f x).symm).trans (M.ihomObjEquiv_smul_app P U r _ f x).symm))) }
  let e : N ⟶ (ihom M).obj P :=
    ⟨{ app := fun U => A U.unop
       naturality := by
         intro U V g
         ext s
         change a V.unop (N.val.map g s) = ((ihom M).obj P).val.map g (a U.unop s)
         apply extH
         intro W f x
         exact (ev _ _ f x).trans ((congrArg (fun z => b W z x)
           (N.val.map_comp_apply g f.op s).symm).trans
             ((ev _ s (f ≫ g.unop) x).symm.trans
               (M.ihomObjEquiv_map_app P _ g.unop f x).symm)) }⟩
  refine ⟨e, ?_, ?_⟩
  · intro U s x
    refine (ev U s (𝟙 U) x).trans ?_
    rw [op_id, N.val.map_id]
    rfl
  · intro d hd
    ext U s
    apply extH U.unop
    intro V f x
    have h := hd V (N.val.map f.op s) x
    rw [PresheafOfModules.naturality_apply, SheafOfModules.ihomObjEquiv_map_app,
      Category.id_comp] at h
    exact h.trans (ev _ s f x).symm

end HodgeAtoms.Stack
