module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBase
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma spaceRep_objOf_pointOf_iso {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) {b : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    Nonempty (R.objOf (R.pointOf c) ≅ c) := by
  have := R.isEquivalence b
  refine ⟨?_⟩
  change (R.equiv b).obj ⟨⟨((R.equiv b).inv.obj c).down.as⟩⟩ ≅ c
  exact (R.equiv b).asEquivalence.counitIso.app c

@[blueprint "postcomp_space_pullback"]
theorem postcomp_pullback_fiber_equiv {F G H : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) (g : G.StrongTrans H) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (S : SpaceRep g (t.vcomp g)) (R : SpaceRep (f.vcomp g) (t.vcomp g))
    (q : R.space ⟶ S.space)
    (hq : ∀ b x,
      q.app b x = S.pointOf ((compFibreToBase f g (t.vcomp g) b).obj (R.objOf x)))
    (b : Scheme.{u}ᵒᵖ) :
    Nonempty (Equiv
      (Function.Pullback (fun x => q.app b x)
        (fun y => S.pointOf
          (⟨(t.app ⟨b⟩).toFunctor.obj ⟨⟨y⟩⟩, ⟨⟨y⟩⟩, Iso.refl _⟩ :
            CategoricalPullback (g.app ⟨b⟩).toFunctor
              ((t.vcomp g).app ⟨b⟩).toFunctor)))
      (CategoryTheory.isomorphismClasses.obj (Cat.of
        (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))) := by
  let sec (y : b.unop ⟶ T) :
      CategoricalPullback (g.app ⟨b⟩).toFunctor ((t.vcomp g).app ⟨b⟩).toFunctor :=
    ⟨(t.app ⟨b⟩).toFunctor.obj ⟨⟨y⟩⟩, ⟨⟨y⟩⟩, Iso.refl _⟩
  let toA (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor ((t.vcomp g).app ⟨b⟩).toFunctor :=
    ⟨c.fst, c.snd, (g.app ⟨b⟩).toFunctor.mapIso c.iso⟩
  let secIso (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      (compFibreToBase f g (t.vcomp g) b).obj (toA c) ≅ sec (pt (yoneda.obj T) (T := b.unop) c.snd) :=
    CategoricalPullback.mkIso c.iso (Iso.refl _) (by
      erw [((t.vcomp g).app ⟨b⟩).toFunctor.map_id c.snd]
      exact (Category.comp_id _).trans (Category.comp_id _).symm)
  let invFun :
      CategoryTheory.isomorphismClasses.obj (Cat.of
        (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) →
      Function.Pullback (fun x => q.app b x) (fun y => S.pointOf (sec y)) :=
    Quotient.lift
      (fun c =>
        ⟨⟨R.pointOf (toA c), pt (yoneda.obj T) (T := b.unop) c.snd⟩,
          (hq b (R.pointOf (toA c))).trans (by
            obtain ⟨eR⟩ := spaceRep_objOf_pointOf_iso R (toA c)
            exact S.pointOf_eq_iff.2
              ⟨((compFibreToBase f g (t.vcomp g) b).mapIso eR) ≪≫ secIso c⟩)⟩)
      (fun c₁ c₂ ⟨e⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · refine R.pointOf_eq_iff.2 ⟨CategoricalPullback.mkIso
            { hom := e.hom.fst, inv := e.inv.fst
              hom_inv_id := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
              inv_hom_id := congrArg CategoricalPullback.Hom.fst e.inv_hom_id }
            { hom := e.hom.snd, inv := e.inv.snd
              hom_inv_id := congrArg CategoricalPullback.Hom.snd e.hom_inv_id
              inv_hom_id := congrArg CategoricalPullback.Hom.snd e.inv_hom_id } ?_⟩
          change (g.app ⟨b⟩).toFunctor.map ((f.app ⟨b⟩).toFunctor.map e.hom.fst) ≫
              (g.app ⟨b⟩).toFunctor.map c₂.iso.hom =
            (g.app ⟨b⟩).toFunctor.map c₁.iso.hom ≫
              (g.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map e.hom.snd)
          rw [← Functor.map_comp, ← Functor.map_comp, e.hom.w]
        · exact hom_eq (yoneda.obj T) (T := b.unop) e.hom.snd)
  let pickIso (p : Function.Pullback (fun x => q.app b x) (fun y => S.pointOf (sec y))) :
      (compFibreToBase f g (t.vcomp g) b).obj (R.objOf p.1.1) ≅ sec p.1.2 :=
    Classical.choice (S.pointOf_eq_iff.1 ((hq b p.1.1).symm.trans p.2))
  let toFun :
      Function.Pullback (fun x => q.app b x) (fun y => S.pointOf (sec y)) →
      CategoryTheory.isomorphismClasses.obj (Cat.of
        (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) := fun p =>
    let e := pickIso p
    let eFst : (f.app ⟨b⟩).toFunctor.obj (R.objOf p.1.1).fst ≅
        (t.app ⟨b⟩).toFunctor.obj ⟨⟨p.1.2⟩⟩ :=
      { hom := e.hom.fst
        inv := e.inv.fst
        hom_inv_id := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
        inv_hom_id := congrArg CategoricalPullback.Hom.fst e.inv_hom_id }
    Quotient.mk _ ⟨(R.objOf p.1.1).fst, ⟨⟨p.1.2⟩⟩, eFst⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · intro p
    rcases p with ⟨⟨x, y⟩, hxy⟩
    apply Subtype.ext
    apply Prod.ext
    · let e := pickIso ⟨⟨x, y⟩, hxy⟩
      let cA' : CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor
          ((t.vcomp g).app ⟨b⟩).toFunctor :=
        toA ⟨(R.objOf x).fst, ⟨⟨y⟩⟩,
          { hom := e.hom.fst, inv := e.inv.fst
            hom_inv_id := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.fst e.inv_hom_id }⟩
      have heq : R.pointOf cA' = R.pointOf (R.objOf x) := by
        refine R.pointOf_eq_iff.2 ⟨(CategoricalPullback.mkIso
          (x := R.objOf x) (y := cA') (Iso.refl _)
          { hom := e.hom.snd, inv := e.inv.snd
            hom_inv_id := congrArg CategoricalPullback.Hom.snd e.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.snd e.inv_hom_id } ?_).symm⟩
        erw [((f.vcomp g).app ⟨b⟩).toFunctor.map_id (R.objOf x).fst, Category.id_comp]
        exact (Category.comp_id ((g.app ⟨b⟩).toFunctor.map e.hom.fst)).symm.trans e.hom.w
      exact heq.trans (R.pointOf_objOf x)
    · rfl
  · intro z
    induction z using Quotient.inductionOn with
    | _ c =>
      apply Quotient.sound
      let p := invFun (Quotient.mk _ c)
      let e := pickIso p
      obtain ⟨eR⟩ := spaceRep_objOf_pointOf_iso R (toA c)
      let eAlt : (compFibreToBase f g (t.vcomp g) b).obj (R.objOf p.1.1) ≅ sec p.1.2 :=
        (compFibreToBase f g (t.vcomp g) b).mapIso eR ≪≫ secIso c
      have hhom : e.hom = eAlt.hom := (S.subsingleton_hom b _ _).elim _ _
      have hfst : e.hom.fst = (f.app ⟨b⟩).toFunctor.map eR.hom.fst ≫ c.iso.hom :=
        congrArg CategoricalPullback.Hom.fst hhom
      refine ⟨CategoricalPullback.mkIso
        { hom := eR.hom.fst, inv := eR.inv.fst
          hom_inv_id := congrArg CategoricalPullback.Hom.fst eR.hom_inv_id
          inv_hom_id := congrArg CategoricalPullback.Hom.fst eR.inv_hom_id }
        (Iso.refl _) ?_⟩
      change (f.app ⟨b⟩).toFunctor.map eR.hom.fst ≫ c.iso.hom =
        e.hom.fst ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
      erw [(t.app ⟨b⟩).toFunctor.map_id _, Category.comp_id]
      exact hfst.symm

end HodgeAtoms.Stack
