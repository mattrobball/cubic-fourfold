module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivial_torsor_chart_data
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_examples_public.trivialQuotientObject_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

@[expose] public section

universe w v u

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The chart into `[B/A]` associates to a section of `B` the trivial `A`-torsor
with the equivariant map obtained by translation by that section. The translations
and the standard trivializations are compatible with restriction. -/
@[blueprint "abelian_quotient_trivial_torsor_chart"]
theorem abelianQuotient_trivialTorsorChart
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) :
    let F := B.obj ⋙ forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).comp (catObjectULift.{max u v})).comp
      (catULift.{max u v})
    ∃ a : sections ⟶ abelianQuotientStack J A B d,
      Nonempty (TrivialTorsorChartData J A B d a) := by
  classical
  intro F sections
  let point (U : Cᵒᵖ) (b : sections.obj ⟨U⟩) :
      (B.over U.unop).obj.obj (op (Over.mk (𝟙 U.unop))) :=
    pt F (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj ⟨U⟩) from b).down
  have hex (U : Cᵒᵖ) (b : sections.obj ⟨U⟩) :
      ∃ x : sliceQuotientObjects J A B d U.unop,
        Nonempty (QuotientObject.Trivialization J A B d U.unop x (point U b)) := by
    obtain ⟨x, e, he⟩ := trivialQuotientObject_exists J A B d U.unop (point U b)
    exact ⟨x, ⟨⟨e, he⟩⟩⟩
  let x (U : Cᵒᵖ) (b : sections.obj ⟨U⟩) := (hex U b).choose
  let e (U : Cᵒᵖ) (b : sections.obj ⟨U⟩) := (hex U b).choose_spec.some
  have obj_eq (U : Cᵒᵖ) {b c : sections.obj ⟨U⟩} (f : b ⟶ c) : b = c := by
    let b' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj ⟨U⟩) from b).down
    let c' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj ⟨U⟩) from c).down
    have f' := (show ULift.{max u v} (b' ⟶ c') from f).down
    exact ULift.ext (ULift.ext (Discrete.ext (hom_eq F f')))
  have hom_sub (U : Cᵒᵖ) (b c : sections.obj ⟨U⟩) : Subsingleton (b ⟶ c) := by
    let b' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj ⟨U⟩) from b).down
    let c' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj ⟨U⟩) from c).down
    change Subsingleton (ULift.{max u v}
      ((show ULift.{w + 1} (Discrete (F.obj U)) from b').down ⟶
        (show ULift.{w + 1} (Discrete (F.obj U)) from c').down))
    infer_instance
  let app (U : LocallyDiscrete Cᵒᵖ) :
      sections.obj U ⥤ (abelianQuotientStack J A B d).obj U :=
    { obj := x U.as
      map := fun f => eqToHom (congrArg (x U.as) (obj_eq U.as f))
      map_id := by intro b; rfl
      map_comp := by
        intro b c t f g
        exact (eqToHom_trans (congrArg (x U.as) (obj_eq U.as f))
          (congrArg (x U.as) (obj_eq U.as g))).symm }
  let origin (U : Cᵒᵖ) (b : sections.obj ⟨U⟩) :=
    Sheaf.Torsor.trivialHomEquiv (x U b).torsor (e U b).iso.hom
  have origin_apply (U : Cᵒᵖ) (b : sections.obj ⟨U⟩) (W : (Over U.unop)ᵒᵖ) :
      (origin U b).val W = (e U b).iso.hom.hom.hom.app W
        (1 : ((abelianSheafToGrpSheaf (J.over U.unop)).obj (A.over U.unop)).obj.obj W) :=
    Sheaf.Torsor.trivialHomEquiv_apply_coe _ _ _
  have origin_toB (U : Cᵒᵖ) (b : sections.obj ⟨U⟩) (W : Over U.unop) :
      (x U b).toB W ((origin U b).val (op W)) =
        (B.over U.unop).obj.map (Over.homMk W.hom (by simp)).op (point U b) := by
    rw [origin_apply]
    simpa only [ofAdd_zero, map_one, map_zero, zero_add] using (e U b).toB_eq W 0
  have compared {U V : Cᵒᵖ} (g : U ⟶ V) (b : sections.obj ⟨U⟩) :
      ∃ q : x V ((sections.map g.toLoc).toFunctor.obj b) ⟶
          QuotientObject.pullback J A B d g.unop (x U b),
        ∀ W : (Over V.unop)ᵒᵖ,
          q.toIso.hom.hom.hom.app W
            ((origin V ((sections.map g.toLoc).toFunctor.obj b)).val W) =
            (origin U b).val (op ((Over.map g.unop).obj W.unop)) := by
    let c := (sections.map g.toLoc).toFunctor.obj b
    let y := QuotientObject.pullback J A B d g.unop (x U b)
    let G := (abelianSheafToGrpSheaf (J.over V.unop)).obj (A.over V.unop)
    let s : y.torsor.sheaf.obj.sections :=
      ⟨fun W => (origin U b).val (op ((Over.map g.unop).obj W.unop)),
        fun f => (origin U b).property ((Over.map g.unop).map f.unop).op⟩
    let t := (Sheaf.Torsor.trivialHomEquiv y.torsor).symm s
    let i : (x V c).torsor ≅ y.torsor := asIso ((e V c).iso.inv ≫ t)
    have apply_i (W : (Over V.unop)ᵒᵖ) (a : G.obj.obj W) :
        i.hom.hom.hom.app W ((e V c).iso.hom.hom.hom.app W a) = a • s.val W := by
      have hi := congrArg (fun f : Sheaf.Torsor.trivial G ⟶ Sheaf.Torsor.trivial G =>
        f.hom.hom.app W a) (e V c).iso.hom_inv_id
      change (e V c).iso.inv.hom.hom.app W ((e V c).iso.hom.hom.hom.app W a) = a at hi
      change t.hom.hom.app W ((e V c).iso.inv.hom.hom.app W
        ((e V c).iso.hom.hom.hom.app W a)) = _
      rw [hi]
      exact Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app _ _ _ _
    have toB_s (W : Over V.unop) :
        y.toB W (s.val (op W)) =
          (B.over V.unop).obj.map (Over.homMk W.hom (by simp)).op (point V c) := by
      change (x U b).toB ((Over.map g.unop).obj W)
        ((origin U b).val (op ((Over.map g.unop).obj W))) = _
      rw [origin_toB]
      change B.obj.map (W.hom ≫ g.unop).op (point U b) =
        B.obj.map W.hom.op (B.obj.map g (point U b))
      rw [op_comp, Functor.map_comp]
      rfl
    refine ⟨⟨i, ?_⟩, ?_⟩
    · intro W p
      let E := abelianSheafToGrpSheafObjEquiv (A.over V.unop) (op W)
      obtain ⟨a, ha⟩ := E.surjective ((e V c).iso.inv.hom.hom.app (op W) p)
      have hp : (e V c).iso.hom.hom.hom.app (op W) (E (Multiplicative.ofAdd a.toAdd)) = p := by
        change (e V c).iso.hom.hom.hom.app (op W) (E a) = p
        rw [ha]
        exact congrArg (fun f : (x V c).torsor ⟶ (x V c).torsor => f.hom.hom.app (op W) p)
          (e V c).iso.inv_hom_id
      change y.toB W (i.hom.hom.hom.app (op W) p) = (x V c).toB W p
      rw [← hp, apply_i (op W) (E (Multiplicative.ofAdd a.toAdd)),
        y.equivariant, (e V c).toB_eq, toB_s]
    · intro W
      rw [origin_apply V]
      change i.hom.hom.hom.app W ((e V c).iso.hom.hom.hom.app W (1 : G.obj.obj W)) = s.val W
      exact (apply_i W 1).trans (one_smul _ _)
  let naturality {U V : LocallyDiscrete Cᵒᵖ} (g : U ⟶ V) :
      sections.map g ≫ (app V).toCatHom ≅
        (app U).toCatHom ≫ (abelianQuotientStack J A B d).map g :=
    Cat.Hom.isoMk (NatIso.ofComponents (fun b =>
      (Groupoid.isoEquivHom (C := sliceQuotientObjects J A B d V.as.unop)
        (x V.as ((sections.map g).toFunctor.obj b))
        (QuotientObject.pullback J A B d g.as.unop (x U.as b))).symm
          (compared g.as b).choose) (by
      intro b c f
      obtain rfl := obj_eq U.as f
      obtain rfl : f = 𝟙 b := (hom_sub U.as b b).elim _ _
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]))
  have naturality_app {U V : LocallyDiscrete Cᵒᵖ} (g : U ⟶ V) (b : sections.obj U) :
      (naturality g).hom.toNatTrans.app b = (compared g.as b).choose := rfl
  have map_origin (U : LocallyDiscrete Cᵒᵖ) {b c : sections.obj U} (h : b ⟶ c)
      (W : (Over U.as.unop)ᵒᵖ) :
      ((app U).map h).toIso.hom.hom.hom.app W ((origin U.as b).val W) =
        (origin U.as c).val W := by
    obtain rfl := obj_eq U.as h
    obtain rfl : h = 𝟙 b := (hom_sub U.as b b).elim _ _
    rfl
  -- Equivariant maps out of a trivialized torsor are determined by the origin.
  have compare_at_origin (U : Cᵒᵖ) (b : sections.obj ⟨U⟩)
      {y : sliceQuotientObjects J A B d U.unop} {f g : x U b ⟶ y}
      (h : ∀ W : (Over U.unop)ᵒᵖ,
        f.toIso.hom.hom.hom.app W ((origin U b).val W) =
          g.toIso.hom.hom.hom.app W ((origin U b).val W)) : f = g := by
    apply QuotientIso.ext
    apply Iso.ext
    apply (cancel_epi (e U b).iso.hom).1
    apply (Sheaf.Torsor.trivialHomEquiv y.torsor).injective
    refine Subtype.ext (funext fun W => ?_)
    have hW := h W
    rw [origin_apply] at hW
    simp only [Sheaf.Torsor.trivialHomEquiv_apply_coe]
    exact hW
  let evaluate {U : C} {y z : sliceQuotientObjects J A B d U} (f : y ⟶ z)
      (W : (Over U)ᵒᵖ) (p : y.torsor.sheaf.obj.obj W) : z.torsor.sheaf.obj.obj W :=
    f.toIso.hom.hom.hom.app W p
  let a : sections ⟶ abelianQuotientStack J A B d :=
    { app := fun U => (app U).toCatHom
      naturality := naturality
      naturality_naturality := by
        intro U V f g η
        obtain rfl := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
        simp
      naturality_id := by
        intro U
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext b
        let h := (sections.mapId U).hom.toNatTrans.app b
        let c := (sections.map (𝟙 U)).toFunctor.obj b
        let i : U.as ⟶ U.as := 𝟙 U.as
        let q := (compared i b).choose
        let r := (QuotientObject.pullbackIdIso J A B d U.as.unop).hom.app (x U.as b)
        change q ≫ r = (app U).map h ≫ 𝟙 _ ≫ 𝟙 _
        erw [Category.comp_id]
        apply compare_at_origin U.as c
        intro W
        let j := ((Over.mapId U.as.unop).inv.app W.unop).op
        change (x U.as b).torsor.sheaf.obj.map j
            (evaluate q W ((origin U.as c).val W)) =
          evaluate ((app U).map h) W ((origin U.as c).val W)
        have hq : evaluate q W ((origin U.as c).val W) =
            (origin U.as b).val (op ((Over.map i.unop).obj W.unop)) :=
          (compared i b).choose_spec W
        have hh : evaluate ((app U).map h) W ((origin U.as c).val W) =
            (origin U.as b).val W := map_origin U h W
        rw [hq, hh]
        exact (origin U.as b).property j
      naturality_comp := by
        intro U V T f g
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext b
        let c := (sections.map f).toFunctor.obj b
        let z := (sections.map g).toFunctor.obj c
        let z' := (sections.map (f ≫ g)).toFunctor.obj b
        let h := (sections.mapComp f g).hom.toNatTrans.app b
        let q : x T.as z' ⟶
            (QuotientObject.pullbackFunctor J A B d (g.as.unop ≫ f.as.unop)).obj (x U.as b) :=
          (compared (f ≫ g).as b).choose
        let r := (compared g.as c).choose
        let s := (compared f.as b).choose
        let m := (QuotientObject.pullbackFunctor J A B d g.as.unop).map s
        let n := (QuotientObject.pullbackCompIso J A B d g.as.unop f.as.unop).hom.app (x U.as b)
        change q ≫ n = (app T).map h ≫ 𝟙 _ ≫ r ≫ 𝟙 _ ≫ m ≫ 𝟙 _
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        apply compare_at_origin T.as z'
        intro W
        let Wg := op ((Over.map g.as.unop).obj W.unop)
        let j := ((Over.mapComp g.as.unop f.as.unop).inv.app W.unop).op
        change (x U.as b).torsor.sheaf.obj.map j
            (evaluate q W ((origin T.as z').val W)) =
          evaluate s Wg (evaluate r W
            (evaluate ((app T).map h) W ((origin T.as z').val W)))
        have hq : evaluate q W ((origin T.as z').val W) =
            (origin U.as b).val (op ((Over.map (g.as.unop ≫ f.as.unop)).obj W.unop)) :=
          (compared (f ≫ g).as b).choose_spec W
        have hh : evaluate ((app T).map h) W ((origin T.as z').val W) =
            (origin T.as z).val W := map_origin T h W
        have hr : evaluate r W ((origin T.as z).val W) = (origin V.as c).val Wg :=
          (compared g.as c).choose_spec W
        have hs : evaluate s Wg ((origin V.as c).val Wg) =
            (origin U.as b).val (op ((Over.map f.as.unop).obj Wg.unop)) :=
          (compared f.as b).choose_spec Wg
        rw [hq, hh, hr, hs]
        exact (origin U.as b).property j }
  refine ⟨a, ⟨⟨fun U b => e (op U) b, ?_⟩⟩⟩
  intro _ _ U V g b W
  change ((naturality g.op.toLoc).hom.toNatTrans.app b).toIso.hom.hom.hom.app W _ = _
  rw [naturality_app]
  simp only [map_one]
  erw [← origin_apply (op V) ((sections.map g.op.toLoc).toFunctor.obj b) W,
    ← origin_apply (op U) b (op ((Over.map g).obj W.unop))]
  exact (compared (g.op.toLoc).as b).choose_spec W

end HodgeAtoms.Stack
