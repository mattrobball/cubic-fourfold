module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBase
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The map of full iso-comma spaces induced by `g` is the pullback of the section
corresponding to the second object `b` in the base change of `g` by `g b`. -/
@[blueprint "space_rep_postcomp_cartesian"]
theorem spaceRep_postcomp_cartesian {G H : SchPseudofunctor.{u}}
    (g : G.StrongTrans H) {T : Scheme.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R : SpaceRep a b) (R' : SpaceRep (a.vcomp g) (b.vcomp g)) (S : SpaceRep g (b.vcomp g))
    (m : R.space ⟶ R'.space) (q : R'.space ⟶ S.space) (k : yoneda.obj T ⟶ S.space)
    (hm : ∀ (U : Scheme.{u}ᵒᵖ) (x : R.space.obj U),
      m.app U x = R'.pointOf
        ⟨(R.objOf x).fst, (R.objOf x).snd, (g.app ⟨U⟩).toFunctor.mapIso (R.objOf x).iso⟩)
    (hq : ∀ U x,
      q.app U x = S.pointOf ((compFibreToBase a g (b.vcomp g) U).obj (R'.objOf x)))
    (hk : ∀ (U : Scheme.{u}ᵒᵖ) (y : U.unop ⟶ T),
      k.app U y = S.pointOf ⟨(b.app ⟨U⟩).toFunctor.obj ⟨⟨y⟩⟩, ⟨⟨y⟩⟩, Iso.refl _⟩) :
    IsPullback m R.toBase q k := by
  apply IsPullback.iff_app.mpr
  intro U
  let image (c : CategoricalPullback (a.app ⟨U⟩).toFunctor (b.app ⟨U⟩).toFunctor) :
      CategoricalPullback ((a.vcomp g).app ⟨U⟩).toFunctor ((b.vcomp g).app ⟨U⟩).toFunctor :=
    ⟨c.fst, c.snd, (g.app ⟨U⟩).toFunctor.mapIso c.iso⟩
  let sec (y : U.unop ⟶ T) :
      CategoricalPullback (g.app ⟨U⟩).toFunctor ((b.vcomp g).app ⟨U⟩).toFunctor :=
    ⟨(b.app ⟨U⟩).toFunctor.obj ⟨⟨y⟩⟩, ⟨⟨y⟩⟩, Iso.refl _⟩
  let base := Pseudofunctor.ofPresheaf.objEquiv.{u+1} (P := yoneda.obj T) U
  let proj := compFibreToBase a g (b.vcomp g) U
  let liftIso (c : CategoricalPullback (a.app ⟨U⟩).toFunctor (b.app ⟨U⟩).toFunctor) :
      proj.obj (image c) ≅ sec (base c.snd) :=
    CategoricalPullback.mkIso c.iso (Iso.refl _) (by
      erw [((b.vcomp g).app ⟨U⟩).toFunctor.map_id c.snd]
      exact (Category.comp_id _).trans (Category.comp_id _).symm)
  have m_image (c : CategoricalPullback (a.app ⟨U⟩).toFunctor (b.app ⟨U⟩).toFunctor) :
      m.app U (R.pointOf c) = R'.pointOf (image c) := by
    rw [hm]
    obtain ⟨e⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
    refine R'.pointOf_eq_iff.mpr ⟨CategoricalPullback.mkIso
      ((CategoricalPullback.π₁ _ _).mapIso e) ((CategoricalPullback.π₂ _ _).mapIso e) ?_⟩
    change (g.app ⟨U⟩).toFunctor.map ((a.app ⟨U⟩).toFunctor.map e.hom.fst) ≫
        (g.app ⟨U⟩).toFunctor.map c.iso.hom =
      (g.app ⟨U⟩).toFunctor.map (R.objOf (R.pointOf c)).iso.hom ≫
        (g.app ⟨U⟩).toFunctor.map ((b.app ⟨U⟩).toFunctor.map e.hom.snd)
    rw [← Functor.map_comp, ← Functor.map_comp, e.hom.w]
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    change q.app U (m.app U x) = k.app U (R.toBase.app U x)
    rw [hm, hq, hk, R.toBase_app]
    obtain ⟨e⟩ := R'.pointOf_eq_iff.mp (R'.pointOf_objOf (R'.pointOf (image (R.objOf x))))
    exact S.pointOf_eq_iff.mpr ⟨proj.mapIso e ≪≫ liftIso (R.objOf x)⟩
  · rintro x y ⟨h, -⟩
    rw [hm, hm] at h
    obtain ⟨e⟩ : Nonempty (image (R.objOf x) ≅ image (R.objOf y)) := R'.pointOf_eq_iff.mp h
    have hα := (S.subsingleton_hom U (proj.obj (image (R.objOf x)))
        (sec (base (R.objOf y).snd))).elim
      (proj.map e.hom ≫ (liftIso (R.objOf y)).hom)
      ((liftIso (R.objOf x)).hom ≫
        (show sec (base (R.objOf x).snd) ⟶ sec (base (R.objOf y).snd) from
          ⟨(b.app ⟨U⟩).toFunctor.map e.hom.snd, e.hom.snd, by
            exact (Category.comp_id _).trans (Category.id_comp _).symm⟩))
    refine (R.pointOf_objOf x).symm.trans (Eq.trans ?_ (R.pointOf_objOf y))
    let e₁ := (CategoricalPullback.π₁ ((a.vcomp g).app ⟨U⟩).toFunctor
      ((b.vcomp g).app ⟨U⟩).toFunctor).mapIso e
    let e₂ := (CategoricalPullback.π₂ ((a.vcomp g).app ⟨U⟩).toFunctor
      ((b.vcomp g).app ⟨U⟩).toFunctor).mapIso e
    exact R.pointOf_eq_iff.mpr ⟨CategoricalPullback.mkIso e₁ e₂
      (congrArg CategoricalPullback.Hom.fst hα)⟩
  · intro x y h
    rw [hq, hk] at h
    obtain ⟨e⟩ : Nonempty (proj.obj (R'.objOf x) ≅ sec y) := S.pointOf_eq_iff.mp h
    let c : CategoricalPullback (a.app ⟨U⟩).toFunctor (b.app ⟨U⟩).toFunctor :=
      ⟨(R'.objOf x).fst, ⟨⟨y⟩⟩, (CategoricalPullback.π₁ _ _).mapIso e⟩
    refine ⟨R.pointOf c, ?_, ?_⟩
    · rw [m_image]
      refine Eq.trans ?_ (R'.pointOf_objOf x)
      refine R'.pointOf_eq_iff.mpr ⟨(CategoricalPullback.mkIso
        (x := R'.objOf x) (y := image c) (Iso.refl _)
        ((CategoricalPullback.π₂ _ _).mapIso e) ?_).symm⟩
      erw [((a.vcomp g).app ⟨U⟩).toFunctor.map_id (R'.objOf x).fst, Category.id_comp]
      exact (Category.comp_id ((g.app ⟨U⟩).toFunctor.map e.hom.fst)).symm.trans e.hom.w
    · rw [R.toBase_app]
      obtain ⟨e'⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e'.hom.snd

end HodgeAtoms.Stack
