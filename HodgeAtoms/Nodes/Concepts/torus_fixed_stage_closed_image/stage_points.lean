module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.OpenClosedPointReduction

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SpaceRep

universe u

variable {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
  {U : Scheme.{u}} {x : (schemeStack U).toSchPseudofunctor.StrongTrans G}
  (P : SpaceRep f x) {V W : Scheme.{u}} {g : V ⟶ U} {k : W ⟶ V}
  {fst : yoneda.obj W ⟶ P.space}

/-- A test factors through the represented pullback precisely when the corresponding
object lifts up to isomorphism. -/
theorem exists_lift_iff (hpb : IsPullback fst (yoneda.map k) P.toBase (yoneda.map g))
    {L : Scheme.{u}} (h : L ⟶ V) :
    (∃ l : L ⟶ W, l ≫ k = h) ↔
      ∃ z : F.obj ⟨op L⟩, Nonempty ((f.app ⟨op L⟩).toFunctor.obj z ≅
        (x.app ⟨op L⟩).toFunctor.obj ⟨⟨h ≫ g⟩⟩) := by
  constructor
  · rintro ⟨l, rfl⟩
    let a := yoneda.map l ≫ fst
    have ha : a ≫ P.toBase = yoneda.map ((l ≫ k) ≫ g) := by
      simp only [a, Category.assoc, hpb.w, Functor.map_comp]
    have hb := congrArg (fun t => yonedaEquiv t) ha
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, P.toBase_app] at hb
    let c := P.objOf (yonedaEquiv a)
    have hc : c.snd = ⟨⟨(l ≫ k) ≫ g⟩⟩ :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op L)).injective hb
    exact ⟨c.fst, ⟨c.iso ≪≫ (x.app ⟨op L⟩).toFunctor.mapIso (eqToIso hc)⟩⟩
  · rintro ⟨z, ⟨e⟩⟩
    let c : CategoricalPullback (f.app ⟨op L⟩).toFunctor (x.app ⟨op L⟩).toFunctor :=
      ⟨z, ⟨⟨h ≫ g⟩⟩, e⟩
    let a : yoneda.obj L ⟶ P.space := yonedaEquiv.symm (P.pointOf c)
    have ha : a ≫ P.toBase = yoneda.map h ≫ yoneda.map g := by
      apply yonedaEquiv.injective
      rw [← yoneda.map_comp, yonedaEquiv_yoneda_map, yonedaEquiv_comp]
      exact (congrArg (P.toBase.app (op L)) (yonedaEquiv.apply_symm_apply (P.pointOf c))).trans
        (P.toBase_pointOf c)
    refine ⟨yoneda.preimage (hpb.lift a (yoneda.map h) ha), yoneda.map_injective ?_⟩
    rw [yoneda.map_comp, yoneda.map_preimage, hpb.lift_snd]

/-- For a preimmersion the lift can be tested over the given field itself. -/
theorem mem_range_iff_lift [IsPreimmersion k]
    (hpb : IsPullback fst (yoneda.map k) P.toBase (yoneda.map g))
    {K : Type u} [Field K] (h : Spec (.of K) ⟶ V) :
    h default ∈ Set.range k ↔
      ∃ z : F.obj ⟨op (Spec (.of K))⟩, Nonempty ((f.app ⟨op (Spec (.of K))⟩).toFunctor.obj z ≅
        (x.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨h ≫ g⟩⟩) := by
  rw [← P.exists_lift_iff hpb h]
  constructor
  · rintro ⟨w, hw⟩
    exact Stacks.AlgebraicGeometry.exists_lift_of_isPreimmersion k h w hw
  · rintro ⟨l, rfl⟩
    exact ⟨l default, rfl⟩

end HodgeAtoms.Stack.SpaceRep
