module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
public import Mathlib.AlgebraicGeometry.Sites.BigZariski

public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- Tests whose base map lifts along a Zariski locally split morphism
form a locally essentially surjective full subcategory. -/
theorem liftableSchemeTests {B E : Scheme.{0}} (π : E ⟶ B)
    (hs : ∃ O : B → B.Opens, (⨆ i, O i) = ⊤ ∧
      ∀ i, ∃ s : (O i).toScheme ⟶ E, s ≫ π = (O i).ι)
    {G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (b : G ⟶ (schemeStack B).toSchPseudofunctor) :
    ∃ (P : G.ObjectProperty) (_ : P.IsClosedUnderMapObj),
      (∀ U (x : G.obj U), P.prop U x ↔
        ∃ u : U.as.unop ⟶ E, u ≫ π = ((b.app U).toFunctor.obj x).down.as) ∧
      P.ι.IsLocallyEssSurj Scheme.zariskiTopology := by
  let P : G.ObjectProperty := ⟨fun U x =>
    ∃ u : U.as.unop ⟶ E, u ≫ π = ((b.app U).toFunctor.obj x).down.as⟩
  have nat {U V} (f : U ⟶ V) (x : G.obj U) :
      ((b.app V).toFunctor.obj ((G.map f).toFunctor.obj x)).down.as =
        f.as.unop ≫ ((b.app U).toFunctor.obj x).down.as := by
    exact Discrete.eq_of_hom (X := ((b.app V).toFunctor.obj ((G.map f).toFunctor.obj x)).down)
      (Y := (((schemeStack B).toSchPseudofunctor.map f).toFunctor.obj
        ((b.app U).toFunctor.obj x)).down) (b.naturalityObjIso f x).hom
  have hP : P.IsClosedUnderMapObj := by
    constructor
    rintro U V x ⟨u, hu⟩ f
    exact ⟨f.as.unop ≫ u, by rw [Category.assoc, hu, nat]⟩
  refine ⟨P, hP, fun _ _ => Iff.rfl, ⟨?_⟩⟩
  intro U x
  obtain ⟨O, ho, h⟩ := hs
  let c := B.openCoverOfIsOpenCover O ho
  let t : U ⟶ B := ((b.app _).toFunctor.obj x).down.as
  refine ⟨_, Scheme.zariskiTopology.pullback_stable t c.mem_grothendieckTopology, ?_⟩
  intro V f hf
  refine ⟨⟨(G.map f.op.toLoc).toFunctor.obj x, ?_⟩, ⟨Iso.refl _⟩⟩
  change Sieve.ofArrows c.X c.f (f ≫ t) at hf
  obtain ⟨_, g, _, ⟨i⟩, e⟩ := hf
  obtain ⟨s, hs⟩ := h i
  let g' : V ⟶ (O i).toScheme := g
  exact ⟨g' ≫ s, (Category.assoc g' s π).trans
    ((congrArg (g' ≫ ·) hs).trans (e.trans (nat f.op.toLoc x).symm))⟩

end HodgeAtoms
