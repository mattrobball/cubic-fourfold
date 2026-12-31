module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_descent
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- For a map of prestacks over a scheme, it suffices to test bijectivity
on arrows between objects whose common parameter lifts to an fppf cover. -/
theorem bijective_of_principalCover {U B : Scheme.{0}} (π : U ⟶ B)
    [Surjective π] [Flat π] [LocallyOfFinitePresentation π]
    {F G : SchPseudofunctor.{0}} [F.IsPrestack Scheme.fppfTopology]
    [G.IsPrestack Scheme.fppfTopology] (α : F ⟶ G)
    (p : F ⟶ (schemeStack B).toSchPseudofunctor)
    (q : G ⟶ (schemeStack B).toSchPseudofunctor)
    (e : α ≫ q ≅ p)
    (h : ∀ (V : Scheme.{0}) (x y : F.obj ⟨op V⟩) (u : V ⟶ U),
      ((p.app ⟨op V⟩).toFunctor.obj x).down.as = u ≫ π →
      ((p.app ⟨op V⟩).toFunctor.obj y).down.as = u ≫ π →
      Function.Bijective (fun a : x ⟶ y => (α.app ⟨op V⟩).toFunctor.map a))
    (W : Scheme.{0}) (x y : F.obj ⟨op W⟩) :
    Function.Bijective (fun a : x ⟶ y => (α.app ⟨op W⟩).toFunctor.map a) := by
  let b : W ⟶ B := ((p.app ⟨op W⟩).toFunctor.obj x).down.as
  have hR : Sieve.generate (Presieve.singleton π) ∈ Scheme.fppfTopology B :=
    Precoverage.generate_mem_toGrothendieck π.singleton_mem_fppfPrecoverage
  refine homMap_bijective_of_sieve α x y (Scheme.fppfTopology.pullback_stable b hR) ?_
  intro V f hf
  obtain ⟨Z,u,t,ht,hu⟩ := hf
  cases ht
  let X := (F.map f.op.toLoc).toFunctor.obj x
  let Y := (F.map f.op.toLoc).toFunctor.obj y
  let P := (p.app ⟨op V⟩).toFunctor
  have hx : (P.obj X).down.as = u ≫ π := by
    have l : P.obj X ≅ ((schemeStack B).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((p.app ⟨op W⟩).toFunctor.obj x) := p.naturalityObjIso f.op.toLoc x
    exact (Discrete.eq_of_hom (X := (P.obj X).down) (Y := Discrete.mk (f ≫ b)) l.hom).trans hu.symm
  apply (Function.bijective_iff_existsUnique _).mpr
  intro g
  have m : P.obj X ⟶ P.obj Y :=
    (e.inv.as.app ⟨op V⟩).toNatTrans.app X ≫
      (q.app ⟨op V⟩).toFunctor.map g ≫ (e.hom.as.app ⟨op V⟩).toNatTrans.app Y
  have hy := (Discrete.eq_of_hom (X := (P.obj X).down) (Y := (P.obj Y).down) m).symm.trans hx
  exact (Function.bijective_iff_existsUnique _).mp (h V X Y u hx hy) g

end HodgeAtoms.Stack
