module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_cover_descent
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_lift_of_fully_faithful
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- It suffices to lift into a fully faithful stack at tests admitting a
principal coordinate, without any finite type restriction on the tests. -/
theorem factor_of_principalCover {U B : Scheme.{0}} (π : U ⟶ B)
    [Surjective π] [Flat π] [LocallyOfFinitePresentation π]
    {X F G : SchPseudofunctor.{0}} [F.IsStack Scheme.fppfTopology]
    [G.IsPrestack Scheme.fppfTopology]
    (p : X ⟶ (schemeStack B).toSchPseudofunctor)
    (θ : X ⟶ G) (a : F ⟶ G)
    (ff : ∀ T : Scheme.{0}, (a.app ⟨op T⟩).toFunctor.Full ∧ (a.app ⟨op T⟩).toFunctor.Faithful)
    (h : ∀ (V : Scheme.{0}) (x : X.obj ⟨op V⟩) (u : V ⟶ U),
      ((p.app ⟨op V⟩).toFunctor.obj x).down.as = u ≫ π →
      (a.app ⟨op V⟩).toFunctor.essImage ((θ.app ⟨op V⟩).toFunctor.obj x)) :
    ∃ b : X ⟶ F, Nonempty (b ≫ a ≅ θ) := by
  have hf : ∀ W, (a.app W).toFunctor.FullyFaithful := fun W => by
    have := (ff W.as.unop).1
    have := (ff W.as.unop).2
    exact Functor.FullyFaithful.ofFullyFaithful _
  apply exists_strongTrans_lift_of_fullyFaithful θ a hf
  rintro ⟨⟨W⟩⟩ x
  let b : W ⟶ B := ((p.app ⟨op W⟩).toFunctor.obj x).down.as
  let R := (Sieve.generate (Presieve.singleton π)).pullback b
  have hR : R ∈ Scheme.fppfTopology W :=
    Scheme.fppfTopology.pullback_stable b
      (Precoverage.generate_mem_toGrothendieck π.singleton_mem_fppfPrecoverage)
  let z := (θ.app ⟨op W⟩).toFunctor.obj x
  have le : R ≤ a.localImageSieve z := by
    intro V f hf
    apply (a.mem_localImageSieve_iff z _).mpr
    obtain ⟨Z,u,t,ht,hu⟩ := hf
    cases ht
    let y := (X.map f.op.toLoc).toFunctor.obj x
    let P := (p.app ⟨op V⟩).toFunctor
    have hy : (P.obj y).down.as = u ≫ π :=
      (Discrete.eq_of_hom (X := (P.obj y).down) (Y := Discrete.mk (f ≫ b))
        (p.naturalityObjIso f.op.toLoc x).hom).trans hu.symm
    obtain ⟨l,⟨e⟩⟩ := h V y u hy
    exact ⟨l,⟨e ≪≫ θ.naturalityObjIso f.op.toLoc x⟩⟩
  have := (F.isStackFor' R hR).essSurj
  refine a.mem_essImage_of_toDescentData _ (fun T => hf ⟨op T⟩)
    (G.isPrestackFor' R hR).fullyFaithful z ?_
  exact fun i => (a.mem_localImageSieve_iff z _).mp (le _ i.property)

/-- A map over a scheme is an equivalence if it lifts objects and arrows
over each principal coordinate, with unique lifting for arrows. -/
theorem isEquivalence_of_principalCover {U B : Scheme.{0}} (π : U ⟶ B)
    [Surjective π] [Flat π] [LocallyOfFinitePresentation π]
    {F G : SchPseudofunctor.{0}} [F.IsStack Scheme.fppfTopology]
    [G.IsPrestack Scheme.fppfTopology] (a : F ⟶ G)
    (p : F ⟶ (schemeStack B).toSchPseudofunctor)
    (q : G ⟶ (schemeStack B).toSchPseudofunctor) (e : a ≫ q ≅ p)
    (hom : ∀ (V : Scheme.{0}) (x y : F.obj ⟨op V⟩) (u : V ⟶ U),
      ((p.app ⟨op V⟩).toFunctor.obj x).down.as = u ≫ π →
      ((p.app ⟨op V⟩).toFunctor.obj y).down.as = u ≫ π →
      Function.Bijective (fun m : x ⟶ y => (a.app ⟨op V⟩).toFunctor.map m))
    (obj : ∀ (V : Scheme.{0}) (y : G.obj ⟨op V⟩) (u : V ⟶ U),
      ((q.app ⟨op V⟩).toFunctor.obj y).down.as = u ≫ π →
      (a.app ⟨op V⟩).toFunctor.essImage y) :
    ∀ V : Scheme.{0}, (a.app ⟨op V⟩).toFunctor.IsEquivalence := by
  have ff (T : Scheme.{0}) :
      (a.app ⟨op T⟩).toFunctor.Full ∧ (a.app ⟨op T⟩).toFunctor.Faithful := by
    have h := bijective_of_principalCover π a p q e hom T
    exact ⟨⟨fun {x y} => (h x y).2⟩, ⟨fun {x y} => (h x y).1⟩⟩
  obtain ⟨b,⟨i⟩⟩ := factor_of_principalCover π q (𝟙 G) a ff obj
  intro V
  have := (ff V).1
  have := (ff V).2
  have : (a.app ⟨op V⟩).toFunctor.EssSurj := by
    constructor
    intro y
    exact ⟨(b.app ⟨op V⟩).toFunctor.obj y,
      ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i ⟨op V⟩)).app y⟩⟩
  exact {}

end HodgeAtoms.Stack
