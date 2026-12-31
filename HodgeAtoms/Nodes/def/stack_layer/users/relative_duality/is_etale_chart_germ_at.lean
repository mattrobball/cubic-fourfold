module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.CategoryTheory.Sites.Point.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A chart germ sends every local section around the chosen lift to its image
in the sheaf fibre at the corresponding pointed étale neighborhood. -/
@[blueprint "is_etale_chart_germ_at"]
def IsEtaleChartGermAt {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    (x : GeometricPoint Y) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (V : Scheme.{u}) (b : StackInGroupoids.Hom (schemeStack V) Y)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V)
    (ι : ↥(V.presheaf.stalk y) →+*
          ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
            (structureSheafCommRing Y.toSchPseudofunctor))) : Prop :=
  ∀ (W : Scheme.{u}) (j : W ⟶ V) [IsOpenImmersion j]
    (l : Spec (CommRingCat.of x.K) ⟶ W) (hl : l ≫ j = t)
    (hy : j (l ξ) = y)
    (hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j)).vcomp b)),
    let C : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj W, (ofPresheafHom (yoneda.map j)).vcomp b, hW⟩
    let T := Spec (CommRingCat.of x.K)
    let z : geometricPointEtaleFiberValue x.point C :=
      { fst := Discrete.mk ()
        snd := ULift.up (Discrete.mk l)
        iso := ηT.symm ≪≫ (b.app ⟨op T⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k)) hl.symm)) }
    let q := e.inv.app C (cast (congrArg (fun F => F.obj C)
      (geometricPointEtaleFiber_eq_functor x.point)).symm z)
    ∀ (s : globalFunctions (yoneda.obj W)) (a : ↥(V.presheaf.stalk y)),
      (j.stalkMap (l ξ)).hom (cast (congrArg (fun v => ↥(V.presheaf.stalk v)) hy.symm) a) =
        (W.presheaf.germ ⊤ (l ξ) (by trivial)).hom (s.1 ((yoneda.obj W).elementsMk (op W) (𝟙 W))) →
      ι a = (p.toPresheafFiber C q
        (structureSheafCommRing Y.toSchPseudofunctor).obj).hom
          (((CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
            (structurePresheaf Y.toSchPseudofunctor)).app (op C)).hom s)

end HodgeAtoms.Stack
