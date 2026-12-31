module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.dmDerivedPullbackSquareIso_naturality
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.conjugatedMap_faces

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Two derived action cocycles provide the same pair of face comparisons
for every conjugated morphism between the two objects. -/
theorem dmConjugatedMap_faces
    {X Y Z : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)]
    {p a : StackInGroupoids.Hom Y X} {q m b : StackInGroupoids.Hom Z Y}
    (hm : m.vcomp p = q.vcomp p) (hk : q.vcomp a = b.vcomp p)
    (hz : b.vcomp a = m.vcomp a) :
    let P := dmStackDerivedPullback p hX hY
    let A := dmStackDerivedPullback a hX hY
    let Q := dmStackDerivedPullback q hY hZ
    let M := dmStackDerivedPullback m hY hZ
    let B := dmStackDerivedPullback b hY hZ
    ∃ (i : P ⋙ Q ≅ P ⋙ M) (j : A ⋙ Q ≅ P ⋙ B),
      ∀ {V W : DerivedCategory (DifferentialStackModules X)}
        (v : P.obj V ≅ A.obj V) (w : P.obj W ≅ A.obj W),
        M.mapIso v = dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance
          hm hk hz V v →
        M.mapIso w = dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance
          hm hk hz W w →
        ∀ f : V ⟶ W, let α := v.hom ≫ A.map f ≫ w.inv;
          i.hom.app V ≫ M.map α ≫ i.inv.app W =
            Q.map v.hom ≫ j.hom.app V ≫ B.map α ≫ j.inv.app W ≫ Q.map w.inv := by
  intro P A Q M B
  let i : P ⋙ M ≅ P ⋙ Q := NatIso.ofComponents
    (dmDerivedPullbackSquareIso hX hY hY hZ hm)
    (fun f => dmDerivedPullbackSquareIso_naturality hX hY hY hZ hm f)
  let j : A ⋙ Q ≅ P ⋙ B := NatIso.ofComponents
    (dmDerivedPullbackSquareIso hX hY hY hZ hk)
    (fun f => dmDerivedPullbackSquareIso_naturality hX hY hY hZ hk f)
  let z : A ⋙ B ≅ A ⋙ M := NatIso.ofComponents
    (dmDerivedPullbackSquareIso hX hY hY hZ hz)
    (fun f => dmDerivedPullbackSquareIso_naturality hX hY hY hZ hz f)
  refine ⟨i.symm, j, ?_⟩
  intro V W v w hv hw f
  rw [dmDerivedCocycleIso_eq] at hv hw
  exact conjugatedMap_faces P A Q M B i.symm j z v w hv hw f

end HodgeAtoms
