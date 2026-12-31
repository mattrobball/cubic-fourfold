module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The marking of an atlas square by a torsor trivialization, read at a point. -/
theorem IsAtlasMarkedByTorsor.app {P Z Q X S D B U : SchPseudofunctor.{0}}
    {v : P ⟶ Z} {f : Z ⟶ Q} {p : P ⟶ X} {i : X ⟶ Q} {q : Q ⟶ D} {l : X ⟶ S}
    {n : S ⟶ D} {w : P ⟶ U} {s : U ⟶ S} {π : U ⟶ B} {c : B ⟶ D} {z : Z ⟶ B}
    {sqAtlas : v ≫ f ≅ p ≫ i} {neutralCell : i ≫ q ≅ l ≫ n} {e : p ≫ l ≅ w ≫ s}
    {triv : s ≫ n ≅ π ≫ c} {coverCell : v ≫ z ≅ w ≫ π} {mixedCell : f ≫ q ≅ z ≫ c}
    (h : IsAtlasMarkedByTorsor sqAtlas neutralCell e triv coverCell mixedCell)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : P.obj V) :
    (q.app V).toFunctor.map (cellAt sqAtlas.hom V x) ≫
        cellAt neutralCell.hom V ((p.app V).toFunctor.obj x) ≫
        (n.app V).toFunctor.map (cellAt e.hom V x) ≫
        cellAt triv.hom V ((w.app V).toFunctor.obj x) ≫
        (c.app V).toFunctor.map (cellAt coverCell.inv V x) =
      cellAt mixedCell.hom V ((v.app V).toFunctor.obj x) :=
  h V x

end HodgeAtoms
