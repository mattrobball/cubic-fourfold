module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

/-- The point of the stack given by the scheme of an embedding chart. -/
abbrev RelativeConeEmbeddingChart.point (c : RelativeConeEmbeddingChart p) : X.toSchPseudofunctor.CoGrothendieck :=
  ⟨c.U, (c.toSource.app ⟨op c.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 c.U)))⟩

/-- The map of schemes under a map to the point of an embedding chart. -/
abbrev RelativeConeEmbeddingChart.pointBase (c : RelativeConeEmbeddingChart p) {x : X.toSchPseudofunctor.CoGrothendieck}
    (φ : x ⟶ c.point) : x.base ⟶ c.U := φ.base

/-- The equation of a point of the cone on a chart, over a given map to the chart. -/
def ConePointEquationAt (c : RelativeConeEmbeddingChart p) {n : ℕ}
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    (s : Fin n → N.carrier.val.obj (op c.point))
    {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point) (m : N.carrier.val.obj (op x)) : Prop :=
  letI := c.isClosedImmersion
  ∃ (ν : Over.mk (c.pointBase φ) ⟶ Over.mk c.i.normalConeToBase) (a : N₀.carrier.val.obj (op x)),
    δ.val.app (op x) a = -(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
        X.isGroupoid)).obj.obj (op x) from normalConeSectionValue c.i (Over.mk (c.pointBase φ)) ν (w k)) •
            (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s k))) - m

end HodgeAtoms.Stack
