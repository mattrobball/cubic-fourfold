module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.Topology.Category.TopCat.Fiber

public section

open CategoryTheory AlgebraicGeometry

/-- The fiber of the relative normalization map on points, defined as a transparent alias for
the underlying type of `TopCat.Hom.fiber (Scheme.forgetToTop.map g.fromNormalization) q` so that
branch points and fiber equalities use `Subtype.val` and `Subtype.property` directly. The fibre
equality transports the canonical residue-field map to the specified point of the base. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch"]
abbrev «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch»
    {X D : Scheme} (g : X ⟶ D) [QuasiCompact g] [QuasiSeparated g] (q : D) :
    Type _ :=
  TopCat.Hom.fiber (Scheme.forgetToTop.map g.fromNormalization) q

