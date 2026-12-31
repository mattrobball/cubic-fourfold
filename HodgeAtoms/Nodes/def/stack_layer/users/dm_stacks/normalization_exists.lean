module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.affine_integral_normalization
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.coarse_dense_affine_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.normalization_exists.normalization_function_field_bijective
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import TauCeti.RingTheory.Nagata

/-!
# Existence of a normalization of an integral closed substack

New-layer restatement (stacks over `Spec K` for a field `K`, any universe `u`) of the old
`normalization_exists` of the first Chern operation nodes (stated there over `Spec ℂ` at universe 0,
for the old `NormalizationDatum`, an alias of the old `DMStackNormalization`). Nothing in it uses the
complex numbers; a field base is kept because over a general base the normalization need not be
finite (non-Japanese rings).
-/

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a field `K`, a stack `Y` over `K` and an integral closed substack `W` of `Y` (so `Y` is a
separated Deligne–Mumford stack of finite type over `K`), there is a normalization of `W`: the type
of DM-stack normalizations of `W` (a finite birational morphism from a normal integral stack, with
its identification of function fields) is nonempty. -/
@[blueprint "def.stack_layer.users.dm_stacks.normalization_exists"]
theorem dmStackNormalization_exists (K : Type u) [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack Y) :
    Nonempty (normalizationDatum Y W) := by
  obtain ⟨hAff, -, hIntV⟩ := selectedCoarseDenseAffineOpen_properties Y W
  set V := (selectedCoarseDenseAffineOpen Y W).2.2.1 with hV
  have hLFT := coarseDenseAffine_locallyOfFiniteType Y W
  obtain ⟨hFin, hNorm, hDom, hIntN⟩ :=
    @affine_integral_normalization K _ V hAff hIntV _ hLFT
  set g := V.fromSpecStalk (genericPoint V)
  have hBij := @HodgeAtoms.IntegralSubstack.normalization_function_field_bijective V hAff hIntV hIntN hDom
  exact @normalization_from_coarse_affine K _ Y W V g.normalization g.fromNormalization
    hIntN hIntV hDom hFin hNorm hBij hV

end HodgeAtoms.Stack.IntegralSubstack
