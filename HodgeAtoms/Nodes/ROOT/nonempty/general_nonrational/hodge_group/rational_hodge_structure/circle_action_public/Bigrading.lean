module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Hodge.Realification
@[expose] public section
open scoped DirectSum TensorProduct
open TauCeti TauCeti.Hodge
universe u
namespace HodgeAtoms.CircleAction
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ω : Conjugation W}

/-- A finite Hodge bigrading of a complex vector space `W` with a conjugation `ω`:
complex subspaces `piece (p, q)` indexed by all of `ℤ × ℤ`, with finitely many nonzero,
whose internal direct sum is `W`, and which `ω` swaps according to `(p, q) ↦ (q, p)`.

The coefficients are `ℂ` throughout: the pieces are complex subspaces and `ω` is
conjugate-linear over `ℂ`, so this is not a narrowing choice. This differs from
`TauCeti.Hodge.IsHodgeBigrading`, Deligne's mixed bigrading relative to a rational
lattice and two filtrations, where conjugation holds only modulo lower weight and
neither exhaustion nor finite support is assumed; see the node file. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.bigrading"]
structure Bigrading (W : Type u) [AddCommGroup W] [Module ℂ W]
    (ω : Conjugation W) where
  /-- The `(p, q)` piece. -/
  piece : ℤ × ℤ → Submodule ℂ W
  /-- `W` is the internal direct sum of the pieces. -/
  isInternal : DirectSum.IsInternal piece
  /-- Only finitely many pieces are nonzero. -/
  finite_support : {pq | piece pq ≠ ⊥}.Finite
  /-- The conjugation carries the `(p, q)` piece onto the `(q, p)` piece. -/
  conj_piece : ∀ pq, (piece pq).map ω.toEquiv.toLinearMap = piece (pq.2, pq.1)

namespace Bigrading





end Bigrading










end HodgeAtoms.CircleAction
