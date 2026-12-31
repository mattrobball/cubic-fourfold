module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pre_cone_complex
public import Mathlib.Basic.Finite.Defs

/-!
# Regular cone complexes

The axioms making `HodgeAtoms.PreConeComplex` data a conical polyhedral complex with integral
structure all of whose cones are regular: finitely many cells and rays, the face relation is a
partial order, the rays of each face are a subset of the rays of its cell, and the faces of
a cell correspond exactly to subsets of its rays. Each ray labels a unique one-dimensional
cell, which is a face of every cell containing that ray.
-/

public section

namespace HodgeAtoms

universe u

/-- The finiteness and face laws of a regular cone complex. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular"]
def PreConeComplex.IsRegular (K : PreConeComplex.{u}) : Prop :=
  Finite K.Cell ∧ Finite K.Ray ∧
  (∀ c, K.faceLE c c) ∧
  (∀ c d e, K.faceLE c d → K.faceLE d e → K.faceLE c e) ∧
  (∀ c d, K.faceLE c d → K.faceLE d c → c = d) ∧
  (∀ c d, K.faceLE d c → K.rays d ⊆ K.rays c) ∧
  (∀ c, ∀ S ⊆ K.rays c, ∃! d, K.faceLE d c ∧ K.rays d = S) ∧
  (∀ r, ∃! c, K.rays c = {r})

end HodgeAtoms
