module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreSum
public import Mathlib.Algebra.Group.Monoid

public noncomputable section

namespace HodgeAtoms

/-- Identify target coefficients after a monomial substitution, retaining
the finiteness assertion on each fiber of the actual support. -/
@[blueprint "fourier_coefficient_reindex"]
def FourierCoefficientReindex {D L M A : Type*} [AddCommMonoid A]
    (exponent : D → L) (v : D → M → A) (out : L → M → A) : Prop :=
  ∀ l m, {d : D | exponent d = l ∧ v d m ≠ 0}.Finite ∧
    out l m = SourceMapInjective.fibreSum exponent (fun d => v d m) l

end HodgeAtoms
