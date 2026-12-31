module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import HodgeAtoms.Nodes.«def».singular_chern_character.api
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

/-- Unfolding equation for `bundleChernCharacter`: it is the `l`-th Chern character class of the
topological complex vector bundle associated to the sheaf, placed in degree `2 * l`. -/
theorem bundleChernCharacter_def (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (l : ℕ) :
    bundleChernCharacter F V l =
      let r := (exists_isConstantRank F V).choose
      let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
        ⟨V, (exists_isConstantRank F V).choose_spec⟩
      DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * l)
        ((algebraicBundleSingularChernCharacter F.over r V' ℂ).2 l) := by
  rfl

end HodgeAtoms.QRR
