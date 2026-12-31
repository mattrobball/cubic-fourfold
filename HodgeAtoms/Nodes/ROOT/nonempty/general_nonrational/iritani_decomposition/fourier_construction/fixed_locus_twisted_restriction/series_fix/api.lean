module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- A morphism whose normal bundle has a weight decomposition is equivariant for the trivial
action on its source. -/
theorem bigJFixed_normal_equivariant {Y F : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    {i : F.over ⟶ Y.over} {W : Finset ℤ} {V : W → FiniteLocallyFreeSheaf F.scheme}
    (h : IsNormalWeightDecomposition Y F i W V) :
    letI : ModObj (T).X F.over := ModObj.trivialAction (T).X F.over
    IsModHom (T).X i := by
  obtain ⟨-, h, -⟩ := h
  exact h

end HodgeAtoms
