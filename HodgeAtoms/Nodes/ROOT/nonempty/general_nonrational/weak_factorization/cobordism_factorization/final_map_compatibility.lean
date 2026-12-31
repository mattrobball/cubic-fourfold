module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence.api

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- For the quotient sequence built from the compactified-cobordism datum, with
`κ₂` the endpoint quotient identification induced by the positive
endpoint-limit map, the last descended morphism satisfies `w_m = κ₂` over
`ℂ`: the last quotient `W_m`, as an object over `X₂`, is `Over.mk κ₂`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.final_map_compatibility"]
theorem final_map_compatibility
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c)
    (hm : 0 < m) :
    (S.1 (Fin.last m)).2.1 = Over.mk B.kappa2.hom := by
  have h := cobordismQuotientSequence_last_term v normal x₁ x₂ φ hφ B D χ m a c S hm
  exact congrArg (fun t => t.2.1) h

end

end HodgeAtoms
