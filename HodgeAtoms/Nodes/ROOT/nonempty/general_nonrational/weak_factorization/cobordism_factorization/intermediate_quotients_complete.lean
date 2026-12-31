module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.intermediate_maps_projective
import Hironaka.Scheme.ProjectiveBundle.Proper

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- For the quotient sequence `W₀,…,W_m` of the compactified cobordism, every
`W_i` is complete over `ℂ`: its structure morphism to `Spec ℂ` (the descent
`w_i : W_i → X₂` followed by `x₂ : X₂ → Spec ℂ`) is proper. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.intermediate_quotients_complete"]
theorem intermediateQuotientsComplete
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
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c) :
    ∀ i : Fin (m + 1), IsProper ((S.1 i).2.1.hom ≫ x₂) := by
  intro i
  -- `wᵢ : Wᵢ → X₂` is Grothendieck-projective, hence proper.
  have hw : IsProper ((S.1 i).2.1.hom) :=
    @IsGrothendieckProjective.isProper _ _ ((S.1 i).2.1.hom)
      (intermediateMapsProjective v normal x₁ x₂ φ hφ B D χ m a c S i).1
  -- `x₂ : X₂ → Spec ℂ` factors as the closed immersion `endpoint₂` followed by
  -- the proper structure map of the compactification, hence is proper.
  let C := D.nativeCompactification
  have hx₂ : C.endpoint₂.left ≫ C.compactification.p = x₂ := Over.w C.endpoint₂
  have hx₂Prop : IsProper x₂ := by
    rw [← hx₂]
    haveI : IsClosedImmersion C.endpoint₂.left := C.endpoint₂_closedImmersion
    exact IsProper.instCompScheme C.endpoint₂.left C.compactification.p
  exact @IsProper.instCompScheme _ _ _ _ _ hw hx₂Prop

end

end HodgeAtoms
