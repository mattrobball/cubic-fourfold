module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Birational.Composition

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- For the quotient sequence built from a compactified-cobordism datum over `ℂ`, the
first descended morphism `w₀ = κ₁ ≫ endpoint₁ ≫ p` (the descent of the invariant
projection `p` through the negative endpoint-limit map) satisfies `w₀ = φ ∘ κ₁`
as rational maps `B₋/Gₘ ⤏ X₂`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.initial_map_compatibility"]
theorem initialMapCompatibility
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
    let C := D.nativeCompactification
    letI : IsIntegral B.Qminus := B.geometricMinus.1
    (B.kappa1.hom ≫ C.endpoint₁.left ≫ C.pi₂.left).toRationalMap =
      (B.kappa1.hom.toRationalMap).comp φ.toRationalMap := by
  intro C
  have : IsIntegral B.Qminus := IsIntegral.of_isIso B.kappa1.inv
  have h :
      (B.kappa1.hom ≫ C.endpoint₁.left ≫ C.pi₂.left).toRationalMap =
        (B.kappa1.hom.toRationalMap).comp φ.toRationalMap := by
    rw [Scheme.Hom.toRationalMap_comp, C.pi₂_endpoint₁]
  exact h

end

end HodgeAtoms
