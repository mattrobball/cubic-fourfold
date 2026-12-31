module

public import HodgeAtoms.Nodes.Concepts.CollapsibilityRanking
import all HodgeAtoms.Nodes.Concepts.CollapsibilityRanking

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- A function on the connected components of the fixed closed-point locus that
strictly increases along the orbit relation `precedes` from
`OrbitLimits.construction`, and whose attracting strata above and repelling strata
below every integer have closed unions, is a collapsibility ranking with that
underlying function. -/
theorem collapsibilityRanking_exists
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (f : letI := ClosedPointAction.action v
      ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V)) → ℤ)
    (hf : letI := ClosedPointAction.action v
      ∀ {a b : ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V))},
        (let (_, _, _, _, _, _, _, _, _, _, prec) :=
          (OrbitLimits.construction v normal).val; prec a b) → f a < f b)
    (hA : letI := ClosedPointAction.action v
      ∀ r : ℤ, IsClosed (⋃ F, ⋃ (_ : r < f F),
        (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F))
    (hR : letI := ClosedPointAction.action v
      ∀ r : ℤ, IsClosed (⋃ F, ⋃ (_ : f F < r),
        (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F)) :
    ∃ χ : collapsibilityRanking v normal x₁ x₂ φ hφ B, χ.toFun = f := by
  exact ⟨⟨f, hf, hA, hR⟩, rfl⟩

end HodgeAtoms
