module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.translation_left_of_fixed

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- A closed point of the compactification outside the open cobordism is fixed by the torus. -/
@[blueprint "boundary_closed_point_fixed"]
theorem boundaryClosedPoint_fixed
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
    let C := data.nativeCompactification
    letI := C.actionVbar
    letI := ClosedPointAction.action C.compactification.p
    ∀ ξ : closedPoints C.compactification.Xbar,
      ξ.val ∉ Set.range C.compactification.j →
        ξ ∈ MulAction.fixedPoints Kˣ (closedPoints C.compactification.Xbar) := by
  intro C ξ hξ u
  let := C.actionVbar
  have hmem : ξ.val ∈ Set.range C.endpoint₁.left ∪ Set.range C.endpoint₂.left := by
    by_contra h
    exact hξ (C.compactification_complement ▸ h)
  apply Subtype.ext
  rw [ClosedPointAction.translation_apply]
  rcases hmem with ⟨y, hy⟩ | ⟨y, hy⟩
  · rw [← hy]
    exact translation_left_of_fixed C.endpoint₁ C.endpoint₁_fixed u y
  · rw [← hy]
    exact translation_left_of_fixed C.endpoint₂ C.endpoint₂_fixed u y

end

end HodgeAtoms
