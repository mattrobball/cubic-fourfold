module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_closed_point_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- At a closed point of the compactification outside the open cobordism, an odd integer never
lies between twice two occurring character weights. -/
@[blueprint "boundary_point_odd_twist"]
theorem boundaryPoint_not_between_weights
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
    let C := data.nativeCompactification
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    ∀ (ζ : closedPoints C.compactification.Xbar), ζ.val ∉ Set.range C.compactification.j →
      ∀ A k : ℤ, A = 2 * k →
        ¬∃ b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
            (C.projectiveEmbedding.left ζ.val),
          ∃ b' ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
            (C.projectiveEmbedding.left ζ.val),
            2 * b ≤ A + 1 ∧ A + 1 ≤ 2 * b' := by
  intro C W ζ hζ A k hk
  rintro ⟨b1, hb1, b2, hb2, h2, h3⟩
  obtain ⟨b, hb⟩ := fixedPoint_occurringWeights_singleton v normal x₁ x₂ φ hφ B data ζ
    (boundaryClosedPoint_fixed v normal x₁ x₂ φ hφ B data ζ hζ)
  have e1 : b1 = b := Set.eq_of_mem_singleton (hb.subset hb1)
  have e2 : b2 = b := Set.eq_of_mem_singleton (hb.subset hb2)
  subst e1
  subst e2
  omega

end

end HodgeAtoms
