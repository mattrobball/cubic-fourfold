module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.endpoint_weight_strict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_limit_weight_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.strict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.occurring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_self_limit

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj
local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

namespace HodgeAtoms

/-- The weights at the two ends of the compactification lie strictly below, respectively above,
every fixed-component weight. -/
theorem endpointWeights_outside_fixedWeights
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
    let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
        IsClosedImmersion i.left ∧
        ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
          f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
            ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
    let w := fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data
    ∀ z : Z.left,
      (∀ ξ : X₁, ∀ b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left (C.endpoint₁.left ξ)), b < w z) ∧
      (∀ ξ : X₂, ∀ b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left (C.endpoint₂.left ξ)), w z < b) := by
  intro C W rep Z w z
  let := C.actionX₂
  let : SheafOfModules.IsCoherent C.E := C.isCoherentE
  let : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  let := ClosedPointAction.action v
  obtain ⟨hsrc, htgt, hsrcW, htgtW⟩ :=
    sourceOpenTargetOpen_endpointWeight v normal x₁ x₂ φ hφ B data
  obtain ⟨hlo, hhi⟩ := endpoint_weight_strict v normal x₁ x₂ φ hφ B data
  obtain ⟨β₁, hβ₁⟩ := exists_endWeight v normal x₁ x₂ φ hφ B data x₁
    data.nativeCompactification.endpoint₁ data.nativeCompactification.endpoint₁_closedImmersion
    data.nativeCompactification.endpoint₁_boundary
  obtain ⟨β₂, hβ₂⟩ := exists_endWeight v normal x₁ x₂ φ hφ B data x₂
    data.nativeCompactification.endpoint₂ data.nativeCompactification.endpoint₂_closedImmersion
    data.nativeCompactification.endpoint₂_boundary
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  have hfin : ∀ pt, (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
      pt).Finite := fun pt => by
    obtain ⟨s, hs⟩ := occurringCharacterWeights_subset_finset x₂ C.E C.linearization
      C.actionX₂_trivial W pt
    exact s.finite_toSet.subset hs
  have hne := fun pt => occurringCharacterWeights_nonempty x₂ C.E C.linearization
    C.actionX₂_trivial W pt
  have hclosed : ∀ O : V.Opens, (O : Set V).Nonempty → ∃ y : closedPoints V, y.val ∈ O := by
    intro O hO
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hO O.isOpen.isLocallyClosed
    exact ⟨⟨y, hyc⟩, hy⟩
  have hnf : ∀ (e : Bool) (y : closedPoints V),
      (¬∃ y', (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e y y') →
      y ∉ MulAction.fixedPoints ℂˣ (closedPoints V) := fun e y h hy =>
    h ⟨y, fixedPoint_selfLimit v normal e y hy⟩
  constructor
  · intro ξ b hb
    obtain ⟨y, hy⟩ := hclosed _ B.sourceOpen_nonempty
    have hynf := hnf false y ((hsrc y).1 hy)
    obtain ⟨b₀, hb₀, hmin⟩ := Set.exists_min_image _ id (hfin _)
      (hne (C.projectiveEmbedding.left (C.compactification.j y.val)))
    obtain ⟨ξ', hξ'⟩ := hsrcW y hynf hy b₀ ⟨hb₀, hmin⟩
    rw [hβ₁ ξ] at hb
    rw [hβ₁ ξ'] at hξ'
    rw [Set.mem_singleton_iff.mp hb, ← Set.mem_singleton_iff.mp hξ']
    exact hlo y hynf hy b₀ ⟨hb₀, hmin⟩ z
  · intro ξ b hb
    obtain ⟨y, hy⟩ := hclosed _ B.targetOpen_nonempty
    have hynf := hnf true y ((htgt y).1 hy)
    obtain ⟨b₀, hb₀, hmax⟩ := Set.exists_max_image _ id (hfin _)
      (hne (C.projectiveEmbedding.left (C.compactification.j y.val)))
    obtain ⟨ξ', hξ'⟩ := htgtW y hynf hy b₀ ⟨hb₀, hmax⟩
    rw [hβ₂ ξ] at hb
    rw [hβ₂ ξ'] at hξ'
    rw [Set.mem_singleton_iff.mp hb, ← Set.mem_singleton_iff.mp hξ']
    exact hhi y hynf hy b₀ ⟨hb₀, hmax⟩ z

end HodgeAtoms
