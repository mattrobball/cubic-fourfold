module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The normalized list `a` of a relative GIT chamber coordinate datum consists of even integers,
is strictly increasing, and, when the scheme-theoretic fixed locus is nonempty, has as its values
exactly the doubled fixed-component character weights; so each non-final entry lies strictly below
some doubled fixed-component character weight. -/
@[blueprint "chamber_rank_facts"]
theorem chamberRankFacts
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data m a) :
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
    (∀ i : Fin m, ∃ k : ℤ, a i = 2 * k) ∧ (∀ i j : Fin m, i < j → a i < a j) ∧
      (Nonempty Z.left → Set.range a = Set.range (fun z : Z.left =>
        2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)) ∧
      (∀ i : Fin m, i.val < m - 1 → Nonempty Z.left → ∃ z₁ : Z.left,
        a i < 2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z₁) := by
  intro rep Z
  obtain ⟨⟨_, ⟨_, hstrict, heven, _⟩⟩, hrange, _⟩ := c
  refine ⟨heven, hstrict, hrange, fun i hi hZ => ?_⟩
  let i₁ : Fin m := ⟨i.val + 1, Nat.add_lt_of_lt_sub hi⟩
  obtain ⟨z₁, hz₁⟩ := (Set.ext_iff.1 (hrange hZ) (a i₁)).1 ⟨i₁, rfl⟩
  exact ⟨z₁, (hstrict i i₁ (Fin.lt_def.2 (Nat.lt_succ_self _))).trans_eq hz₁.symm⟩

end

end HodgeAtoms
