module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.ranked_list

public section

open AlgebraicGeometry CategoryTheory

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

namespace HodgeAtoms

/-- The ranking by twice the character weights, its list of integer walls and chamber data,
with the facts the quotient sequence uses. -/
theorem exists_rankedSequenceData
    {V : Scheme.{0}} (v : V ⟶ S)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj G (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ S) (x₂ : X₂ ⟶ S)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
    letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
    ∃ (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
      (a : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 → ℤ),
      (∀ (rep : ∃ (F : Over S) (i : F ⟶ Over.mk v),
          IsClosedImmersion i.left ∧
          ∀ (T : Over S) (f : T ⟶ Over.mk v),
            f ∈ (fixedPointFunctor G (Over.mk v)).obj (Opposite.op T) ↔
              ∃ g : T ⟶ F, g ≫ i = f) (z : (schemeFixedLocus G (Over.mk v) rep).left),
        χ.toFun (fixedComponentEquiv v rep (ConnectedComponents.mk z)) =
          2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z) ∧
      1 ≤ (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 ∧
      (∀ (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1) (r : ℤ),
        (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 j = some r → r = a j) ∧
      (∀ j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1,
        (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 j = none →
          (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 = 1) ∧
      ((MulAction.fixedPoints ℂˣ (closedPoints V)).Nonempty → Set.range χ.toFun = Set.range a) ∧
      Nonempty (RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D
        (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 a) := by
  letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
  obtain ⟨χ, hχ, a, hn, -, hrank, hrange, hempty, hc⟩ :=
    exists_rankedChamberData v normal x₁ x₂ φ hφ B D
  have rep : ∃ (F : Over S) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over S) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor G (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f := by
    obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
      @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
        ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
    exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
  have hnone : ∀ j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1,
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 j = none →
        (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 = 1 := by
    intro j hj
    obtain ⟨o, ho, ho1, -⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B D χ j
    have ho3 : o = none := ho1.symm.trans hj
    subst ho3
    refine hempty ⟨fun z => ?_⟩
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe
      (fixedComponentEquiv v rep (ConnectedComponents.mk z))
    exact Set.eq_empty_iff_forall_notMem.1 ho y.1 y.2
  have hrange' : (MulAction.fixedPoints ℂˣ (closedPoints V)).Nonempty →
      Set.range χ.toFun = Set.range a := by
    rintro ⟨y, hy⟩
    have hsurj : ∀ F, ∃ z, fixedComponentEquiv v rep (ConnectedComponents.mk z) = F := by
      intro F
      obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe ((fixedComponentEquiv v rep).symm F)
      exact ⟨z, by rw [hz]; exact (fixedComponentEquiv v rep).apply_symm_apply F⟩
    obtain ⟨z, -⟩ := hsurj (ConnectedComponents.mk ⟨y, hy⟩)
    refine Eq.trans ?_ (hrange ⟨z⟩).symm
    ext r
    constructor
    · rintro ⟨F, rfl⟩
      obtain ⟨z', hz'⟩ := hsurj F
      exact ⟨z', ((congrArg χ.toFun hz').symm.trans (hχ z')).symm⟩
    · rintro ⟨z', rfl⟩
      exact ⟨_, hχ z'⟩
  exact ⟨χ, a, fun _ z => hχ z, hn, hrank, hnone, hrange', hc⟩

end HodgeAtoms
