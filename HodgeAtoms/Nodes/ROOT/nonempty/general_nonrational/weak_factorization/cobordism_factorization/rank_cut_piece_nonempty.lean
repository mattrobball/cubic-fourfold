module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- For every compactified-cobordism datum over an algebraically closed field `K`, every strict
ranking `χ`, and every index `0 ≤ i < m` in the rank-cut construction, the open subscheme `B_{a_i}`
is nonempty. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_nonempty"]
theorem rankCutPiece_nonempty
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (i : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1) :
    Nonempty ((rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.2 i).toScheme := by
  let _ : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  -- The orbit map of a fixed closed point is constant.
  have hconst : ∀ p : closedPoints V, p ∈ MulAction.fixedPoints Kˣ (closedPoints V) →
      ClosedPointAction.orbit v p =
        CartesianMonoidalCategory.toUnit 𝐆 ≫ (ClosedPointAction.closedPointEquiv v).symm p := by
    intro p hp
    apply Over.OverMorphism.ext
    have : LocallyOfFiniteType 𝐆.hom :=
      TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
    have : LocallyOfFiniteType ((ClosedPointAction.orbit v p).left ≫ v) := by
      have h : (ClosedPointAction.orbit v p).left ≫ v = 𝐆.hom := (ClosedPointAction.orbit v p).w
      rw [h]
      infer_instance
    have : IsReduced 𝐆.left := (congrArg IsReduced
      (TauCeti.DiagonalizableGroup.groupScheme_X_left K
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).mpr
      (inferInstanceAs (IsReduced (Spec (CommRingCat.of
        (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)))))))
    apply ext_of_apply_eq v Set.univ isOpen_univ.isLocallyClosed dense_univ
    · intro t _ ht
      let q := (ClosedPointAction.closedPointEquiv 𝐆.hom).symm ⟨t, ht⟩
      have hq : q.left (IsLocalRing.closedPoint K) = t := by
        rw [← ClosedPointAction.closedPointEquiv_val, Equiv.apply_symm_apply]
      have he : ClosedPointAction.closedPointEquiv v (q ≫ ClosedPointAction.orbit v p) = p := by
        open scoped CategoryTheory.MonObj in
        (let b : Kˣ := ClosedPointAction.pointsEquiv q
         have hb : ClosedPointAction.pointsEquiv.symm b = q :=
           ClosedPointAction.pointsEquiv.symm_apply_apply q
         have h := ClosedPointAction.orbit_evaluate v b p
         rw [hb] at h
         exact h.trans (hp b))
      have hc : q ≫ CartesianMonoidalCategory.toUnit 𝐆 ≫
          (ClosedPointAction.closedPointEquiv v).symm p =
          (ClosedPointAction.closedPointEquiv v).symm p := by
        rw [← Category.assoc, CartesianMonoidalCategory.toUnit_unique
          (q ≫ CartesianMonoidalCategory.toUnit 𝐆) (𝟙 _), Category.id_comp]
      have he' : ClosedPointAction.closedPointEquiv v (q ≫ ClosedPointAction.orbit v p) =
          ClosedPointAction.closedPointEquiv v (q ≫ CartesianMonoidalCategory.toUnit 𝐆 ≫
            (ClosedPointAction.closedPointEquiv v).symm p) := by
        rw [he, hc, Equiv.apply_symm_apply]
      have hh := congrArg Subtype.val he'
      change (ClosedPointAction.orbit v p).left (q.left (IsLocalRing.closedPoint K)) =
        (CartesianMonoidalCategory.toUnit 𝐆 ≫
          (ClosedPointAction.closedPointEquiv v).symm p).left
            (q.left (IsLocalRing.closedPoint K)) at hh
      rw [hq] at hh
      exact hh
    · exact (ClosedPointAction.orbit v p).w.trans
        (CartesianMonoidalCategory.toUnit 𝐆 ≫ (ClosedPointAction.closedPointEquiv v).symm p).w.symm
  -- A fixed point lies in the attracting or repelling set of its own component only.
  have hown : ∀ (p : ↥(MulAction.fixedPoints Kˣ (closedPoints V)))
      (F : ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V))),
      (p.1 ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F →
        ConnectedComponents.mk p = F) ∧
      (p.1 ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F →
        ConnectedComponents.mk p = F) := by
    obtain ⟨data, hdata, -, -, -, -, -, -, hunique, -⟩ := OrbitLimits.construction v normal
    subst hdata
    intro p F
    have hzero : ∀ (A : Over 𝐒) (s : MonoidalCategoryStruct.tensorUnit (Over 𝐒) ⟶ A) (y : closedPoints V),
        ClosedPointAction.closedPointEquiv v (s ≫ CartesianMonoidalCategory.toUnit A ≫
          (ClosedPointAction.closedPointEquiv v).symm y) = y := by
      intro A s y
      rw [← Category.assoc, CartesianMonoidalCategory.toUnit_unique
        (s ≫ CartesianMonoidalCategory.toUnit A) (𝟙 _), Category.id_comp, Equiv.apply_symm_apply]
    constructor
    · rintro ⟨z, hz, f, hf⟩
      have hfc := hunique false p.1 f
        ⟨CartesianMonoidalCategory.toUnit _ ≫ (ClosedPointAction.closedPointEquiv v).symm p.1,
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (CartesianMonoidalCategory.toUnit_unique _ _)).trans
              (hconst p.1 p.2).symm)⟩
      subst hfc
      have hzp : p = z := Subtype.ext ((hzero _ _ p.1).symm.trans hf)
      exact (congrArg ConnectedComponents.mk hzp).trans hz
    · rintro ⟨z, hz, f, hf⟩
      have hfc := hunique true p.1 f
        ⟨CartesianMonoidalCategory.toUnit _ ≫ (ClosedPointAction.closedPointEquiv v).symm p.1,
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (CartesianMonoidalCategory.toUnit_unique _ _)).trans
              (hconst p.1 p.2).symm)⟩
      subst hfc
      have hzp : p = z := Subtype.ext ((hzero _ _ p.1).symm.trans hf)
      exact (congrArg ConnectedComponents.mk hzp).trans hz
  have key : ∀ (a : Option ℤ)
      (ha : match a with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some r => ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
            χ.toFun F = r),
      Nonempty (rankCutPiece v normal x₁ x₂ φ hφ B χ a ha).toScheme := by
    intro a ha
    cases a with
    | none =>
      have hU : rankCutPiece v normal x₁ x₂ φ hφ B χ none ha = ⊤ :=
        rankCutPiece_spec v normal x₁ x₂ φ hφ B χ none ha
      rw [hU]
      exact ⟨⟨Classical.arbitrary V, trivial⟩⟩
    | some r =>
      have hspec : ∀ y : closedPoints V,
          y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha ↔
            (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
              χ.toFun F < r → y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F) ∧
            (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
              r < χ.toFun F → y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F) :=
        rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some r) ha
      obtain ⟨F₀, hF₀⟩ := id ha
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe F₀
      refine ⟨⟨p.1.val, (hspec p.1).2 ⟨fun F hF hmem => ?_, fun F hF hmem => ?_⟩⟩⟩
      · have h := (hown p F).2 hmem
        subst h
        exact absurd hF (by simp [hF₀])
      · have h := (hown p F).1 hmem
        subst h
        exact absurd hF (by simp [hF₀])
  exact key _ _

end

end HodgeAtoms
