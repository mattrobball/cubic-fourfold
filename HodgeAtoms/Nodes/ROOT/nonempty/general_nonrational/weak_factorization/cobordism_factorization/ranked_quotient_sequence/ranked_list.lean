module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility
import HodgeAtoms.Nodes.Concepts.CollapsibilityRanking.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.empty_fixed_locus_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.chamber_data_exists

public section

open AlgebraicGeometry CategoryTheory

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

namespace HodgeAtoms

/-- The ranked list needed by the chamber coordinate data and the quotient sequence:
doubling the character-weight ranking gives a strict ranking `χ` whose value at the
component of a scheme-theoretic fixed point `z` is twice its character weight, and the
rank-cut family of `χ` has a strictly increasing list of integer ranks `a` (constant
when there is no fixed point), listing exactly the values `2 * weight z`, with one
piece when the fixed locus is empty. -/
theorem cobordismFactorization_rankedList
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
    let rep : ∃ (F : Over S) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over S) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor G (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    let Z : Over S := schemeFixedLocus G (Over.mk v) rep
    letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
    let e := fixedComponentEquiv v rep
    ∃ χ : collapsibilityRanking v normal x₁ x₂ φ hφ B,
      (∀ z : Z.left, χ.toFun (e (ConnectedComponents.mk z)) =
        2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z) ∧
      ∃ a : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 → ℤ,
        1 ≤ (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 ∧
        StrictMono a ∧
        (∀ (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1) (r : ℤ),
          (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 j = some r → r = a j) ∧
        (Nonempty Z.left → Set.range a =
          Set.range (fun z : Z.left =>
            2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z)) ∧
        (IsEmpty Z.left → (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 = 1) := by
  intro rep Z e
  let : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
  obtain ⟨χ₀, hχ₀⟩ := rankingWeightCompatibility v normal x₁ x₂ φ hφ B D
  have hf2 : ∀ {a b : ConnectedComponents ↥(MulAction.fixedPoints ℂˣ (closedPoints V))},
      (let (_, _, _, _, _, _, _, _, _, _, prec) :=
        (OrbitLimits.construction v normal).val; prec a b) →
        2 * χ₀.toFun a < 2 * χ₀.toFun b := by
    intro a b hab
    have hlt : χ₀.toFun a < χ₀.toFun b := χ₀.map_rel hab
    omega
  obtain ⟨χ, hχfun⟩ := collapsibilityRanking_exists v normal x₁ x₂ φ hφ B
    (fun F => 2 * χ₀.toFun F) hf2
    (fun r => by
      have h1 : ∀ k : ℤ, r < 2 * k ↔ r / 2 < k := fun k => by omega
      simp only [h1]
      exact χ₀.isClosed_attracting (r / 2))
    (fun r => by
      have h1 : ∀ k : ℤ, 2 * k < r ↔ k < (r + 1) / 2 := fun k => by omega
      simp only [h1]
      exact χ₀.isClosed_repelling ((r + 1) / 2))
  have hform : ∀ z : Z.left, χ.toFun (e (ConnectedComponents.mk z)) =
      2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z := by
    intro z
    rw [hχfun]
    exact congrArg (2 * ·) (hχ₀ z)
  set family := rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ with hfam
  have hZempty_of : ¬ Nonempty ↥(MulAction.fixedPoints ℂˣ (closedPoints V)) →
      IsEmpty Z.left := by
    intro hne
    exact ⟨fun z => hne ⟨(ConnectedComponents.surjective_coe
      (e (ConnectedComponents.mk z))).choose⟩⟩
  have hclosed_ofZ : Nonempty Z.left →
      Nonempty ↥(MulAction.fixedPoints ℂˣ (closedPoints V)) := by
    intro hZ
    obtain ⟨z⟩ := hZ
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (e (ConnectedComponents.mk z))
    exact ⟨y⟩
  have hfam1 : IsEmpty Z.left → family.1 = 1 := by
    intro hE
    have h1 : (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 = 1 :=
      (emptyFixedLocusPiece v normal x₁ x₂ φ hφ B D χ rep hE).1
    rwa [← hfam] at h1
  have hrange : Nonempty Z.left →
      Set.range (fun j : Fin family.1 => (family.2.1 j).getD 0) =
        Set.range (fun z : Z.left =>
          2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z) := by
    intro hZ
    have hclosed := hclosed_ofZ hZ
    ext r
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨o, ho, h_eq, -⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B D χ j
      have h_eq' : family.2.1 j = o := h_eq
      cases o with
      | none =>
        have hempty : MulAction.fixedPoints ℂˣ (closedPoints V) = ∅ := ho
        obtain ⟨y⟩ := hclosed
        have hy : y.val ∈ (∅ : Set (closedPoints V)) := by
          rw [← hempty]; exact y.2
        exact absurd hy (Set.notMem_empty _)
      | some s =>
        obtain ⟨F, hF⟩ : ∃ F : ConnectedComponents
            ↥(MulAction.fixedPoints ℂˣ (closedPoints V)), χ.toFun F = s := ho
        have haj : (family.2.1 j).getD 0 = s := by rw [h_eq', Option.getD_some]
        obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (e.symm F)
        have heF : e (ConnectedComponents.mk z) = F := by
          rw [hz]; exact e.apply_symm_apply F
        refine ⟨z, ?_⟩
        show 2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z =
          (family.2.1 j).getD 0
        rw [haj, ← hF, ← heF]
        exact (hform z).symm
    · rintro ⟨z, rfl⟩
      obtain ⟨k, hk, -⟩ := rankCutPieceFamily_index v normal x₁ x₂ φ hφ B D χ
        (χ.toFun (e (ConnectedComponents.mk z))) ⟨e (ConnectedComponents.mk z), rfl⟩
      have hk' : family.2.1 k = some (χ.toFun (e (ConnectedComponents.mk z))) := hk
      refine ⟨k, ?_⟩
      show (family.2.1 k).getD 0 = _
      rw [hk']
      exact hform z
  have hadj : ∀ (i : Fin family.1) (h : i.val + 1 < family.1),
      (family.2.1 i).getD 0 < (family.2.1 ⟨i.val + 1, h⟩).getD 0 := by
    intro i h
    obtain ⟨r, s, hr, hs, hrs, -⟩ :=
      rankCutPieceFamily_adjacent v normal x₁ x₂ φ hφ B D χ i h
    have hr' : family.2.1 i = some r := hr
    have hs' : family.2.1 ⟨i.val + 1, h⟩ = some s := hs
    rw [hr', hs']
    exact hrs
  have hmono_of_succ : ∀ {n : ℕ} (f : Fin n → ℤ),
      (∀ (i : Fin n) (h : i.val + 1 < n), f i < f ⟨i.val + 1, h⟩) → StrictMono f := by
    intro n
    cases n with
    | zero =>
      intro f _ i _ _
      exact (Nat.not_lt_zero _ i.isLt).elim
    | succ n =>
      intro f hf
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      exact hf i.castSucc (by
        have hi : i.val < n := i.isLt
        show i.val + 1 < n + 1
        omega)
  have hmono : StrictMono (fun j : Fin family.1 => (family.2.1 j).getD 0) :=
    hmono_of_succ _ hadj
  have hone : 1 ≤ family.1 := by
    by_cases hclosed : Nonempty ↥(MulAction.fixedPoints ℂˣ (closedPoints V))
    · obtain ⟨y⟩ := hclosed
      obtain ⟨k, -, -⟩ := rankCutPieceFamily_index v normal x₁ x₂ φ hφ B D χ
        (χ.toFun (ConnectedComponents.mk y)) ⟨ConnectedComponents.mk y, rfl⟩
      have hk : k.val < family.1 := k.isLt
      omega
    · have hm1 : family.1 = 1 := hfam1 (hZempty_of hclosed)
      omega
  refine ⟨χ, hform, fun j => (family.2.1 j).getD 0, hone, hmono, ?_, hrange, ?_⟩
  · intro j r hj
    show r = (family.2.1 j).getD 0
    rw [hj, Option.getD_some]
  · intro hE
    exact hfam1 hE

/-- The ranked list of walls together with relative GIT chamber coordinate data for it: the
walls are strictly increasing even integers, one for each piece of the rank-cut family. -/
theorem exists_rankedChamberData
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
    let rep : ∃ (F : Over S) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over S) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor G (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    let Z : Over S := schemeFixedLocus G (Over.mk v) rep
    letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
    let e := fixedComponentEquiv v rep
    ∃ χ : collapsibilityRanking v normal x₁ x₂ φ hφ B,
      (∀ z : Z.left, χ.toFun (e (ConnectedComponents.mk z)) =
        2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z) ∧
      ∃ a : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 → ℤ,
        1 ≤ (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 ∧
        StrictMono a ∧
        (∀ (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1) (r : ℤ),
          (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 j = some r → r = a j) ∧
        (Nonempty Z.left → Set.range a =
          Set.range (fun z : Z.left =>
            2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z)) ∧
        (IsEmpty Z.left → (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 = 1) ∧
        Nonempty (RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D
          (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 a) := by
  intro rep Z e
  let : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
  obtain ⟨χ, hform, a, hone, hmono, hsome, hrange, hfam1⟩ :=
    cobordismFactorization_rankedList v normal x₁ x₂ φ hφ B D
  refine ⟨χ, hform, ?_⟩
  have hfin : ∃ a : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 → ℤ,
      StrictMono a ∧
      (∀ (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1) (r : ℤ),
        (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 j = some r → r = a j) ∧
      (Nonempty Z.left → Set.range a =
        Set.range (fun z : Z.left =>
          2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z)) ∧
      ∀ j, ∃ k : ℤ, a j = 2 * k := by
    by_cases hZ : Nonempty Z.left
    · refine ⟨a, hmono, hsome, hrange, fun j => ?_⟩
      obtain ⟨z, hz⟩ := (hrange hZ).le (Set.mem_range_self j)
      exact ⟨_, hz.symm⟩
    · have hE : IsEmpty Z.left := not_nonempty_iff.mp hZ
      have h1 := hfam1 hE
      have : Subsingleton (Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1) := by
        rw [h1]
        infer_instance
      refine ⟨fun _ => 0, Subsingleton.strictMono _, fun j r hj => ?_,
        fun h => absurd h hZ, fun _ => ⟨0, by simp⟩⟩
      obtain ⟨o, ho, h_eq, -⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B D χ j
      have ho' : o = some r := h_eq.symm.trans hj
      subst ho'
      obtain ⟨F, -⟩ : ∃ F : ConnectedComponents
          ↥(MulAction.fixedPoints ℂˣ (closedPoints V)), χ.toFun F = r := ho
      obtain ⟨z, -⟩ := ConnectedComponents.surjective_coe (e.symm F)
      exact (hE.false z).elim
  obtain ⟨b, hb, hbsome, hbrange, hbeven⟩ := hfin
  refine ⟨b, hone, hb, hbsome, hbrange, hfam1, ?_⟩
  refine nonempty_relativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D _ b hone hb hbeven
    (fun i j hij => ?_) hbrange hfam1
  have h1 := hb hij
  obtain ⟨k, hk⟩ := hbeven i
  obtain ⟨l, hl⟩ := hbeven j
  omega

end HodgeAtoms
