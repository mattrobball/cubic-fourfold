module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_invariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The common no-limit locus `B_− ∩ B_+` lies in every rank-cut piece `B_{a_i}`:
every closed point with no orbit limit in `B` at either end has no limit in `B_{a_i}` either,
since an orbit-limit extension into `B_{a_i}` would compose with the open inclusion to an
orbit-limit extension into `B`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_common_locus"]
theorem pieceCommonLocus
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (_D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B) :
    let family := rankCutPieceFamily v normal x₁ x₂ φ hφ B _D χ
    ∀ i : Fin family.1,
    let U := family.2.2 i
    letI : Nonempty U.toScheme := rankCutPiece_nonempty v normal x₁ x₂ φ hφ B _D χ i
    letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    letI : QuasiCompact (U.ι ≫ v) := rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B _D χ i
    letI : ModObj 𝐆 (Over.mk (U.ι ≫ v)) :=
      ClosedPointAction.openAction v U
        (fun u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B _D χ i u x).mp hx)
    let locus := (OrbitLimits.construction (U.ι ≫ v)
      (rankCutPiece_normal v normal x₁ x₂ φ hφ B _D χ i)).val.2.2.2.2.2.2.1
    (∀ x : closedPoints V,
      x.val ∈ B.sourceOpen → x.val ∈ B.targetOpen →
      x.val ∈ family.2.2 i) ∧
    (∀ xU : closedPoints U.toScheme,
      let xV := ClosedPointAction.closedPointEquiv v
        ((ClosedPointAction.closedPointEquiv (U.ι ≫ v)).symm xU ≫
          (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v))
      xV.val ∈ B.sourceOpen → xV.val ∈ B.targetOpen →
        xU ∈ locus false ∧ xU ∈ locus true) := by
  intro family i U
  let _ : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  have hrepF : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false =
      {x : closedPoints V | x.val ∈ B.sourceOpen} := B.sourceOpen_represents_no_limit
  have hrepT : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 true =
      {x : closedPoints V | x.val ∈ B.targetOpen} := B.targetOpen_represents_no_limit
  have hlocus : ∀ {W : Scheme} (w : W ⟶ 𝐒) [IsIntegral W] [IsSeparated w]
      [LocallyOfFiniteType w] [QuasiCompact w]
      (normalW : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x))
      [ModObj 𝐆 (Over.mk w)] (e : Bool) (y : closedPoints W),
      y ∈ (OrbitLimits.construction w normalW).val.2.2.2.2.2.2.1 e ↔
        ¬ Nonempty ((OrbitLimits.construction w normalW).val.2.2.2.1 e y) := by
    intro W w _ _ _ _ normalW _ e y
    obtain ⟨data, hdata, -⟩ := OrbitLimits.construction w normalW
    subst hdata
    exact Iff.rfl
  have hnoA : ∀ (F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)))
      (y : closedPoints V),
      y ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false →
        y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F := by
    obtain ⟨data, hdata, -⟩ := OrbitLimits.construction v normal
    subst hdata
    rintro F y hy ⟨z, hz, f, hf⟩
    exact hy ⟨f⟩
  have hnoR : ∀ (F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)))
      (y : closedPoints V),
      y ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 true →
        y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F := by
    obtain ⟨data, hdata, -⟩ := OrbitLimits.construction v normal
    subst hdata
    rintro F y hy ⟨z, hz, f, hf⟩
    exact hy ⟨f⟩
  have key : ∀ (a : Option ℤ)
      (ha : match a with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some r => ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
            χ.toFun F = r)
      (x : closedPoints V),
      x.val ∈ B.sourceOpen → x.val ∈ B.targetOpen →
        x.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ a ha := by
    intro a ha x hxS hxT
    cases a with
    | none =>
      have hU : rankCutPiece v normal x₁ x₂ φ hφ B χ none ha = ⊤ :=
        rankCutPiece_spec v normal x₁ x₂ φ hφ B χ none ha
      rw [hU]
      trivial
    | some r =>
      have hspec : ∀ y : closedPoints V,
          y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha ↔
            (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
              χ.toFun F < r → y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F) ∧
            (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
              r < χ.toFun F → y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F) :=
        rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some r) ha
      refine (hspec x).2 ⟨fun F _ hmem => ?_, fun F _ hmem => ?_⟩
      · exact hnoR F x (by rw [hrepT]; exact hxT) hmem
      · exact hnoA F x (by rw [hrepF]; exact hxS) hmem
  have : Nonempty U.toScheme := rankCutPiece_nonempty v normal x₁ x₂ φ hφ B _D χ i
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : QuasiCompact (U.ι ≫ v) := rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B _D χ i
  let : ModObj 𝐆 (Over.mk (U.ι ≫ v)) :=
    ClosedPointAction.openAction v U
      (fun u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B _D χ i u x).mp hx)
  refine ⟨?_, ?_⟩
  · intro x hxS hxT
    obtain ⟨a, ha, -, hUeq⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B _D χ i
    have hUeq' : family.2.2 i = rankCutPiece v normal x₁ x₂ φ hφ B χ a ha := hUeq
    rw [hUeq']
    exact key a ha x hxS hxT
  · intro xU xV hxS hxT
    have hlocF : xV ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false := by
      rw [hrepF]; exact hxS
    have hlocT : xV ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 true := by
      rw [hrepT]; exact hxT
    have hnF : ¬ Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 false xV) :=
      (hlocus v normal false xV).mp hlocF
    have hnT : ¬ Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 true xV) :=
      (hlocus v normal true xV).mp hlocT
    refine ⟨(hlocus (U.ι ≫ v) (rankCutPiece_normal v normal x₁ x₂ φ hφ B _D χ i)
        false xU).mpr fun hne => ?_,
      (hlocus (U.ι ≫ v) (rankCutPiece_normal v normal x₁ x₂ φ hφ B _D χ i)
        true xU).mpr fun hne => ?_⟩
    · obtain ⟨y, ⟨f, hf⟩, -⟩ := (OrbitLimits.orbitLimit_open_iff v normal U
        (rankCutPiece_normal v normal x₁ x₂ φ hφ B _D χ i)
        (fun u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B _D χ i u x).mp hx)
        false xU).1 hne
      exact hnF ⟨f⟩
    · obtain ⟨y, ⟨f, hf⟩, -⟩ := (OrbitLimits.orbitLimit_open_iff v normal U
        (rankCutPiece_normal v normal x₁ x₂ φ hφ B _D χ i)
        (fun u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B _D χ i u x).mp hx)
        true xU).1 hne
      exact hnT ⟨f⟩

end

end HodgeAtoms
