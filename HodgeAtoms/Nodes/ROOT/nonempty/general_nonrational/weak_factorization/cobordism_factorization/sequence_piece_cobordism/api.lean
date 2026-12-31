module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_piece_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_pieces_cobordant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_piece_cobordism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_pieces_cobordant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_quasi_compact

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- A birational cobordism on the piece `P` with the prescribed no-limit opens and quotient maps
shows that the piece realizes the step. -/
theorem sequencePieceCobordism_intro
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (i : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1)
    (P : V.Opens) (hPi : P = (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.2 i)
    [IsIntegral P.toScheme] [QuasiCompact (P.ι ≫ v)]
    (hPn : ∀ x : P.toScheme, IsIntegrallyClosed (P.toScheme.presheaf.stalk x))
    (hPs : letI := ClosedPointAction.action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ P → (u • x).val ∈ P)
    (Um Up : V.Opens) {Wm Wp : Scheme.{0}} (sm : Wm ⟶ X₂) (sp : Wp ⟶ X₂)
    (qm : Um.toScheme ⟶ Wm) (qp : Up.toScheme ⟶ Wp) (f : Wm.PartialIso Wp)
    [IsIntegral Wm] [IsSeparated (sm ≫ x₂)] [LocallyOfFiniteType (sm ≫ x₂)]
    [QuasiCompact (sm ≫ x₂)]
    [IsIntegral Wp] [IsSeparated (sp ≫ x₂)] [LocallyOfFiniteType (sp ≫ x₂)]
    [QuasiCompact (sp ≫ x₂)]
    (hle : B.sourceOpen ⊓ B.targetOpen ≤ Um ⊓ Up) (hf : f.IsOver sm sp)
    (hOver : f.IsOver (sm ≫ x₂) (sp ≫ x₂)) :
    letI := ClosedPointAction.openAction v P hPs
    quasiElementary (P.ι ≫ v) hPn → relativelyAffine (G := 𝐆) (P.ι ≫ v) →
    ∀ (C : BirationalCobordism (P.ι ≫ v) hPn (sm ≫ x₂) (sp ≫ x₂) f hOver)
      (eM : C.sourceOpen.toScheme ≅ Um.toScheme) (eP : C.targetOpen.toScheme ≅ Up.toScheme),
      eM.hom ≫ Um.ι = C.sourceOpen.ι ≫ P.ι → eP.hom ≫ Up.ι = C.targetOpen.ι ≫ P.ι →
      C.piMinus.left ≫ C.kappa1.hom = eM.hom ≫ qm → C.piPlus.left ≫ C.kappa2.hom = eP.hom ≫ qp →
      sequencePieceCobordism v normal x₁ x₂ φ hφ B D χ i Um Up sm sp qm qp f := by
  subst hPi
  intro hQE hRA C eM eP h1 h2 h3 h4
  unfold sequencePieceCobordism
  exact ⟨hle, hQE, hRA, hf, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hOver, C, eM, eP,
    h1, h2, h3, h4⟩

/-- A cobordism on every piece of the ranked list shows that the pieces are cobordant. -/
theorem sequencePiecesCobordant_intro
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (Uo : Fin ((rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 + 1) → V.Opens)
    (W : Fin ((rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 + 1) → Over X₂)
    (q : ∀ k, (Uo k).toScheme ⟶ (W k).left)
    (f : ∀ j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1,
      (W j.castSucc).left.PartialIso (W j.succ).left)
    (h : ∀ j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1,
      sequencePieceCobordism v normal x₁ x₂ φ hφ B D χ j
        (Uo j.castSucc) (Uo j.succ) (W j.castSucc).hom (W j.succ).hom
        (q j.castSucc) (q j.succ) (f j)) :
    sequencePiecesCobordant v normal x₁ x₂ φ hφ B D χ
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 Uo W q f := by
  unfold sequencePiecesCobordant
  exact ⟨rfl, h⟩

end

end HodgeAtoms
