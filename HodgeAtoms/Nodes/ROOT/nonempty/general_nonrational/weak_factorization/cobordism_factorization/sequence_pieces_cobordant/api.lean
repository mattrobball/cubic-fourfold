module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_pieces_cobordant
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_pieces_cobordant
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_piece_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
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

/-- The pieces of a cobordant quotient sequence, listed with exactly the data a user of the
cobordisms needs: integral, quasi-compact, normal, stable opens `P j`, each carrying a
quasi-elementary relatively affine birational cobordism for the step `f j`, whose no-limit
opens are `Uo j`, `Uo (j+1)` and whose quotient maps are `q j`, `q (j+1)`. -/
theorem sequencePiecesCobordant_piece_data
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
    (m : ℕ) (Uo : Fin (m + 1) → V.Opens) (W : Fin (m + 1) → Over X₂)
    [∀ k, IsIntegral (W k).left] [∀ k, IsSeparated ((W k).hom ≫ x₂)]
    [∀ k, LocallyOfFiniteType ((W k).hom ≫ x₂)] [∀ k, QuasiCompact ((W k).hom ≫ x₂)]
    (q : ∀ k, (Uo k).toScheme ⟶ (W k).left)
    (f : ∀ j : Fin m, (W j.castSucc).left.PartialIso (W j.succ).left)
    (h : sequencePiecesCobordant v normal x₁ x₂ φ hφ B D χ m Uo W q f) :
    ∃ (P : Fin m → V.Opens) (_ : ∀ j, IsIntegral (P j).toScheme)
      (_ : ∀ j, QuasiCompact ((P j).ι ≫ v))
      (hPn : ∀ j (x : (P j).toScheme), IsIntegrallyClosed ((P j).toScheme.presheaf.stalk x))
      (hPs : ∀ j, letI := ClosedPointAction.action v
        ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ P j → (u • x).val ∈ P j),
      ∀ j : Fin m,
        letI := ClosedPointAction.openAction v (P j) (hPs j)
        ∃ (hOver : (f j).IsOver ((W j.castSucc).hom ≫ x₂) ((W j.succ).hom ≫ x₂))
          (C : BirationalCobordism ((P j).ι ≫ v) (hPn j) ((W j.castSucc).hom ≫ x₂)
            ((W j.succ).hom ≫ x₂) (f j) hOver),
          quasiElementary ((P j).ι ≫ v) (hPn j) ∧
          relativelyAffine (G := 𝐆) ((P j).ι ≫ v) ∧
          (P j).ι ''ᵁ C.sourceOpen = Uo j.castSucc ∧
          (P j).ι ''ᵁ C.targetOpen = Uo j.succ ∧
          (∃ e : C.sourceOpen.toScheme ⟶ (Uo j.castSucc).toScheme,
            e ≫ (Uo j.castSucc).ι = C.sourceOpen.ι ≫ (P j).ι ∧
              C.piMinus.left ≫ C.kappa1.hom = e ≫ q j.castSucc) ∧
          (∃ e : C.targetOpen.toScheme ⟶ (Uo j.succ).toScheme,
            e ≫ (Uo j.succ).ι = C.targetOpen.ι ≫ (P j).ι ∧
              C.piPlus.left ≫ C.kappa2.hom = e ≫ q j.succ) ∧
          B.sourceOpen ⊓ B.targetOpen ≤ Uo j.castSucc ⊓ Uo j.succ ∧
          (f j).IsOver (W j.castSucc).hom (W j.succ).hom := by
  unfold sequencePiecesCobordant at h
  obtain ⟨hcard, hall⟩ := h
  let family := rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ
  have hne : ∀ j : Fin m, IsIntegral (family.2.2 (Fin.cast hcard j)).toScheme := by
    intro j
    haveI : Nonempty (family.2.2 (Fin.cast hcard j)).toScheme :=
      rankCutPiece_nonempty v normal x₁ x₂ φ hφ B D χ (Fin.cast hcard j)
    exact isIntegral_of_isOpenImmersion (family.2.2 (Fin.cast hcard j)).ι
  have hqc : ∀ j : Fin m, QuasiCompact ((family.2.2 (Fin.cast hcard j)).ι ≫ v) := fun j =>
    rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B D χ (Fin.cast hcard j)
  refine ⟨fun j => family.2.2 (Fin.cast hcard j), hne, hqc,
    fun j => rankCutPiece_normal v normal x₁ x₂ φ hφ B D χ (Fin.cast hcard j),
    fun j u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B D χ (Fin.cast hcard j) u x).mp hx,
    fun j => ?_⟩
  have hj := hall j
  unfold sequencePieceCobordism at hj
  obtain ⟨hle, hQE, hRA, hfOver, _, _, _, _, _, _, _, _, hOver, C, eM, eP, h1, h2, h3, h4⟩ := hj
  have himage : ∀ (A P : V.Opens) (O : P.toScheme.Opens) (e : O.toScheme ≅ A.toScheme),
      e.hom ≫ A.ι = O.ι ≫ P.ι → P.ι ''ᵁ O = A := by
    intro A P O e he
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h := congrArg (fun k : O.toScheme ⟶ V => k.base ⟨y, hy⟩) he
      change (e.hom ⟨y, hy⟩).val = P.ι y at h
      change P.ι y ∈ A
      rw [← h]
      exact (e.hom ⟨y, hy⟩).property
    · intro hx
      have h := congrArg (fun k : O.toScheme ⟶ V => k.base (e.inv ⟨x, hx⟩)) he
      change (e.hom (e.inv ⟨x, hx⟩)).val = P.ι (e.inv ⟨x, hx⟩).val at h
      have hinv : e.hom (e.inv ⟨x, hx⟩) = ⟨x, hx⟩ :=
        congrArg (fun k : A.toScheme ⟶ A.toScheme => k.base ⟨x, hx⟩) e.inv_hom_id
      rw [hinv] at h
      exact ⟨(e.inv ⟨x, hx⟩).val, (e.inv ⟨x, hx⟩).property, h.symm⟩
  exact ⟨hOver, C, hQE, hRA, himage _ _ _ eM h1, himage _ _ _ eP h2, ⟨eM.hom, h1, h3⟩,
    ⟨eP.hom, h2, h4⟩, hle, hfOver⟩

end

end HodgeAtoms
