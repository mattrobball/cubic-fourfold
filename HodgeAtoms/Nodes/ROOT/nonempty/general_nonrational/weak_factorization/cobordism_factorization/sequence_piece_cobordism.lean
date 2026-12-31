module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Over an algebraically closed field `K`, the rank-cut piece `P` number `i`, with its restricted
action, realizes the step `f : Wm ⇢ Wp` with quotient maps `qm : Um → Wm` and `qp : Up → Wp`:
both `Um` and `Up` contain `B₋ ∩ B₊`, `P` is quasi-elementary with relatively affine action, and
`P` is a birational cobordism for `f` whose no-limit opens are `Um`, `Up` and whose quotient maps
are `qm`, `qp`. Schemes are in universe 0, as in the cobordism providers. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_piece_cobordism"]
def sequencePieceCobordism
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
    (Um Up : V.Opens) {Wm Wp : Scheme.{0}} (sm : Wm ⟶ X₂) (sp : Wp ⟶ X₂)
    (qm : Um.toScheme ⟶ Wm) (qp : Up.toScheme ⟶ Wp) (f : Wm.PartialIso Wp) : Prop :=
  let P := (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.2 i
  letI : Nonempty P.toScheme := rankCutPiece_nonempty v normal x₁ x₂ φ hφ B D χ i
  letI : IsIntegral P.toScheme := isIntegral_of_isOpenImmersion P.ι
  letI : QuasiCompact (P.ι ≫ v) := private_decl% (rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B D χ i)
  letI : ModObj 𝐆 (Over.mk (P.ι ≫ v)) :=
    ClosedPointAction.openAction v P
      (fun u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B D χ i u x).mp hx)
  let hP := private_decl% (rankCutPiece_normal v normal x₁ x₂ φ hφ B D χ i)
  let wm : Wm ⟶ 𝐒 := sm ≫ x₂
  let wp : Wp ⟶ 𝐒 := sp ≫ x₂
  B.sourceOpen ⊓ B.targetOpen ≤ Um ⊓ Up ∧
  quasiElementary (P.ι ≫ v) hP ∧
  relativelyAffine (G := 𝐆) (P.ι ≫ v) ∧
  f.IsOver sm sp ∧
  ∃ (_ : IsIntegral Wm) (_ : IsSeparated wm) (_ : LocallyOfFiniteType wm) (_ : QuasiCompact wm)
    (_ : IsIntegral Wp) (_ : IsSeparated wp) (_ : LocallyOfFiniteType wp) (_ : QuasiCompact wp)
    (hOver : f.IsOver wm wp)
    (C : BirationalCobordism (P.ι ≫ v) hP wm wp f hOver)
    (eM : C.sourceOpen.toScheme ≅ Um.toScheme)
    (eP : C.targetOpen.toScheme ≅ Up.toScheme),
    eM.hom ≫ Um.ι = C.sourceOpen.ι ≫ P.ι ∧
    eP.hom ≫ Up.ι = C.targetOpen.ι ≫ P.ι ∧
    C.piMinus.left ≫ C.kappa1.hom = eM.hom ≫ qm ∧
    C.piPlus.left ≫ C.kappa2.hom = eP.hom ≫ qp

end

end HodgeAtoms
