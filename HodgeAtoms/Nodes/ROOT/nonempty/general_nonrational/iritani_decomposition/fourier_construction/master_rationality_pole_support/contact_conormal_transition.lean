module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_commutes
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_conormal_transition.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.Modules HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms

universe u

open Stacks.Immersion Stacks.ClosedImmersion Stacks.ConormalSequenceRight HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- The conormal comparison at a marked section intertwines the changes of
marking ideal on a common open with the maps on relative differentials. -/
theorem contact_conormal_transition {E : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily E n) (j : Fin n)
    (Ω : P.total.Opens) (s : E ⟶ Ω.toScheme) (hs : s ≫ Ω.ι = P.marking j) :
    let J := (P.marking j).ker.comap Ω.ι
    ∃ d : (pullback s).obj J.sheaf ≅ gwMarkedSectionCotangentLine P.toBase (P.marking j),
    ∀ (U : Scheme.{u}) (R : PointedPrestableFamily U n)
      (a b : U ⟶ E) (φ ψ : R.total ⟶ P.total)
      (hφ : IsPullback φ R.toBase P.toBase a) (hψ : IsPullback ψ R.toBase P.toBase b)
      (eφ : R.marking j ≫ φ = a ≫ P.marking j) (eψ : R.marking j ≫ ψ = b ≫ P.marking j)
      (W : R.total.Opens) (t : U ⟶ W.toScheme) (p q : W.toScheme ⟶ Ω.toScheme),
      t ≫ W.ι = R.marking j → p ≫ Ω.ι = W.ι ≫ φ → q ≫ Ω.ι = W.ι ≫ ψ →
      ∀ (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s)
        (l : (pullback p).obj J.sheaf ≅ (pullback q).obj J.sheaf),
        l.hom ≫ (pullback q).map J.sheafι ≫ (pullbackObjUnitIso q).hom =
          (pullback p).map J.sheafι ≫ (pullbackObjUnitIso p).hom →
        (pullback a).map d.hom ≫ schemeSectionCotangentPullback P.toBase (P.marking j)
            R.toBase (R.marking j) a φ a hφ.w eφ =
          (contactAlongMark s t ha hb l).hom ≫ (pullback b).map d.hom ≫
            schemeSectionCotangentPullback P.toBase (P.marking j)
              R.toBase (R.marking j) b ψ b hψ.w eψ := by
  intro J
  haveI : IsClosedImmersion (s ≫ Ω.ι) := hs.symm ▸ inferInstanceAs (IsClosedImmersion (P.marking j))
  haveI : IsClosedImmersion s := IsClosedImmersion.of_comp s Ω.ι
  have hJ : J = s.ker := by
    unfold J
    rw [← hs]
    exact Stacks.Hilbert.comap_ker_comp_of_isOpenImmersion s Ω.ι
  have hbridge : ∃ e : J.sheaf ≅ idealSheaf s.toLRSHom.toShHom,
      e.hom ≫ idealSheafι s.toLRSHom.toShHom = J.sheafι := by
    rw [hJ]
    exact contact_ideal_bridge s
  refine hbridge.elim fun e he => ?_
  haveI : IsIso (conormalDifferential (P.marking j) P.toBase) :=
    Stacks.ConormalSequenceSplit.isIso_conormalDifferential_of_section _ _ (P.marking_comp_toBase j)
  let x := (pullback s).mapIso e ≪≫ conormalSheafSelfIso s
  let y := (Stacks.Chow.immersionConormalSheafFactorIso Ω s hs).symm ≪≫
    ((Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge (P.marking j)).symm ≪≫
      asIso (conormalDifferential (P.marking j) P.toBase)) ≪≫
    (pullback (P.marking j)).mapIso (gwCotangentΩIsoRelativeDifferentials P.toBase).symm ≪≫
    eqToIso (gwMarkedSectionCotangentLine_eq_pullback P.toBase (P.marking j)).symm
  refine ⟨x ≪≫ y, ?_⟩
  intro U R a b φ ψ hφ hψ eφ eψ W t p q ht hp hq ha hb l hl
  haveI : IsClosedImmersion (t ≫ W.ι) := ht.symm ▸ inferInstanceAs (IsClosedImmersion (R.marking j))
  haveI : IsClosedImmersion t := IsClosedImmersion.of_comp t W.ι
  have h := contact_ideal_transition s t J e he ha hb l hl
  have m := contact_conormal_open P R j Ω s hs W t ht a φ hφ eφ p hp ha
  have k := contact_conormal_open P R j Ω s hs W t ht b ψ hψ eψ q hq hb
  exact contact_two_squares (pullback a) (pullback b) x y _
    (contactAlongMark s t ha hb l)
    (immersionConormalSheafMap t s a p (toShHom_square ha))
    (immersionConormalSheafMap t s b q (toShHom_square hb))
    (schemeSectionCotangentPullback P.toBase (P.marking j) R.toBase (R.marking j) a φ a hφ.w eφ)
    (schemeSectionCotangentPullback P.toBase (P.marking j) R.toBase (R.marking j) b ψ b hψ.w eψ)
    h m k

end HodgeAtoms
