module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import Hironaka.Algebra.Proj.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a nonempty coordinate type `σ`, relative projective space over any scheme has
geometrically connected fibres. -/
@[blueprint "relative_line_geometrically_connected"]
theorem relativeLineGeometricallyConnected {σ : Type} [Nonempty σ] (T : Scheme.{u}) :
    GeometricallyConnected (ProjectiveSpace.toBase σ T) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y => ?_⟩
  -- `Proj K[σ]` is connected: it is irreducible (zero ideal is a generic point) and nonempty.
  have hPK : ConnectedSpace (Proj (MvPolynomial.homogeneousSubmodule σ K)) := by
    obtain ⟨i⟩ := (inferInstance : Nonempty σ)
    have hX : (MvPolynomial.X i : MvPolynomial σ K) ∈
        MvPolynomial.homogeneousSubmodule σ K 1 :=
      MvPolynomial.isHomogeneous_X K i
    have hirr : ¬ HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule σ K) ≤ ⊥ := by
      intro hle
      have hmem : (MvPolynomial.X i : MvPolynomial σ K) ∈
          HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ K) := by
        rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
          DirectSum.decompose_of_mem_ne _ hX (by norm_num)]
      have hbot := hle hmem
      exact (MvPolynomial.X_ne_zero (R := K) i) (by
        have h2 : (MvPolynomial.X i : MvPolynomial σ K) ∈
            (⊥ : Ideal (MvPolynomial σ K)) := hbot
        simpa only [Ideal.mem_bot] using h2)
    have hirr' : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule σ K) ≠ ⊥ :=
      fun h => hirr h.le
    have : IsIntegral (Proj (MvPolynomial.homogeneousSubmodule σ K)) :=
      AlgebraicGeometry.Proj.isIntegral_of_isDomain _ hirr'
    exact inferInstance
  -- The fibre over `Spec K` is projective space over `Spec K`.
  have hiso2 : ProjectiveSpace σ (Spec (.of K)) ≅
      Proj (MvPolynomial.homogeneousSubmodule σ K) := by
    letI : Algebra (ULift.{u} ℤ) K :=
      RingHom.toAlgebra ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom)
    let e := specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal
    have hPB' : IsPullback (AlgebraicGeometry.Proj.projToSpec σ K)
        (AlgebraicGeometry.Proj.projMap σ (ULift.{u} ℤ) K)
        (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) K)) ≫ e.hom)
        (AlgebraicGeometry.Proj.projToSpec σ (ULift.{u} ℤ) ≫ e.hom) :=
      (AlgebraicGeometry.Proj.isPullback_projMap σ (ULift.{u} ℤ) K).of_iso
        (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp) (by simp) (by simp) (by simp)
    exact (Limits.pullback.congrHom (terminalIsTerminal.hom_ext _ _)
      (terminalIsTerminal.hom_ext _ _)).trans hPB'.isoPullback.symm
  have hiso1 : Limits.pullback (ProjectiveSpace.toBase σ T) y ≅
      ProjectiveSpace σ (Spec (.of K)) :=
    (Limits.pullbackSymmetry
        (Limits.pullback.fst (Limits.terminal.from T) (Limits.terminal.from _)) y).trans
      ((Limits.pullbackRightPullbackFstIso
          (Limits.terminal.from T) (Limits.terminal.from _) y).trans
        (Limits.pullback.congrHom (terminal.comp_from y) rfl))
  exact (hiso1.trans hiso2).hom.homeomorph.connectedSpace_iff.mpr hPK

end HodgeAtoms
