module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.degeneration_infinity_divisor_effective_cartier
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_product_generic_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_product_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_product_infinity_pullback

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The projective-bundle Picard formula gives the two factors of every line bundle on
`X × ℙ¹_K`. On `W`, the pullback of the hyperplane generator is `O_W(X_∞)` because
the blowup center is disjoint from `X × {∞}`. -/
@[blueprint "degeneration_blowup_picard_product_step"]
theorem degenerationBlowupPicardProductStep
    {K : Type} [Field K]
    (X : Over S[K]) [IsIntegral X.left] [Smooth X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (I : X.left.IdealSheafData)
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (N : InvertibleSheaf (X ⊗ Pline[S[K]]).left) :
    ∃ (M : InvertibleSheaf X.left) (a : ℤ),
      LineBundleClass.mk ((InvertibleSheaf.pullback C[X,I].blowUpπ).obj N) =
        LineBundleClass.mk (X := C[X,I].blowUp) ((InvertibleSheaf.pullback C[X,I].blowUpπ).obj
          ((InvertibleSheaf.pullback (fst X Pline[S[K]]).left).obj M)) *
        LineBundleClass.mk (X := C[X,I].blowUp)
          (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I
            model g).toInvertibleSheaf.dual ^ a := by
  obtain ⟨hD, a, hNfib⟩ := degenerationBlowupPicardProductGenericFibre X I model g N
  have hxgen : LineBundleClass.pullback
      (pullback.fst (fst X Pline[S[K]]).left
        (X.left.fromSpecStalk (genericPoint ↥X.left)))
      (LineBundleClass.mk N *
        (LineBundleClass.mk hD.toInvertibleSheaf.dual ^ a)⁻¹) = 1 := by
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_zpow, hNfib]
    simp
  obtain ⟨M, hM⟩ := degenerationBlowupPicardProductDescent X
    (LineBundleClass.mk N *
      (LineBundleClass.mk hD.toInvertibleSheaf.dual ^ a)⁻¹) hxgen
  have hN' : LineBundleClass.mk N =
      LineBundleClass.pullback (fst X Pline[S[K]]).left (LineBundleClass.mk M) *
        LineBundleClass.mk hD.toInvertibleSheaf.dual ^ a := by
    calc
      LineBundleClass.mk N =
          (LineBundleClass.mk N *
              (LineBundleClass.mk hD.toInvertibleSheaf.dual ^ a)⁻¹) *
            LineBundleClass.mk hD.toInvertibleSheaf.dual ^ a := by
            rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = LineBundleClass.pullback (fst X Pline[S[K]]).left (LineBundleClass.mk M) *
            LineBundleClass.mk hD.toInvertibleSheaf.dual ^ a := by rw [hM]
  have hpull : LineBundleClass.pullback (C[X,I].blowUpπ) (LineBundleClass.mk N) =
      LineBundleClass.pullback (C[X,I].blowUpπ)
          (LineBundleClass.pullback (fst X Pline[S[K]]).left (LineBundleClass.mk M)) *
        (LineBundleClass.mk
          (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I
            model g).toInvertibleSheaf.dual) ^ a := by
    rw [hN', LineBundleClass.pullback_mul, LineBundleClass.pullback_zpow]
    congr 1
    rw [degenerationBlowupPicardProductInfinityPullback X I model g hD]
  refine ⟨M, a, ?_⟩
  simpa [LineBundleClass.pullback_mk] using hpull

end HodgeAtoms.BlowupCoefficientRings
