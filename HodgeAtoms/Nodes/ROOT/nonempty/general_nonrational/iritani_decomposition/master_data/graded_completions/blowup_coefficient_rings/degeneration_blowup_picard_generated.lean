module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_blowup_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_product_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.degeneration_infinity_divisor_effective_cartier
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- Every line bundle on `W = Bl_{Z × {0}}(X × ℙ¹_K)` is, up to isomorphism, the pullback of a
line bundle from `X` tensored with powers of `O_W(X_∞)` and `O_W(D̂)`. -/
@[blueprint "degeneration_blowup_picard_generated"]
theorem degenerationBlowup_picard_generated
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (L : InvertibleSheaf (C[X,I].blowUp)) :
    ∃ (M : InvertibleSheaf X.left) (a b : ℤ),
      LineBundleClass.mk L =
        LineBundleClass.mk (X := C[X,I].blowUp) ((InvertibleSheaf.pullback C[X,I].blowUpπ).obj
          ((InvertibleSheaf.pullback (fst X Pline[S[K]]).left).obj M)) *
        LineBundleClass.mk (X := C[X,I].blowUp)
          (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I
            model g).toInvertibleSheaf.dual ^ a *
        LineBundleClass.mk (X := C[X,I].blowUp)
          g.deformationCartier.toInvertibleSheaf.dual ^ b := by
  obtain ⟨N, b, hN⟩ := degenerationBlowupPicardBlowupStep (K := K) X I r (by omega) _hcodim model g L
  obtain ⟨M, a, hM⟩ := degenerationBlowupPicardProductStep (K := K) X I model g N
  exact ⟨M, a, b, by rw [hN, hM]⟩

end HodgeAtoms.BlowupCoefficientRings
