module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_exceptional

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

/-- On the blowup of `X × ℙ¹_K` along `Z × {0}`, the pullbacks of line bundles
from `X × ℙ¹_K` and the dual of the exceptional ideal generate the Picard group. -/
@[blueprint "degeneration_blowup_picard_blowup_step"]
theorem degenerationBlowupPicardBlowupStep
    {K : Type} [Field K]
    (X : Over S[K]) [IsIntegral X.left] [Smooth X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (I : X.left.IdealSheafData)
    [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 1 ≤ r)
    (_hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (L : InvertibleSheaf (C[X,I].blowUp)) :
    ∃ (N : InvertibleSheaf (X ⊗ Pline[S[K]]).left) (b : ℤ),
      LineBundleClass.mk L =
        LineBundleClass.mk ((InvertibleSheaf.pullback C[X,I].blowUpπ).obj N) *
        LineBundleClass.mk (X := C[X,I].blowUp)
          g.deformationCartier.toInvertibleSheaf.dual ^ b := by
  obtain ⟨N, hN⟩ := degenerationBlowupPicardLift X I r _hr _hcodim model g L
  obtain ⟨b, hb⟩ := degenerationBlowupPicardExceptional X I r _hr _hcodim model g L N hN
  exact ⟨N, b, hb⟩

end HodgeAtoms.BlowupCoefficientRings
