module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.product_line_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_picard_restriction_from_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Scheme.Smooth.AdaptedCoordinates

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- Every invertible sheaf on the blowup restricts, on the complement of the
exceptional divisor, to the pullback of an invertible sheaf from `X × ℙ¹_K`. -/
@[blueprint "degeneration_blowup_picard_lift"]
theorem degenerationBlowupPicardLift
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
    (_g : degenerationGeometry X I model)
    (L : InvertibleSheaf (C[X,I].blowUp)) :
    ∃ N : InvertibleSheaf (X ⊗ Pline[S[K]]).left,
      LineBundleClass.mk
          ((InvertibleSheaf.pullback (Scheme.Opens.ι C[X,I].exceptionalDivisor.support.compl)).obj L) =
        LineBundleClass.mk
          ((InvertibleSheaf.pullback (Scheme.Opens.ι C[X,I].exceptionalDivisor.support.compl)).obj
            ((InvertibleSheaf.pullback C[X,I].blowUpπ).obj N)) := by
  obtain ⟨hIntY, hSmY, hNoethY⟩ := productLineGeometry X
  haveI := hIntY
  haveI := hNoethY
  haveI := hSmY
  haveI : ∀ x : (X ⊗ Pline[S[K]]).left,
      UniqueFactorizationMonoid ((X ⊗ Pline[S[K]]).left.presheaf.stalk x) := by
    intro x
    haveI : IsRegularLocalRing ((X ⊗ Pline[S[K]]).left.presheaf.stalk x) :=
      AlgebraicGeometry.isRegularLocalRing_stalk (X ⊗ Pline[S[K]]).hom x
    exact (HodgeAtoms.regularLocalRing_isUFD _).2
  obtain ⟨M, hM⟩ := HodgeAtoms.blowupPicardRestrictionFromBase (X ⊗ Pline[S[K]]).left C[X,I] L
  refine ⟨M, ?_⟩
  have hU : C[X,I].exceptionalDivisor.support.compl =
      C[X,I].blowUpπ ⁻¹ᵁ C[X,I].support.compl := by
    have hE : C[X,I].exceptionalDivisor = C[X,I].comap C[X,I].blowUpπ := rfl
    rw [hE]
    exact Scheme.IdealSheafData.compl_support_comap C[X,I] C[X,I].blowUpπ
  rw [hU, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.pullback_mk C[X,I].blowUpπ M]
  exact hM

end HodgeAtoms.BlowupCoefficientRings
