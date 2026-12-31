module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.SimpleRing.Basic

public section
namespace HodgeAtoms

open scoped TensorProduct
local notation "Sc" => HomogeneousParameterLocalization ℂ

/-- Localized scalar identities can be tested on the Borel loops of a point. -/
theorem localizedBorelLoop_point_injective :
    Function.Injective (algebraMap Sc (LocalizedBorelLoopCohomology PUnit.{1} ℂ)) := by
  have ht : ∀ (t : ℂˣ) (x : PUnit.{1}), t • x = x := fun _ _ => Subsingleton.elim _ _
  letI : Nontrivial (BorelCohomologyRing PUnit.{1} ℂ) :=
    borelLambda_aeval_punit_injective.nontrivial
  have hC : Function.Injective (algebraMap ℂ (OrdinaryCohomologyRing PUnit.{1} ℂ)) := by
    intro x y h
    apply (algebraMap ℂ (BorelCohomologyRing PUnit.{1} ℂ)).injective
    rw [← (ordinaryToBorelCohomology PUnit.{1} ht).commutes x,
      ← (ordinaryToBorelCohomology PUnit.{1} ht).commutes y, h]
  let inc : Sc →ₐ[Sc] Sc ⊗[ℂ] OrdinaryCohomologyRing PUnit.{1} ℂ :=
    Algebra.TensorProduct.includeLeft
  have hi : Function.Injective inc := Algebra.TensorProduct.includeLeft_injective hC
  let φ := trivialActionLocalizedHom PUnit.{1} ht
  have hφ : Function.Injective φ := (trivialActionLocalizedHom_bijective PUnit.{1} ht).1
  have he (x : Sc) : φ (inc x) = algebraMap Sc (LocalizedBorelLoopCohomology PUnit.{1} ℂ) x :=
    (φ.comp inc).commutes x
  intro x y h
  exact hi (hφ ((he x).trans (h.trans (he y).symm)))

end HodgeAtoms
