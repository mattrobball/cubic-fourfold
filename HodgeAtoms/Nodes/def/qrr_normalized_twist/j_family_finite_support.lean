module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.qrrAdmissibleCompletion
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.finite_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

variable (F : SmoothProjectiveComplexVariety)

/-- At an admissible input only finitely many J-function terms are nonzero at each stage:
arity, curve class and psi powers are bounded, and the homology classes of a numerical
class are finite. -/
theorem jFamily_finite_support (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : variableLoop F 𝒜 pos degx)
    (ht : t ∈ (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    ∀ n, (JIndex (effectiveNumericalCurveClasses F.over.hom) I ∩
      Function.support (fun a => jTerm (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (fun m d a k => (qrrTwistedCorrelator F W hW V m k).2 d a) φ deg (dualVectors F φ)
        (twistCohomologyClass F hW V (-1)).natDegree
        (fun j => (twistCohomologyClass F hW V (-1)).coeff j) n (t.1 n) a)).Finite := by
  intro n
  obtain ⟨hω0, hfin⟩ := ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜
  refine Set.Finite.subset (jTerm_finite_support (novikovDegree F) degx pos
    (fun d e => map_add _ d e) hω0 _ φ deg (dualVectors F φ) _ _ t.1
    ((mem_loopDegree_iff (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
      degx pos (cohomologyPart F) 2 t.1).mp ht.2.1).1 ht.2.2 n (hfin ((n : ℝ) + 1))
    (fun m d => ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
      (Stack.gwVirtualDimension F m β).toNat) fun m d a k h => ?_) Set.inter_subset_right
  refine (qrrTwistedCorrelator_snd_apply_eq_sum F hW V m d a k).trans
    (Finset.sum_eq_zero fun β hβ => ?_)
  refine qrrTwistedCorrelator_fst_eq_zero_of_lt_sum F hW V m k β a ?_
  have h1 := Finset.single_le_sum (f := fun β => (Stack.gwVirtualDimension F m β).toNat)
    (fun _ _ => Nat.zero_le _) hβ
  have h2 : ((∑ i, k i : ℕ) : ℤ) = ∑ i, (k i : ℤ) := Nat.cast_sum _ _
  have h3 := h1.trans_lt h
  omega

end HodgeAtoms.QRR
