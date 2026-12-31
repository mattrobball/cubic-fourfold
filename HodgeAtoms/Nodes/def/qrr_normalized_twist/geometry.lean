module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.DirectSum.Internal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
import Hironaka.AnalyticSpace.KSpace
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Data.Finsupp.Interval
import Mathlib.Topology.MetricSpace.Ultra.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)




theorem isConstantRank_unique (V : FiniteLocallyFreeSheaf F.scheme) {r s : ℕ}
    (hr : FiniteLocallyFreeSheaf.isConstantRank F.scheme r V)
    (hs : FiniteLocallyFreeSheaf.isConstantRank F.scheme s V) : r = s := by
  have x : F.scheme := Classical.arbitrary _
  rw [FiniteLocallyFreeSheaf.isConstantRank_iff] at hr hs
  exact_mod_cast (hr x).symm.trans (hs x)



theorem complexBettiToTauCeti_symm_of (r : ℕ)
    (x : (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) r) :
    (complexBettiToTauCeti (TopCat.of (ComplexPoint F.over))).symm
      (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) r x) =
      DirectSum.of (fun n : ℕ => (Singular.Cohomology ℂ (TopCat.of (ComplexPoint F.over)) n : Type))
        r (complexBettiCompare (TopCat.of (ComplexPoint F.over)) r x) := by
  rw [LinearEquiv.symm_apply_eq]
  unfold complexBettiToTauCeti
  refine Eq.trans ?_ (DirectSum.lmap_of (fun r =>
    (complexBettiCompare (TopCat.of (ComplexPoint F.over)) r).symm.toLinearMap) r _).symm
  simp

theorem tauCetiPoincarePairing_eq_canonical (a b : CohomologyRing F) :
    tauCetiPoincarePairing (TopologicalSpace.dim F.over.left) F.over a b =
      (canonicalPoincarePairing F).1
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint F.over))).symm a)
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint F.over))).symm b) := by
  let κ := (complexBettiToTauCeti (TopCat.of (ComplexPoint F.over))).symm
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add a a' ha ha' =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, ha']
  | of p a =>
    induction b using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add b b' hb hb' => rw [map_add, map_add, map_add, hb, hb']
    | of q b =>
      have h := (poincare_pairing (TopologicalSpace.dim F.over.left) F.over).choose_spec.1 p q
        (complexBettiCompare (TopCat.of (ComplexPoint F.over)) p a)
        (complexBettiCompare (TopCat.of (ComplexPoint F.over)) q b)
      rw [complexBettiToTauCeti_symm_of, complexBettiToTauCeti_symm_of]
      refine Eq.trans ?_ h.symm
      rw [tauCetiPoincarePairing_apply, DirectSum.of_mul_of]
      refine (congrArg _ (complexBettiToTauCeti_symm_of F (p + q) _)).trans ?_
      simp only [← complexBettiCompare_eq_choose]
      refine congrArg _ (congrArg _ (congrArg _ ?_))
      have e : ∀ (a' : (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) p) (b' : (TopCat.of (ComplexPoint F.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q), a = a' → b = b' →
          GradedMonoid.GMul.mul (A := fun n : ℕ => (TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) a b =
          (TopCat.of (ComplexPoint F.over)).singularCup ℂ (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl a' b' := by
        rintro _ _ rfl rfl
        rfl
      exact e _ _ (LinearEquiv.symm_apply_apply _ a).symm (LinearEquiv.symm_apply_apply _ b).symm




end HodgeAtoms.QRR
