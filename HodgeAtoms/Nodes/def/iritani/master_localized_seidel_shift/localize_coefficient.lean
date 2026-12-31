module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.tensor_extension
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_separating
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_smul_left
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.parameter_shift.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_bijective
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "R" => MvPolynomial Bool ℂ
local notation "S" => HomogeneousParameterLocalization ℂ

/-- A represented section functional linear in its loop input gives a unique
translated kernel on rational loops. -/
theorem existsUnique_localizedSeidelCoefficient (k b : ℤ) (hk : k = -b)
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : IsRankOneTorusAction Y)
    (C : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ →
      SeidelFibreCohomology k (ComplexPoint Y.over) → R)
    (ha : ∀ x y a, C (x + y) a = C x a + C y a)
    (hs : ∀ (r : R) x a, C (r • x) a = r * C x a)
    (hr : ∀ x, ∃ u, ∀ a, seidelFibrePairing k Y action u a = C x a) :
    ∃! K : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ →ₗ[ℂ]
        LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ,
      (∀ (c : S) v, K (c • v) = homogeneousParameterTranslationAlgEquiv ℂ b c • K v) ∧
      ∀ p, ∃ y, K (borelLoopToRational (ComplexPoint Y.over) p) =
          borelLoopToRational (ComplexPoint Y.over) y ∧
        ∀ a, seidelFibrePairing k Y action (seidelTransport k (ComplexPoint Y.over)
          (seidelFibreFromLoop 0 (ComplexPoint Y.over) y)) a = C p a := by
  let F := ComplexPoint Y.over
  let L := BorelLoopCohomologyRing F ℂ
  let P := seidelFibrePairing k Y action
  let e := (seidelFibreFromLoopZeroEquiv F).trans (seidelTransport k F)
  have he (p : L) : e p = seidelTransport k F (seidelFibreFromLoop 0 F p) := by
    rw [← seidelFibreFromLoopZeroEquiv_apply]
    rfl
  have sep (p q : L) (h : ∀ a, P (e p) a = P (e q) a) : p = q := by
    apply e.injective
    apply sub_eq_zero.mp
    apply seidelFibrePairing_separating k Y action
    intro a
    change P (e p - e q) a = 0
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  choose u hu using hr
  let t : L → L := fun p => e.symm (u p)
  have ht (p : L) (a) : P (e (t p)) a = C p a := by
    dsimp only [t]
    rw [e.apply_symm_apply]
    exact hu p a
  have hadd (p q : L) : t (p + q) = t p + t q := by
    apply sep
    intro a
    rw [ht, ha, map_add, map_add, LinearMap.add_apply, ht, ht]
  let f : L →+ L := AddMonoidHom.mk' t hadd
  let σ := homogeneousParameterTranslationAlgEquiv ℂ b
  have inv : (seidelParameterShift k).comp (seidelParameterShift b) = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · rw [AlgHom.comp_apply, seidelParameterShift_X_false, seidelParameterShift_X_false]
      rfl
    · rw [AlgHom.comp_apply, seidelParameterShift_X_true, map_sub, map_mul,
        seidelParameterShift_X_true, seidelParameterShift_C, seidelParameterShift_X_false,
        hk, Int.cast_neg, map_neg, neg_mul, sub_neg_eq_add, add_sub_cancel_right]
      rfl
  let j := IsScalarTower.toAlgHom ℂ R S
  have tr : σ.toAlgHom.comp j = j.comp (seidelParameterShift b) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, seidelParameterShift_X_false]
      exact (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.2.1
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, seidelParameterShift_X_true]
      exact (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.1
  have compat (r : R) : ∃ s : R, σ (algebraMap R S r) = algebraMap R S s ∧
      ∀ p, f (r • p) = s • f p := by
    refine ⟨seidelParameterShift b r, DFunLike.congr_fun tr r, fun p => ?_⟩
    change t (r • p) = seidelParameterShift b r • t p
    apply sep
    intro a
    rw [ht, hs]
    have hi : seidelParameterShift k (seidelParameterShift b r) = r :=
      DFunLike.congr_fun inv r
    rw [he, Algebra.smul_def, map_mul, seidelFibreFromLoop_zero_parameterHom,
      seidelTransport_semilinear, hi]
    exact ((seidelFibrePairing_smul_left k Y action r
      (seidelTransport k F (seidelFibreFromLoop 0 F (t p))) a).trans
      (congrArg (r * ·) (by rw [← he]; exact ht p a))).symm
  obtain ⟨K, ⟨hK, h1⟩, uniq⟩ := existsUnique_semilinear_tensor_extension σ f compat
  refine ⟨K, ⟨hK, fun p => ⟨t p, ?_, ?_⟩⟩, ?_⟩
  · rw [borelLoopToRational_apply, borelLoopToRational_apply]
    exact h1 p
  · intro a
    rw [← he]
    exact ht p a
  · rintro K' ⟨hs', hp⟩
    refine uniq K' ⟨hs', fun p => ?_⟩
    obtain ⟨y, hy, hy'⟩ := hp p
    have eq : y = t p := by
      apply sep
      intro a
      rw [ht, he]
      exact hy' a
    rw [eq, borelLoopToRational_apply, borelLoopToRational_apply] at hy
    exact hy

end HodgeAtoms
