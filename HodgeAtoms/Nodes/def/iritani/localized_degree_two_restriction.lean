module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- The localized parameter `λ` is the image of the equivariant parameter. -/
theorem localizedLambda_eq_tmul (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] :
    localizedLambda F = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      (Polynomial.C (borelLambda F ℂ) : BorelLoopCohomologyRing F ℂ) := by
  let lam : Subring.center (BorelCohomologyRing F ℂ) :=
    ⟨borelLambda F ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm F ℂ x).symm⟩
  rw [localizedLambda_def F, Algebra.TensorProduct.algebraMap_apply,
    ← mul_one (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) _),
    ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  change (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
    (borelLoopParamCenterHom F lam (MvPolynomial.X true)).1 = _
  rw [borelLoopParamCenterHom_X_true]

/-- Restriction to a locus with trivial action, in localized equivariant cohomology, of a degree-two
class whose restriction is `x + c λ`. -/
@[blueprint "localized_degree_two_restriction"]
theorem localizedBorelPullback_degree_two {Y : Type} (F : Type) [TopologicalSpace F]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (i : C(F, Y)) (hi : ∀ (t : ℂˣ) (a : F), i (t • a) = t • i a)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y 2)
      (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ),
      DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) i hi 2).hom ξ) =
        ordinaryToBorelCohomology F (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda F ℂ →
      localizedBorelPullback (R := ℂ) i hi
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            (Polynomial.C (DirectSum.of (fun k : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2 ξ) : BorelLoopCohomologyRing Y ℂ)) =
        embedOrdinaryToLocalized F (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • localizedLambda F := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  refine fun i hi ξ x c h => ?_
  let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)
  let ι : BorelCohomologyRing F ℂ →ₗ[ℂ] LocalizedBorelLoopCohomology F ℂ :=
    (((Algebra.TensorProduct.includeRight (R := MvPolynomial Bool ℂ)
      (A := HomogeneousParameterLocalization ℂ)
      (B := BorelLoopCohomologyRing F ℂ)).restrictScalars ℂ).comp
        (Polynomial.CAlgHom (R := ℂ) (A := BorelCohomologyRing F ℂ))).toLinearMap
  have h1 := congrFun (localizedBorelPullback_eq_lTensor (R := ℂ) i hi)
    ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      (Polynomial.C (DirectSum.of (fun k : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2 ξ) : BorelLoopCohomologyRing Y ℂ))
  rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply] at h1
  have h2 : borelLoopPullback (R := ℂ) i hi (Polynomial.C (DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2 ξ)) =
      Polynomial.C (DirectSum.of A 2 ((borelRestriction (ModuleCat.of ℂ ℂ) i hi 2).hom ξ)) :=
    (borelLoopPullback_apply (R := ℂ) i hi _).trans ((Polynomial.map_C _).trans
      (congrArg Polynomial.C (borelCohomologyRingPullback_apply_of (R := ℂ) i hi 2 ξ)))
  refine h1.trans ((congrArg (fun q => (1 : HomogeneousParameterLocalization ℂ)
    ⊗ₜ[MvPolynomial Bool ℂ] q) (h2.trans (congrArg Polynomial.C h))).trans ?_)
  refine (map_add ι _ _).trans (congrArg₂ (· + ·) ?_ ((map_smul ι c _).trans
    (congrArg (c • ·) (localizedLambda_eq_tmul F).symm)))
  exact ((embedOrdinaryToLocalized_spec.1 F _).trans
    ((trivialActionLocalizedHom_spec F (fun _ _ => rfl)).1 1 _)).symm

end HodgeAtoms
