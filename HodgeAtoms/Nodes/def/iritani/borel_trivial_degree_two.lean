module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial.kunneth_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.connected_h0_unit
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- On a path-connected space with trivial action, a degree-two equivariant class is an ordinary
class plus a multiple of `λ`. -/
@[blueprint "borel_trivial_degree_two"]
theorem borelTrivialAction_degree_two (F : Type) [TopologicalSpace F] [PathConnectedSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (y : borelCohomology (ModuleCat.of ℂ ℂ) F 2) :
    ∃ (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ),
      DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          y =
        ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda F ℂ := by
  classical
  let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)
  let O : ℕ → Type := fun k =>
    ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
  let K := (kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose 2 2
  let Q : BorelCohomologyRing F ℂ → Prop := fun q => ∃ (x : O 2) (c : ℂ),
    q = ordinaryToBorelCohomology F htriv (DirectSum.of O 2 x) + c • borelLambda F ℂ
  have hadd : ∀ p q, Q p → Q q → Q (p + q) := by
    rintro _ _ ⟨x, c, rfl⟩ ⟨x', c', rfl⟩
    refine ⟨x + x', c + c', ?_⟩
    rw [map_add (DirectSum.of O 2), map_add, add_smul]
    exact add_add_add_comm _ _ _ _
  have hzero : Q 0 := ⟨0, 0, by rw [map_zero, map_zero, zero_smul, add_zero]⟩
  have hof : ∀ j a, Q (DirectSum.of A 2 (K (DirectSum.of _ j a))) := by
    intro j a
    have h := kunnethMapBijective_choose_of F htriv 2 j a
    obtain ⟨j, hj⟩ := j
    match j, hj, a, h with
    | 0, hj, a, h =>
      refine ⟨a, 0, h.trans ?_⟩
      rw [pow_zero, mul_one, zero_smul, add_zero]
      rfl
    | 1, hj, a, h =>
      obtain ⟨e, he⟩ := connectedSingularH0UnitEquiv (TopCat.of F)
      have ha := (e.apply_symm_apply a).symm.trans (he (e.symm a))
      have h1 := (congrArg (DirectSum.of O 0)
        (singularCohomologyCupPower (TopCat.of F) (K := ℂ) 0).property.1).symm.trans
          (((singularCohomologyCupPower (TopCat.of F) (K := ℂ) 0).property.2.2.1 0).trans
            (pow_zero _))
      have h2 : DirectSum.of O 0 a = e.symm a • (1 : OrdinaryCohomologyRing F ℂ) :=
        (congrArg (DirectSum.of O 0) ha).trans
          (((DirectSum.lof ℂ ℕ O 0).map_smul (e.symm a) _).trans (congrArg (e.symm a • ·) h1))
      refine ⟨0, e.symm a, h.trans ?_⟩
      refine (congrArg (· * borelLambda F ℂ ^ 1)
        ((congrArg (ordinaryToBorelCohomology F htriv) h2).trans
          ((map_smul (ordinaryToBorelCohomology F htriv) _ _).trans
            (congrArg (e.symm a • ·) (map_one (ordinaryToBorelCohomology F htriv)))))).trans ?_
      rw [pow_one, smul_mul_assoc, one_mul, map_zero, map_zero, zero_add]
    | j + 2, hj, a, h => exact absurd hj.2 (by omega)
  have hK : ∀ u, Q (DirectSum.of A 2 (K u)) := fun u => by
    induction u using DirectSum.induction_on with
    | zero =>
      exact (congrArg Q ((congrArg (DirectSum.of A 2) (map_zero K)).trans
        (map_zero (DirectSum.of A 2)))).mpr hzero
    | add u v hu hv =>
      exact (congrArg Q ((congrArg (DirectSum.of A 2) (map_add K u v)).trans
        (map_add (DirectSum.of A 2) _ _))).mpr (hadd _ _ hu hv)
    | of j a => exact hof j a
  obtain ⟨u, rfl⟩ := K.surjective y
  exact hK u

/-- Pulling back the degree-two class `x + c λ` along a map to the finite model. -/
theorem singularCohomologyMap_trivial_degree_two (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (y : borelCohomology (ModuleCat.of ℂ ℂ) F 2)
    (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ)
    (h : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          y =
        ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda F ℂ)
    {V : TopCat} (s : V ⟶ borelApproximation F 2) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        s 2).hom y =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (s ≫ finiteModelProjection F htriv 2) 2).hom x +
      c • (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        s 2).hom (borelLambda F ℂ 2) := by
  let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)
  let px : A 2 := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv 2) 2).hom x
  have hy : y = px + c • borelLambda F ℂ 2 := by
    refine DirectSum.of_injective (β := A) 2 (h.trans ?_)
    refine Eq.trans ?_ (map_add (DirectSum.of A 2) _ _).symm
    exact congrArg₂ (· + ·) (ordinaryToBorelCohomology_apply_of F htriv 2 x)
      (((DirectSum.lof ℂ ℕ A 2).map_smul c _).trans
        (congrArg (c • ·) (of_borelLambda_two F ℂ))).symm
  let f := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) s 2).hom
  refine (congrArg f hy).trans ((map_add f _ _).trans (congrArg₂ (· + ·) ?_ (map_smul f c _)))
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      s (finiteModelProjection F htriv 2) 2)) x).symm

/-- Restriction along an equivariant map sends the degree-two class `λ` to `λ`. -/
theorem borelRestriction_borelLambda_two {Y Y' : Type}
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) :
    (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom (borelLambda Y' ℂ 2) =
      borelLambda Y ℂ 2 := by
  refine DirectSum.of_injective
    (β := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2 ?_
  exact (borelCohomologyRingPullback_apply_of (R := ℂ) f hf 2 (borelLambda Y' ℂ 2)).symm.trans
    ((congrArg (borelCohomologyRingPullback (R := ℂ) f hf) (of_borelLambda_two Y' ℂ)).trans
      ((borelCohomologyRingPullback_lambda (R := ℂ) f hf).trans (of_borelLambda_two Y ℂ).symm))

/-- A constant section of the finite model of a trivial action projects to a constant map. -/
private theorem borelApproximationMap_const_finiteModelProjection (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    [MulAction ℂˣ PUnit.{1}] (a : F)
    (ha : ∀ (t : ℂˣ) (p : PUnit.{1}),
      ContinuousMap.const PUnit.{1} a (t • p) = t • ContinuousMap.const PUnit.{1} a p) :
    borelApproximationMap (ContinuousMap.const PUnit.{1} a) ha 2 ≫
      finiteModelProjection F htriv 2 = TopCat.const a := by
  ext z
  induction z using TauCeti.BalancedProduct.ind with
  | h v b =>
    show finiteModelProjection F htriv 2 (borelApproximationMap
      (ContinuousMap.const PUnit.{1} a) ha 2 (TauCeti.BalancedProduct.mk ℂˣ v b)) = a
    have h1 : borelApproximationMap (ContinuousMap.const PUnit.{1} a) ha 2
        (TauCeti.BalancedProduct.mk ℂˣ v b) = TauCeti.BalancedProduct.mk ℂˣ v a :=
      borelApproximationMap_mk _ _ _ _ _
    rw [h1]
    exact finiteModelProjection_mk F htriv 2 v a

/-- Restriction to a point of a space with trivial action keeps only the multiple of `λ`. -/
theorem borelRestriction_point_degree_two (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    [MulAction ℂˣ PUnit.{1}] [ContinuousSMul ℂˣ PUnit.{1}] (a : F)
    (ha : ∀ (t : ℂˣ) (p : PUnit.{1}),
      ContinuousMap.const PUnit.{1} a (t • p) = t • ContinuousMap.const PUnit.{1} a p)
    (y : borelCohomology (ModuleCat.of ℂ ℂ) F 2)
    (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ)
    (h : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          y =
        ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda F ℂ) :
    (borelRestriction (ModuleCat.of ℂ ℂ) (ContinuousMap.const PUnit.{1} a) ha 2).hom y =
      c • borelLambda PUnit.{1} ℂ 2 := by
  have hip := borelApproximationMap_const_finiteModelProjection F htriv a ha
  have hconst : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.const a : borelApproximation PUnit.{1} 2 ⟶ TopCat.of F) 2 =
        0 :=
    TopCat.singularCohomologyMap_const_eq_zero (X := TopCat.of F)
      (Y := borelApproximation PUnit.{1} 2) a two_ne_zero
  have h0 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelApproximationMap (ContinuousMap.const PUnit.{1} a) ha 2 ≫
        finiteModelProjection F htriv 2) 2).hom x = 0 := by
    rw [hip, hconst]
    exact LinearMap.zero_apply x
  refine (singularCohomologyMap_trivial_degree_two F htriv y x c h
    (borelApproximationMap (ContinuousMap.const PUnit.{1} a) ha 2)).trans ?_
  exact (congrArg₂ (· + ·) h0 (congrArg (c • ·) (borelRestriction_borelLambda_two _ ha))).trans
    (zero_add _)

end HodgeAtoms
