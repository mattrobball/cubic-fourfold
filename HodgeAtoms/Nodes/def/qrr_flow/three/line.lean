module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_public.schemePowerPerm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_complex_class
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_chow_cap
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.cohomology_koszul
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section
open TauCeti.AlgebraicGeometry.Spaces

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped DirectSum

local notation "HC" => ModuleCat.of ℂ ℂ

namespace HodgeAtoms

/-- The total cycle pairing transports proper pushforward to pullback in every dimension. -/
theorem qrrFlowProperPairing
    (X : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (.of ℂ))]
    (Y : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (.of ℂ))]
    (p : X ⟶ Y) [IsProper p.left] (k : ℤ)
    (z : TensorProduct ℤ ℚ (Chow.ChowGroup X.left k))
    (a : OrdinaryCohomologyRing (ComplexPoint Y) ℂ) :
    totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) a
        (projectiveCycleClassTotal Y k
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap z)) =
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X))
        (ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom a)
        (projectiveCycleClassTotal X k z) := by
  cases k with
  | negSucc d =>
    have hL : totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) a
        (projectiveCycleClassTotal Y (Int.negSucc d)
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap z)) = 0 := by
      rw [(projectiveCycleClassTotal_apply Y).2 d _, map_zero]
    have hR : totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X))
        (ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom a)
        (projectiveCycleClassTotal X (Int.negSucc d) z) = 0 := by
      rw [(projectiveCycleClassTotal_apply X).2 d z, map_zero]
    exact hL.trans hR.symm
  | ofNat d =>
    let f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y) :=
      complexAnalytification.map p
    let wY : TensorProduct ℤ ℚ (Chow.ChowGroup Y.left (Int.ofNat d)) :=
      LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap z
    let zY : TensorProduct ℤ ℚ (Chow.ChowGroup Y.left (Int.ofNat d)) :=
      TensorProduct.map LinearMap.id (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap z
    have hwY : wY = zY := rfl
    have hd : (ordinaryCohomologyPullback ℂ f.hom a) (2 * d) =
        TopCat.singularCohomologyMap f (2 * d) (a (2 * d)) := by
      change ((ordinaryCohomologyPullback ℂ f.hom).toLinearMap a) (2 * d) = _
      rw [ordinaryCohomologyPullback_toLinearMap]
      rfl
    have hL : totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) a
        (projectiveCycleClassTotal Y (Int.ofNat d) wY) =
        mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) (2 * d) (a (2 * d))
          (projectiveCycleClass Y (Int.ofNat d) wY) := by
      calc
        totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) a
            (projectiveCycleClassTotal Y (Int.ofNat d) wY)
          = totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) a
              (DirectSum.lof ℚ ℕ
                (fun i => ↥(Homology ℚ (TopCat.of (ComplexPoint Y)) i)) (2 * d)
                (projectiveCycleClass Y (Int.ofNat d) wY)) := by
              rw [(projectiveCycleClassTotal_apply Y).1 d wY]
        _ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) (2 * d) (a (2 * d))
              (projectiveCycleClass Y (Int.ofNat d) wY) :=
              totalMixedKroneckerPairing_lof_snd ℂ (TopCat.of (ComplexPoint Y)) (2 * d)
                (projectiveCycleClass Y (Int.ofNat d) wY) a
    have hR : totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X))
        (ordinaryCohomologyPullback ℂ f.hom a)
        (projectiveCycleClassTotal X (Int.ofNat d) z) =
        mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) (2 * d)
          ((ordinaryCohomologyPullback ℂ f.hom a) (2 * d))
          (projectiveCycleClass X (Int.ofNat d) z) := by
      calc
        totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X))
            (ordinaryCohomologyPullback ℂ f.hom a)
            (projectiveCycleClassTotal X (Int.ofNat d) z)
          = totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X))
              (ordinaryCohomologyPullback ℂ f.hom a)
              (DirectSum.lof ℚ ℕ
                (fun i => ↥(Homology ℚ (TopCat.of (ComplexPoint X)) i)) (2 * d)
                (projectiveCycleClass X (Int.ofNat d) z)) := by
              rw [(projectiveCycleClassTotal_apply X).1 d z]
        _ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) (2 * d)
              ((ordinaryCohomologyPullback ℂ f.hom a) (2 * d))
              (projectiveCycleClass X (Int.ofNat d) z) :=
              totalMixedKroneckerPairing_lof_snd ℂ (TopCat.of (ComplexPoint X)) (2 * d)
                (projectiveCycleClass X (Int.ofNat d) z) (ordinaryCohomologyPullback ℂ f.hom a)
    have hN := congrArg (fun w => mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y))
        (2 * d) (a (2 * d)) (projectiveCycleClass Y (Int.ofNat d) w)) hwY
    have hpush := projectiveCycleClass_proper_pushforward X Y p d z
    have hnat := mixedKroneckerPairing_naturality ℂ f (2 * d) (a (2 * d))
      (projectiveCycleClass X (Int.ofNat d) z)
    have hmid := (congrArg (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y))
      (2 * d) (a (2 * d))) hpush).trans hnat.symm
    have hf := congrArg (fun c => mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X))
      (2 * d) c (projectiveCycleClass X (Int.ofNat d) z)) hd
    exact hL.trans (hN.trans (hmid.trans (hf.symm.trans hR.symm)))

/-- A single line operation on a scheme cycle moves across the total pairing
as right cup product by the complex image of its integral first Chern class. -/
theorem qrrFlowLineCap
    (Z : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral Z.left]
    [IsLocallyNoetherian Z.left] [IsProjective Z.hom] [hZft : LocallyOfFiniteType Z.hom]
    (d : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B : StackFiniteLocallyFreeModule (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (hB : ∀ x t, (B.pullback x).rank t = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (L : InvertibleSheaf Z.left) (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj)
    (m : ℤ) (x : rationalChowGroup (schemeStack Z.left) m)
    (a : OrdinaryCohomologyRing (ComplexPoint Z) ℂ) :
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
    let c := DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Z)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
      (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2 (algebraicLineBundleFirstChernClass Z d L))
    let pair := fun (b : OrdinaryCohomologyRing (ComplexPoint Z) ℂ) (z : ℤ)
        (y : rationalChowGroup (schemeStack Z.left) z) =>
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Z)) b (projectiveCycleClassTotal Z z
        (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Z.left z).toIntLinearMap y))
    pair a (m - 1) (firstChernChowOperation (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ (stackFiniteLocallyFree_toEtale B) m x) =
      pair (a * c) m x := by
  let _ : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
  let _ : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
  intro c pair
  let T : TopCat.{0} := TopCat.of (ComplexPoint Z)
  let H : ℕ → Type := fun n =>
    ↥(T.singularCohomology HC ℂ HC n)
  let c₀ : H 2 :=
    complexIntegralClass T 2 (algebraicLineBundleFirstChernClass Z d L)
  have hc_def : c = DirectSum.of H 2 c₀ := rfl
  let XS := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))
  have hpair_neg : ∀ (b : OrdinaryCohomologyRing (ComplexPoint Z) ℂ) (z : ℤ) (_hz : z < 0)
      (y : rationalChowGroup XS.X z), pair b z y = 0 := by
    intro b z hz y
    cases z with
    | ofNat r => exact absurd hz (Int.not_lt.mpr (Int.natCast_nonneg r))
    | negSucc r =>
      let y' : rationalChowGroup (schemeStack Z.left) (Int.negSucc r) := y
      change totalMixedKroneckerPairing ℂ T b
        (projectiveCycleClassTotal Z (Int.negSucc r)
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Z.left (Int.negSucc r)).toIntLinearMap y')) = 0
      rw [(projectiveCycleClassTotal_apply Z).2, map_zero]
  cases m with
  | negSucc n =>
    have h1 : Int.negSucc n - 1 < 0 := by
      have := Int.negSucc_lt_zero n
      omega
    exact (hpair_neg a (Int.negSucc n - 1) h1 _).trans
      (hpair_neg (a * c) (Int.negSucc n) (Int.negSucc_lt_zero n) x).symm
  | ofNat n =>
    cases n with
    | zero =>
      refine (hpair_neg a ((0 : ℤ) - 1) (by decide) _).trans ?_
      symm
      dsimp only [pair]
      rw [(projectiveCycleClassTotal_apply Z).1 0,
        totalMixedKroneckerPairing_lof_snd ℂ T (2 * 0)]
      have hzero : DirectSum.component ℂ ℕ H (2 * 0) (a * c) = 0 := by
        change (a * c) 0 = 0
        rw [hc_def]
        induction a using DirectSum.induction_on with
        | zero => simp
        | of p u =>
          rw [DirectSum.of_mul_of]
          exact DirectSum.of_eq_of_ne (p + 2) 0 _ (by omega)
        | add u v hu hv =>
          rw [add_mul, DirectSum.add_apply, hu, hv, add_zero]
      rw [hzero, map_zero, LinearMap.zero_apply]
    | succ k =>
      have hk : Int.ofNat (k + 1) - 1 = Int.ofNat k := by
        change ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ)
        omega
      let y : rationalChowGroup XS.X (Int.ofNat (k + 1)) := x
      let z₁ : rationalChowGroup (schemeStack Z.left) (Int.ofNat k) :=
        rationalChowReindex hk
          (firstChernChowOperation XS hZ (stackFiniteLocallyFree_toEtale B) (Int.ofNat (k + 1)) y)
      have hpair_reindex : ∀ (b : OrdinaryCohomologyRing (ComplexPoint Z) ℂ) {z w : ℤ}
          (h : z = w) (u : rationalChowGroup XS.X z),
          pair b z u = pair b w (rationalChowReindex h u) := by
        intro b z w h u
        subst h
        exact congrArg (pair b z) (rationalChowReindex_eq_rec rfl u).symm
      have hlTensor_eq : ∀ (z : ℤ) (u : rationalChowGroup (schemeStack Z.left) z),
          LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Z.left z).toIntLinearMap u =
            ((exists_addEquiv_chowGroup_schemeStack ℂ Z.left z).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ) u := by
        intro z u
        rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ Z.left z]
        induction u using TensorProduct.inductionOn with
        | tmul q v => rfl
        | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      refine (hpair_reindex a hk
        (firstChernChowOperation XS hZ (stackFiniteLocallyFree_toEtale B) (Int.ofNat (k + 1)) y)).trans ?_
      change pair a (Int.ofNat k) z₁ = pair (a * c) (Int.ofNat (k + 1)) x
      dsimp only [pair]
      rw [(projectiveCycleClassTotal_apply Z).1 k,
        (projectiveCycleClassTotal_apply Z).1 (k + 1),
        totalMixedKroneckerPairing_lof_snd ℂ T (2 * k),
        totalMixedKroneckerPairing_lof_snd ℂ T (2 * (k + 1)),
        hlTensor_eq (Int.ofNat k), hlTensor_eq (Int.ofNat (k + 1))]
      have hcap :
          projectiveCycleClass Z (Int.ofNat k)
              (((exists_addEquiv_chowGroup_schemeStack ℂ Z.left (Int.ofNat k)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ) z₁) =
            rationalCapTwo T k (algebraicLineBundleFirstChernClass Z d L)
              (projectiveCycleClass Z (Int.ofNat (k + 1))
                (((exists_addEquiv_chowGroup_schemeStack ℂ Z.left (Int.ofNat (k + 1))).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ) x)) :=
        projectiveCycleClass_stack_firstChern Z d k hZ B hB L e y
      rw [hcap, mixedKroneckerPairing_apply, mixedKroneckerPairing_apply,
        rationalToKHomology_complex_apply, rationalToKHomology_complex_apply,
        qToCHomology_rationalCapTwo]
      have hcap_eval : ∀ (n : ℕ) (hn : (2 : ℕ) + (2 : ℕ) * k = n)
          (α : T.singularCohomology HC ℂ HC (2 : ℕ))
          (β : T.singularCohomology HC ℂ HC ((2 : ℕ) * k))
          (z : Homology ℂ T n),
          (T.singularKronecker (R := HC) (M := HC) ℂ ((2 : ℕ) * k : ℕ) β).hom
            ((T.singularCap (R := HC) (S := HC) (T := HC) (M := HC) (P := HC) ℂ
              (λ_ HC).inv (λ_ HC).hom (2 : ℕ) ((2 : ℕ) * k : ℕ) n hn α).hom z) =
          (T.singularKronecker (R := HC) (M := HC) ℂ n
            (T.singularCup (R := HC) (S := HC) (T := HC) (M := HC) (N := HC) (P := HC) ℂ
              (λ_ HC).inv (λ_ HC).hom (2 : ℕ) ((2 : ℕ) * k : ℕ) n hn α β)).hom z := by
        rintro _ rfl α β z
        exact ((canonical_cohomology_cap_evaluation_comparison ℂ T).2.2.2.2 (2 : ℕ)
          ((2 : ℕ) * k) α β z).symm
      refine (hcap_eval ((2 : ℕ) * (k + 1)) (by omega) c₀
        (DirectSum.component ℂ ℕ H ((2 : ℕ) * k) a) _).trans ?_
      have hcup :
          T.singularCup (R := HC) (S := HC) (T := HC) (M := HC) (N := HC) (P := HC) ℂ
            (λ_ HC).inv (λ_ HC).hom (2 : ℕ) ((2 : ℕ) * k : ℕ)
            ((2 : ℕ) * (k + 1) : ℕ) (by omega) c₀
            (DirectSum.component ℂ ℕ H ((2 : ℕ) * k) a) =
          DirectSum.component ℂ ℕ H ((2 : ℕ) * (k + 1)) (a * c) := by
        change T.singularCup (R := HC) (S := HC) (T := HC) (M := HC) (N := HC) (P := HC) ℂ
            (λ_ HC).inv (λ_ HC).hom (2 : ℕ) ((2 : ℕ) * k : ℕ)
            ((2 : ℕ) * (k + 1) : ℕ) (by omega) c₀
            (a ((2 : ℕ) * k)) = (a * c) ((2 : ℕ) * (k + 1))
        rw [hc_def]
        induction a using DirectSum.induction_on with
        | zero => simp
        | of p u =>
          have hcomm : DirectSum.of H p u * DirectSum.of H 2 c₀ =
              DirectSum.of H 2 c₀ * DirectSum.of H p u := by
            have hkos := singularCohomology_of_mul_of_koszul T ℂ u c₀
            have hnot : ¬ (Odd (p : ℤ) ∧ Odd ((2 : ℕ) : ℤ)) := fun h => by
              rcases h.2 with ⟨r, hr⟩
              omega
            rw [ite_eq_right hnot, one_zsmul] at hkos
            exact hkos
          rw [hcomm, DirectSum.of_mul_of, singularCohomology_gMul_eq]
          by_cases hp : p = (2 : ℕ) * k
          · subst hp
            rw [DirectSum.of_eq_same]
            have hdeg : ∀ (n : ℕ) (hn : (2 : ℕ) + (2 : ℕ) * k = n),
                T.singularCup (R := HC) (S := HC) (T := HC) (M := HC) (N := HC) (P := HC) ℂ
                  (λ_ HC).inv (λ_ HC).hom (2 : ℕ) ((2 : ℕ) * k : ℕ) n hn c₀ u =
                  (DirectSum.of H ((2 : ℕ) + (2 : ℕ) * k)
                    (T.singularCup (R := HC) (S := HC) (T := HC) (M := HC) (N := HC) (P := HC) ℂ
                      (λ_ HC).inv (λ_ HC).hom (2 : ℕ) ((2 : ℕ) * k : ℕ)
                      ((2 : ℕ) + (2 : ℕ) * k : ℕ) rfl c₀ u)) n := by
              rintro _ rfl
              exact (DirectSum.of_eq_same (β := H) ((2 : ℕ) + (2 : ℕ) * k)
                (T.singularCup (R := HC) (S := HC) (T := HC) (M := HC) (N := HC) (P := HC) ℂ
                  (λ_ HC).inv (λ_ HC).hom (2 : ℕ) ((2 : ℕ) * k : ℕ)
                  ((2 : ℕ) + (2 : ℕ) * k : ℕ) rfl c₀ u)).symm
            exact hdeg ((2 : ℕ) * (k + 1)) (by omega)
          · rw [DirectSum.of_eq_of_ne (β := H) p ((2 : ℕ) * k) u (Ne.symm hp),
              DirectSum.of_eq_of_ne (β := H) ((2 : ℕ) + p) ((2 : ℕ) * (k + 1)) _ (by omega),
              map_zero]
        | add u v hu hv =>
          rw [add_mul, DirectSum.add_apply, DirectSum.add_apply, map_add, hu, hv]
      exact congrArg (fun u : ↥(T.singularCohomology HC ℂ HC ((2 : ℕ) * (k + 1))) =>
        (T.singularKronecker (R := HC) (M := HC) ℂ ((2 : ℕ) * (k + 1) : ℕ) u).hom _) hcup

/-- Iterate the line comparison, respecting the degree transports at every step. -/
theorem qrrFlowLineIter
    (Z : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral Z.left]
    [IsLocallyNoetherian Z.left] [IsProjective Z.hom] [hZft : LocallyOfFiniteType Z.hom]
    (d : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B : StackFiniteLocallyFreeModule (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (hB : ∀ x t, (B.pullback x).rank t = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (L : InvertibleSheaf Z.left) (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj)
    (m : ℤ) (x : rationalChowGroup (schemeStack Z.left) m)
    (a : OrdinaryCohomologyRing (ComplexPoint Z) ℂ) (j : ℕ) :
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
    let c := DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Z)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
      (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2 (algebraicLineBundleFirstChernClass Z d L))
    let pair := fun (b : OrdinaryCohomologyRing (ComplexPoint Z) ℂ) (z : ℤ)
        (y : rationalChowGroup (schemeStack Z.left) z) =>
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Z)) b (projectiveCycleClassTotal Z z
        (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Z.left z).toIntLinearMap y))
    pair a (m - (j : ℤ)) (firstChernChowOperationIter (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ (stackFiniteLocallyFree_toEtale B) j m x) =
      pair (a * c ^ j) m x := by
  intro c pair
  have hc (b : OrdinaryCohomologyRing (ComplexPoint Z) ℂ) {z w : ℤ} (h : z = w)
      (y : rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X z) :
      pair b w (cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X) h) y) = pair b z y := by
    subst w
    rfl
  induction j generalizing a with
  | zero =>
    rw [firstChernChowOperationIter_zero (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ (stackFiniteLocallyFree_toEtale B) m (by omega) x , pow_zero, mul_one]
    exact hc a (show m = m - ((0 : ℕ) : ℤ) by omega) x
  | succ j ih =>
    rw [firstChernChowOperationIter_succ (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ (stackFiniteLocallyFree_toEtale B) j m (by omega) x]
    refine (hc a (show m - (j : ℤ) - 1 = m - ((j + 1 : ℕ) : ℤ) by omega) _).trans ?_
    refine (qrrFlowLineCap Z d hZ B hB L e _ _ a).trans ?_
    rw [pow_succ', ← mul_assoc]
    exact ih (a * c)
end HodgeAtoms
