module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_general_position
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_length_bezout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.degree_one_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.evaluation_cycle_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».chow.proper_pushforward
import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

lemma singularCohomologyCupPower_pullback {A B : TopCat.{0}} (f : A ⟶ B)
    (u : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (k : ℕ) :
    (TopCat.singularCohomologyMap f (2 * k)).hom ((HodgeAtoms.singularCohomologyCupPower B u).1 k) =
      (HodgeAtoms.singularCohomologyCupPower A ((TopCat.singularCohomologyMap f 2).hom u)).1 k := by
  induction k with
  | zero =>
    rw [(HodgeAtoms.singularCohomologyCupPower B u).2.1,
      (HodgeAtoms.singularCohomologyCupPower A _).2.1]
    dsimp only [Nat.mul_zero]
    exact TopCat.singularCohomologyMap_homologyπ_constSingularCocycle f ℂ (𝟙 (ModuleCat.of ℂ ℂ))
  | succ k ih =>
    rw [(HodgeAtoms.singularCohomologyCupPower B u).2.2.1 k,
      (HodgeAtoms.singularCohomologyCupPower A _).2.2.1 k,
      ← TopCat.singularCup_naturality f ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * k) 2 (2 * (k + 1)) (by ring)]
    exact congrArg (fun x => A.singularCup ℂ
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
      (2 * k) 2 (2 * (k + 1)) (by ring) x
      ((TopCat.singularCohomologyMap f 2).hom u)) ih

lemma externalCupProduct_pullback_cup12
    {T TX2 TW : TopCat.{0}}
    (projTop : Fin 2 → (TX2 ⟶ T)) (g2 : TX2 ⟶ TW)
    (P : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (H1 H2 : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (hPull0 : (TopCat.singularCohomologyMap (projTop 0) 2).hom P =
      (TopCat.singularCohomologyMap g2 2).hom H1)
    (hPull1 : (TopCat.singularCohomologyMap (projTop 1) 2).hom P =
      (TopCat.singularCohomologyMap g2 2).hom H2)
    (a b : ℕ) (hab : a + b = 4) :
    let γ : ℕ → ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
      fun c => DirectSum.lof ℂ ℕ
        (fun r => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
        (2 * c) ((HodgeAtoms.singularCohomologyCupPower T P).1 c)
    let comp12 :
        (⨁ r : ℕ, ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) →ₗ[ℂ]
          ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 12) :=
      DirectSum.component ℂ ℕ
        (fun r => ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 12
    let cup12 : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 12 :=
      TW.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
        (2 * (5 - a)) (2 * (5 - b)) 12 (by omega)
        ((HodgeAtoms.singularCohomologyCupPower TW H1).1 (5 - a))
        ((HodgeAtoms.singularCohomologyCupPower TW H2).1 (5 - b))
    comp12 (HodgeAtoms.externalCupProduct ℂ 2 projTop ![γ (5 - a), γ (5 - b)]) =
      (TopCat.singularCohomologyMap g2 12).hom cup12 := by
  intro γ comp12 cup12
  letI : DirectSum.GSemiring (fun r : ℕ =>
      ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :=
    HodgeAtoms.singularCohomologyGSemiring TX2 ℂ
  letI : DirectSum.GAlgebra ℂ (fun r : ℕ =>
      ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :=
    HodgeAtoms.singularCohomologyGAlgebra TX2 ℂ
  have hExtProd : HodgeAtoms.externalCupProduct ℂ 2 projTop ![γ (5 - a), γ (5 - b)] =
      DirectSum.of (fun r : ℕ =>
          ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
        (2 * (5 - a) + 2 * (5 - b))
        (TX2.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
          (2 * (5 - a)) (2 * (5 - b)) (2 * (5 - a) + 2 * (5 - b)) rfl
          ((TopCat.singularCohomologyMap (projTop 0) (2 * (5 - a))).hom
            ((HodgeAtoms.singularCohomologyCupPower T P).1 (5 - a)))
          ((TopCat.singularCohomologyMap (projTop (Fin.succ 0)) (2 * (5 - b))).hom
            ((HodgeAtoms.singularCohomologyCupPower T P).1 (5 - b)))) := by
    have hPullOf : ∀ (f : TX2 ⟶ T) (m : ℕ)
        (x : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m),
        HodgeAtoms.ordinaryCohomologyPullback ℂ f.hom
          (DirectSum.lof ℂ ℕ (fun r => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) m x) =
        DirectSum.of (fun r => ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) m
          ((TopCat.singularCohomologyMap f m).hom x) := by
      intro f m x
      apply DirectSum.ext
      intro r
      rw [HodgeAtoms.Stack.ordinaryCohomologyPullback_apply]
      by_cases hr : r = m
      · subst hr
        simp
      · have hrm : ¬ m = r := fun h => hr h.symm
        simp [DirectSum.lof_eq_of, DirectSum.of_apply, hrm]
    dsimp only [HodgeAtoms.externalCupProduct]
    rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, AlgHom.toLinearMap_apply, γ]
    rw [hPullOf (projTop 0), hPullOf (projTop (Fin.succ 0)), DirectSum.of_mul_of]
    rfl
  rw [hExtProd]
  have hDeg : 2 * (5 - a) + 2 * (5 - b) = 12 := by omega
  have hCompOf : ∀ (m : ℕ) (hm : m = 12)
      (x : TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m),
      comp12 (DirectSum.of (fun r : ℕ =>
        ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) m x) =
        hm ▸ x := by
    rintro _ rfl x
    change DirectSum.component ℂ ℕ
      (fun r : ℕ => ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 12
      ((DirectSum.lof ℂ ℕ
        (fun r : ℕ => ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 12) x) = x
    exact DirectSum.component.lof_self (R := ℂ)
      (M := fun r : ℕ => ↥(TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 12 x
  rw [hCompOf _ hDeg]
  have hCupCast : ∀ (m : ℕ) (hm : m = 12) (h1 : 2 * (5 - a) + 2 * (5 - b) = m)
      (h2 : 2 * (5 - a) + 2 * (5 - b) = 12)
      (u : TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (5 - a)))
      (v : TX2.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (5 - b))),
      hm ▸ (TX2.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
        (MonoidalCategory.leftUnitor _).hom (2 * (5 - a)) (2 * (5 - b)) m h1 u v) =
        TX2.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom (2 * (5 - a)) (2 * (5 - b)) 12 h2 u v := by
    rintro _ rfl _ _ _ _; rfl
  rw [hCupCast _ hDeg rfl (by omega)]
  have hpow0 := singularCohomologyCupPower_pullback (projTop 0) P (5 - a)
  have hpow1 := singularCohomologyCupPower_pullback (projTop (Fin.succ 0)) P (5 - b)
  have hPull1' : (TopCat.singularCohomologyMap (projTop (Fin.succ 0)) 2).hom P =
      (TopCat.singularCohomologyMap g2 2).hom H2 := hPull1
  have e0 : (TopCat.singularCohomologyMap (projTop 0) (2 * (5 - a))).hom
        ((HodgeAtoms.singularCohomologyCupPower T P).1 (5 - a)) =
      (TopCat.singularCohomologyMap g2 (2 * (5 - a))).hom
        ((HodgeAtoms.singularCohomologyCupPower TW H1).1 (5 - a)) :=
    hpow0.trans ((congrArg
      (fun q => (HodgeAtoms.singularCohomologyCupPower TX2 q).1 (5 - a))
      hPull0).trans (singularCohomologyCupPower_pullback g2 H1 (5 - a)).symm)
  have e1 : (TopCat.singularCohomologyMap (projTop (Fin.succ 0)) (2 * (5 - b))).hom
        ((HodgeAtoms.singularCohomologyCupPower T P).1 (5 - b)) =
      (TopCat.singularCohomologyMap g2 (2 * (5 - b))).hom
        ((HodgeAtoms.singularCohomologyCupPower TW H2).1 (5 - b)) :=
    hpow1.trans ((congrArg
      (fun q => (HodgeAtoms.singularCohomologyCupPower TX2 q).1 (5 - b))
      hPull1').trans (singularCohomologyCupPower_pullback g2 H2 (5 - b)).symm)
  have hStep0 := congrArg (fun z =>
      TX2.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
        (2 * (5 - a)) (2 * (5 - b)) 12 hDeg z
        ((TopCat.singularCohomologyMap (projTop (Fin.succ 0)) (2 * (5 - b))).hom
          ((HodgeAtoms.singularCohomologyCupPower T P).1 (5 - b)))) e0
  have hStep1 := congrArg (fun z =>
      TX2.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
        (2 * (5 - a)) (2 * (5 - b)) 12 hDeg
        ((TopCat.singularCohomologyMap g2 (2 * (5 - a))).hom
          ((HodgeAtoms.singularCohomologyCupPower TW H1).1 (5 - a))) z) e1
  have hNat := TopCat.singularCup_naturality g2 ℂ
    (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
    (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
    (2 * (5 - a)) (2 * (5 - b)) 12 hDeg
    ((HodgeAtoms.singularCohomologyCupPower TW H1).1 (5 - a))
    ((HodgeAtoms.singularCohomologyCupPower TW H2).1 (5 - b))
  have hHom : ∀ (x : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 12),
      (TopCat.singularCohomologyMap g2 12).hom x =
        TopCat.singularCohomologyMap g2 12 x := fun x => rfl
  have hHom2 : ∀ (k : ℕ)
      (x : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
      (TopCat.singularCohomologyMap g2 k).hom x =
        TopCat.singularCohomologyMap g2 k x := fun k x => rfl
  have hcup : cup12 = TW.singularCup ℂ
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
      (2 * (5 - a)) (2 * (5 - b)) 12 hDeg
      ((HodgeAtoms.singularCohomologyCupPower TW H1).1 (5 - a))
      ((HodgeAtoms.singularCohomologyCupPower TW H2).1 (5 - b)) := by
    dsimp only [cup12]
  refine (hStep0.trans hStep1).trans ?_
  rw [hcup]
  simp only [hHom, hHom2]
  exact hNat

lemma pushW55_of_pushProd
    {X2 W55 Prod : Scheme.{0}} [X2.Over (Spec (CommRingCat.of ℂ))]
    [W55.Over (Spec (CommRingCat.of ℂ))] [Prod.Over (Spec (CommRingCat.of ℂ))]
    [LocallyOfFiniteType (X2 ↘ Spec (CommRingCat.of ℂ))]
    [LocallyOfFiniteType (W55 ↘ Spec (CommRingCat.of ℂ))]
    [LocallyOfFiniteType (Prod ↘ Spec (CommRingCat.of ℂ))]
    [IsLocallyNoetherian X2] [IsLocallyNoetherian W55] [IsLocallyNoetherian Prod]
    (i2 : X2 ⟶ Prod) [i2.IsOver (Spec (CommRingCat.of ℂ))] [IsProper i2]
    (i2W55 : X2 ⟶ W55) [i2W55.IsOver (Spec (CommRingCat.of ℂ))] [IsProper i2W55]
    (cmpW55 : W55 ⟶ Prod) [cmpW55.IsOver (Spec (CommRingCat.of ℂ))] [IsProper cmpW55]
    [IsIso cmpW55] [(inv cmpW55).IsOver (Spec (CommRingCat.of ℂ))] [IsProper (inv cmpW55)]
    (hcomp : i2W55 ≫ cmpW55 = i2)
    (αX2 : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X2 6))
    (αCI : TauCeti.AlgebraicGeometry.Chow.ChowGroup W55 6)
    (hPushProd : LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ i2).toIntLinearMap αX2 =
      TensorProduct.tmul ℤ (1 : ℚ) (HodgeAtoms.Chow.ChowGroup.map ℂ cmpW55 αCI)) :
    TensorProduct.map LinearMap.id (HodgeAtoms.Chow.ChowGroup.map ℂ i2W55).toIntLinearMap αX2 =
      TensorProduct.tmul ℤ (1 : ℚ) αCI := by
  have hLhs :
      LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ (inv cmpW55)).toIntLinearMap
        (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ i2).toIntLinearMap αX2) =
      TensorProduct.map LinearMap.id (HodgeAtoms.Chow.ChowGroup.map ℂ i2W55).toIntLinearMap αX2 := by
    change (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ (inv cmpW55)).toIntLinearMap).comp
      (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ i2).toIntLinearMap) αX2 = _
    rw [← LinearMap.lTensor_comp]
    have hcompMap :
        (HodgeAtoms.Chow.ChowGroup.map ℂ (inv cmpW55) (n := (6 : ℤ))).toIntLinearMap.comp
          (HodgeAtoms.Chow.ChowGroup.map ℂ i2 (n := (6 : ℤ))).toIntLinearMap =
        (HodgeAtoms.Chow.ChowGroup.map ℂ i2W55 (n := (6 : ℤ))).toIntLinearMap := by
      ext x
      change HodgeAtoms.Chow.ChowGroup.map ℂ (inv cmpW55) (HodgeAtoms.Chow.ChowGroup.map ℂ i2 x) =
        HodgeAtoms.Chow.ChowGroup.map ℂ i2W55 x
      rw [← AddMonoidHom.comp_apply, ← HodgeAtoms.Chow.ChowGroup.map_comp ℂ i2 (inv cmpW55)]
      have heq : i2 ≫ inv cmpW55 = i2W55 := by
        rw [← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      have hcongr : ∀ {f g : X2 ⟶ W55} [f.IsOver (Spec (.of ℂ))] [g.IsOver (Spec (.of ℂ))]
          [IsProper f] [IsProper g], f = g →
          HodgeAtoms.Chow.ChowGroup.map ℂ f (n := (6 : ℤ)) x =
            HodgeAtoms.Chow.ChowGroup.map ℂ g (n := (6 : ℤ)) x := by
        rintro f _ _ _ _ _ rfl; rfl
      exact hcongr heq
    rw [hcompMap]
    rfl
  have hRhs :
      LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ (inv cmpW55)).toIntLinearMap
        (TensorProduct.tmul ℤ (1 : ℚ) (HodgeAtoms.Chow.ChowGroup.map ℂ cmpW55 αCI)) =
      TensorProduct.tmul ℤ (1 : ℚ) αCI := by
    simp only [LinearMap.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap]
    congr 1
    rw [← AddMonoidHom.comp_apply, ← HodgeAtoms.Chow.ChowGroup.map_comp ℂ cmpW55 (inv cmpW55)]
    have hcongr : ∀ {f g : W55 ⟶ W55} [f.IsOver (Spec (.of ℂ))] [g.IsOver (Spec (.of ℂ))]
        [IsProper f] [IsProper g], f = g →
        HodgeAtoms.Chow.ChowGroup.map ℂ f (n := (6 : ℤ)) αCI =
          HodgeAtoms.Chow.ChowGroup.map ℂ g (n := (6 : ℤ)) αCI := by
      rintro f _ _ _ _ _ rfl; rfl
    rw [hcongr (IsIso.hom_inv_id cmpW55), HodgeAtoms.Chow.ChowGroup.map_id]
    rfl
  rw [← hLhs, hPushProd, hRhs]

end HodgeAtoms
