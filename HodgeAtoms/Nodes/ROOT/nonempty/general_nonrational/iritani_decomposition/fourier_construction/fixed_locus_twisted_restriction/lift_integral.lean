module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mixed_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.homological_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_gamma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mixed_moment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

private theorem bigJFixed_lift_choose (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b)
    (X₀ X : AffineEquivariantDMStack ℂ 1) (hres : X₀.restrictGroup b = X) (j : ℤ)
    (y : EquivariantChowGroup X j) :
    let E := (bigJFixed_total_restriction b hb X₀ X hres).choose
    ∃ w : EquivariantChowGroup X₀ j, HEq (equivariantChowHomologicalRestriction b X₀ j w) y ∧
      E.symm (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X l) j y) =
        DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X₀ l) j w := by
  subst X
  intro E
  obtain ⟨w, hw⟩ := (bigJFixed_homological_bijective b hb X₀ j).2 y
  refine ⟨w, heq_of_eq hw, E.symm_apply_eq.mpr ?_⟩
  exact ((bigJFixed_total_restriction b hb X₀ _ rfl).choose_spec j j w y rfl (heq_of_eq hw)).symm

private theorem bigJFixed_mixed_tests_unit (A : TopCat.{0}) (v : ℕ) (u : Homology ℚ A v)
    (P : Polynomial (OrdinaryCohomologyRing A ℂ)) (s : ℕ)
    {n : ℕ} {Y : TopCat}
    (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s) Y (borelApproximation PUnit.{1} s))
    (x : Fin n → OrdinaryCohomologyRing Y ℂ) (t : ℕ)
    (z : rationalChowGroup (D.M PUnit.unit).X (t : ℤ))
    (d : ℕ) (hd : 0 < d) :
    letI := D.hausdorff
    letI := D.charts
    letI := D.compact
    letI := D.integral
    letI := D.noetherian
    letI := D.projective
    letI := D.finiteType
    let cl : rationalChowGroup (D.M PUnit.unit).X (t : ℤ) →ₗ[ℚ]
        Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) :=
      (show _ →ₗ[ℚ] Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) from
        projectiveCycleClass D.P (t : ℤ)).comp
          (((exists_addEquiv_chowGroup_schemeStack ℂ D.P.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ).comp
            (chowProperPushforward ℂ (t : ℤ) (D.hM PUnit.unit) D.hP
              (D.ev PUnit.unit) (D.proper PUnit.unit)))
    let B := borelApproximation PUnit.{1} s
    let l := borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)
    (∃ gam : Homology ℚ B (2*s),
      qToCHomology B (2*s) gam = coefficientFundamentalClass ℂ (2*s) B D.orientation ∧
      mixedKroneckerPairing ℂ B (2*s) ((l ^ s) (2*s)) gam = 1) →
      (∀ i ≤ s, mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint D.P)) (2*t)
        (((ordinaryCohomologyPullback ℂ D.p.hom l) ^ i *
          externalCupProduct ℂ n D.pr x) (2*t)) (cl ((d : ℚ) • z)) =
        (d : ℂ) * mixedKroneckerPairing ℂ A v ((P.coeff (s-i)) v) u) →
    ∀ m : ℕ, bigJFixed_shifted_test s m
      (∑ i ∈ P.support, LaurentPolynomial.T (i : ℤ) *
        algebraMap ℂ Laur (mixedKroneckerPairing ℂ A v ((P.coeff i) v) u))
      (bigJFixed_mixed_integral D x t z) := by
  intro cl B l hgam h
  obtain ⟨gam, hγ₁, hu⟩ := hgam
  let f := fun y : OrdinaryCohomologyRing A ℂ => mixedKroneckerPairing ℂ A v (y v) u
  have hf : f 0 = 0 := by simp [f]
  refine bigJFixed_mixed_tests P f hf s D x t z d hd gam hγ₁ ?_
  intro i hi
  rw [hu, mul_one]
  exact h i hi


/-- A single ordinary lift contributes its integrated polynomial in the stable range. -/
theorem bigJFixed_lift_integral (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    let integrate : ∀ (M : TopCat.{0}) (v : ℕ), Homology ℚ M v → Polynomial (OrdinaryCohomologyRing M ℂ) → Laur := fun (M : TopCat.{0}) (v : ℕ) (z : Homology ℚ M v)
        (P : Polynomial (OrdinaryCohomologyRing M ℂ)) =>
      ∑ l ∈ P.support, LaurentPolynomial.T (l : ℤ) *
        algebraMap ℂ Laur (mixedKroneckerPairing ℂ M v ((P.coeff l) v) z)
    orig = liftedTorusModObj Y.over →
    ∀ (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ),
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let good := fun (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)) =>
      IsGeometricStableMapBorelStage Y n β s stage
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    let hres := bigJFixed_restrict_action Y b.val n β
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
        let C := ConnectedComponents (StackPoints R.stackOver.X)
    ∀ (incl : ∀ c : C, FixedComponentLocalizationInclusion X R.toOriginalOver c) (c : C),
      let I := incl c
      let F := trivialEquivariantDMStack I.stack I.isDM 1
      let G := F.toStackOver
       ∀ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hcoarse : coarseModuliSpaceDMStack G I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left),
        let A : TopCat.{0} := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver I.isDM π hcoarse
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∀ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        let poly :=
            ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))).prod)
        ∀ (hX : Nonempty (GeometricPoint X₀.toStackOver.X)),
        let E := (bigJFixed_total_restriction b.val b.property X₀ X hres).choose
        let zF : LocalizedTrivialActionBettiIndex 1 I.stack → equivariantChowTotalModule F :=
          fun i => DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup F l) (i.2.1 : ℤ)
            (trivialEquivariantChowLift 1 I.stack I.isDM i.1.2 i.2.1 i.2.2)
        let pushF : equivariantChowTotalModule F →+ equivariantChowTotalModule X :=
          equivariantChowTotalMap F X id (equivariantChowPushforward F X I.equivariant I.proper)
        ∀ (i : LocalizedTrivialActionBettiIndex 1 I.stack) (t : ℕ), ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
          ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
            (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
          good s D → ∀ (Φ : equivariantChowTotalModule X₀ →+ OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ),
          bigJFixed_stage_law D (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
          bigJFixed_shifted_test s t (integrate A (2 * i.2.1)
            (properDMStackBettiCycleClass I.isDM proper π hcoarse i.2.1 i.2.2) poly)
            (Φ (E.symm (pushF (zF i)))) := by
  intro integrate ho ins β hT X₀ good b hres X R C incl c I F G proper U π hcoarse A p cmp ev he poly
    hX E zF pushF i t
  let : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  have hpush : pushF (zF i) = DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X l) (i.2.1 : ℤ)
      (equivariantChowPushforward F X I.equivariant I.proper (i.2.1 : ℤ)
        (trivialEquivariantChowLift 1 I.stack I.isDM i.1.2 i.2.1 i.2.2)) :=
    equivariantChowTotalMap_lof F X id _ _ _
  obtain ⟨w₀, hw, hEq⟩ := bigJFixed_lift_choose b.val b.property X₀ X hres (i.2.1 : ℤ)
    (equivariantChowPushforward F X I.equivariant I.proper (i.2.1 : ℤ)
      (trivialEquivariantChowLift 1 I.stack I.isDM i.1.2 i.2.1 i.2.2))
  have hsymm := (congrArg E.symm hpush).trans hEq
  refine ⟨max (max (X₀.toStackOver.chowDimension - (i.2.1 : ℤ)).toNat
      (X.toStackOver.chowDimension - (i.2.1 : ℤ)).toNat)
      (F.toStackOver.chowDimension - (i.2.1 : ℤ)).toNat, fun s hs D hgood Φ hΦ => ?_⟩
  rw [hsymm]
  have hc : X₀.toStackOver.chowDimension - (i.2.1 : ℤ) < ((s + 1 : ℕ) : ℤ) := by
    have h1 : (X₀.toStackOver.chowDimension - (i.2.1 : ℤ)).toNat ≤ s :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hs)
    omega
  have hc' : X.toStackOver.chowDimension - (i.2.1 : ℤ) < ((s + 1 : ℕ) : ℤ) := by
    have h1 : (X.toStackOver.chowDimension - (i.2.1 : ℤ)).toNat ≤ s :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hs)
    omega
  have hcF : F.toStackOver.chowDimension - (i.2.1 : ℤ) < ((s + 1 : ℕ) : ℤ) := by
    have h1 : (F.toStackOver.chowDimension - (i.2.1 : ℤ)).toNat ≤ s :=
      (le_max_right _ _).trans hs
    omega
  let a₀ := mkStandardStablePair (k := ℂ) (r := 1) (i.2.1 : ℤ) X₀.toStackOver.chowDimension (s+1) hc
  have heq := bigJFixed_stage_model Y n d hd j (orig := orig) s D hgood _ hc
  have hZ : Nonempty (GeometricPoint G.X) := by
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe c
    have hm : y ∈ Set.range (stackPointsMap I.component.left) := by
      rw [isStackConnectedComponentInclusion_range_eq I.isComponent]
      exact hy
    obtain ⟨u, _⟩ := hm
    by_contra h
    exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint G.X h).false u
  have hX' : Nonempty (GeometricPoint X.toStackOver.X) :=
    nonempty_geometricPoint_of_hom
      (coherentActionUnderlyingMap T I.stack F.action X.stack X.action I.equivariant).left hZ
  obtain ⟨d', zD, hpos, hzD, hcover⟩ :=
    bigJFixed_transferred_cycle_data b.val b.property X₀ hX I.stack I.isDM i.1.2 X I.equivariant
      I.proper hZ hX' i.2.1 i.2.2 hres w₀ hw s hc hc' hcF (D.M PUnit.unit) heq
      ((i.2.1+s : ℕ) : ℤ) (Nat.cast_add _ _).symm
  rw [bigJFixed_stage_law_eq] at hΦ
  have hdim₀ : a₀.pair.dimension = s+1 := mkStandardStablePair_rankOne_dimension _ _ _ _
  have hdeg : (i.2.1 : ℤ) + a₀.pair.dimension - 1 = ((i.2.1+s : ℕ) : ℤ) := by omega
  have hval := hΦ (i.2.1 : ℤ) hc heq (i.2.1+s) hdeg w₀ zD hzD
  rw [hval]
  have hgamm := bigJFixed_stage_gamma Y n d hd j (orig := orig) s D hgood
  with_reducible have hfix := bigJFixed_mixed_moment Y n d hd j (orig := orig) ho ins b R incl c proper U π hcoarse he
  with_reducible have hmom := hfix i s hc D hgood heq d' zD hcover
  have hu := bigJFixed_mixed_tests_unit A (2*i.2.1) (properDMStackBettiCycleClass I.isDM proper π hcoarse i.2.1 i.2.2) poly s D
  have hu' := hu (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) (i.2.1+s) zD d' hpos
  with_reducible have hfin := hu' hgamm hmom t
  with_reducible exact hfin

end HodgeAtoms
