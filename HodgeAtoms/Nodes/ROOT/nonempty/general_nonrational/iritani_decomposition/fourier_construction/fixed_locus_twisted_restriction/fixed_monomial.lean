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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_integral
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.monomial
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap_public.equivariantChowProperCap
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.original_parameter
import TauCeti.Algebra.Polynomial.Laurent.Coeff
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

/-- The shifted test for one character monomial coefficient, from the base-lift
computation and the character integral for the covering coordinate. -/
theorem bigJFixed_fixed_monomial (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    ∀ (integrate : ∀ (M : TopCat.{0}) (v : ℕ), Homology ℚ M v →
      Polynomial (OrdinaryCohomologyRing M ℂ) → Laur)
    (ho : orig = liftedTorusModObj Y.over)
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ),
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let good := fun (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)) =>
      IsGeometricStableMapBorelStage Y n β s stage
    ∀ (b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b}),
    let hres := bigJFixed_restrict_action Y b.val n β
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* LaurentPolynomial ℂ)
          (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
    ∀ (u : ℂˣ) (hu : coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
        (equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1))) =
        (u : ℂ) • LaurentPolynomial.T 1),
        ∀ (incl : ∀ c : ConnectedComponents (StackPoints R.stackOver.X),
          FixedComponentLocalizationInclusion X R.toOriginalOver c)
        (c : ConnectedComponents (StackPoints R.stackOver.X)),
    let I := incl c
    let F := trivialEquivariantDMStack I.stack I.isDM 1
    ∀ (s₀ : Finset (LocalizedTrivialActionBettiIndex 1 I.stack))
        (a : LocalizedTrivialActionBettiIndex 1 I.stack → EquivariantChowCoefficients.{0} 1)
        (term : Laur)
        (hproper : dmFiniteTypeProperStacks.IsProperStack F.toStackOver)
        (U : Over (AlgSpace.ofScheme.obj S))
        (piF : StackOver.Hom F.toStackOver (StackOver.ofAlgSpace U))
        (hcoarse : coarseModuliSpaceDMStack F.toStackOver I.isDM.1 I.isDM.2.1 I.isDM.2.2
          U.left piF.left)
        (polyF : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj U) ℂ)),
    (term = ∑ i ∈ s₀, coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
        (a i)) *
      integrate (complexAlgebraicSpaceRealization.obj U) (2 * i.2.1)
        (properDMStackBettiCycleClass I.isDM hproper piF hcoarse i.2.1 i.2.2) polyF) →
    let zF : LocalizedTrivialActionBettiIndex 1 I.stack → equivariantChowTotalModule F :=
      fun i => DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup F l) (i.2.1 : ℤ)
        (trivialEquivariantChowLift 1 I.stack I.isDM i.1.2 i.2.1 i.2.2)
    let pushF : equivariantChowTotalModule F →+ equivariantChowTotalModule X :=
      equivariantChowTotalMap F X id
        (equivariantChowPushforward F X I.equivariant I.proper)
    ∀ (hX : Nonempty (GeometricPoint X₀.toStackOver.X)),
    let E := (bigJFixed_total_restriction b.val b.property X₀ X hres).choose
    ∀ (hbase : ∀ (i : LocalizedTrivialActionBettiIndex 1 I.stack) (t' : ℕ), ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
      good s D → ∀ (Φ : equivariantChowTotalModule X₀ →+ OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ), bigJFixed_stage_law D
        (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
      bigJFixed_shifted_test s t' (integrate (complexAlgebraicSpaceRealization.obj U) (2 * i.2.1)
        (properDMStackBettiCycleClass I.isDM hproper piF hcoarse i.2.1 i.2.2) polyF)
        (Φ (E.symm (pushF (zF i))))),
    ∀ (i : LocalizedTrivialActionBettiIndex 1 I.stack) (k : Fin 1 → ℕ) (t' : ℕ),
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
    good s D → ∀ (Φ : equivariantChowTotalModule X₀ →+ OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ), bigJFixed_stage_law D
      (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
    bigJFixed_shifted_test s t' (coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
        (characterTowerMonomial k)) * integrate (complexAlgebraicSpaceRealization.obj U) (2 * i.2.1)
        (properDMStackBettiCycleClass I.isDM hproper piF hcoarse i.2.1 i.2.2) polyF)
      (Φ (E.symm (pushF (equivariantOpCap F
        (equivariantChowCoefficientMap F (characterTowerMonomial k)) (zF i))))) := by
  intro integrate ho ins β hT X₀ good b hres X R coeff χ hb hc u hu incl c I F s₀ a term hproper U piF
    hcoarse polyF hterm zF pushF hX E hbase i k t'
  letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let wF : LocalizedTrivialActionBettiIndex 1 I.stack → Laur :=
    fun i => integrate (complexAlgebraicSpaceRealization.obj U) (2 * i.2.1)
      (properDMStackBettiCycleClass I.isDM hproper piF hcoarse i.2.1 i.2.2) polyF
  have linear {V : Type 1} {W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V]
      [Module ℂ W] (f : V →+ W) (q : ℚ) (y : V) : f (q • y) = (q : ℂ) • f y := by
    let : Module ℚ W := Module.compHom W (algebraMap ℚ ℂ)
    rw [map_rat_smul]
    change (algebraMap ℚ ℂ q) • f y = _
    exact congrArg (fun z : ℂ => z • f y) (by simpa using map_ratCast (algebraMap ℚ ℂ) q)
  let g : EquivariantChowCoefficients.{0} 1 :=
    equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
  have hmk' : ∀ m : ℕ, characterTowerMonomial (fun _ : Fin 1 => m) = g ^ m := by
    intro m
    induction m with
    | zero =>
      rw [characterTowerMonomial_zero, pow_zero]
    | succ m ih =>
      have hfun : (fun _ : Fin 1 => m + 1) = Function.update (fun _ : Fin 1 => m) 0 (m + 1) := by
        funext j
        by_cases hj : j = 0
        · subst hj
          rw [Function.update_self]
        · exact (hj (Subsingleton.elim j 0)).elim
      calc characterTowerMonomial (fun _ : Fin 1 => m + 1)
          = equivariantChowCharacterGenerator (r := 1)
              (Finsupp.single (ULift.up (0 : Fin 1).rev) 1) *
            characterTowerMonomial (fun _ : Fin 1 => m) := by
            rw [hfun, characterTowerMonomial_update]
        _ = g * g ^ m := by
          rw [ih]
          congr 1 <;> rfl
        _ = g ^ (m + 1) := by rw [pow_succ']
  have hmk : characterTowerMonomial k = g ^ (k 0) := by
    have hk : k = fun _ : Fin 1 => k 0 := by
      funext j
      rw [Subsingleton.elim j 0]
    rw [hk]
    exact hmk' (k 0)
  obtain ⟨N1, hN1⟩ := hbase i (t' + k 0)
  obtain ⟨a, ha, htrans⟩ := bigJFixed_character_transport b.val b.property X₀ X hres coeff χ u
    (k 0) hb hc hu
  obtain ⟨N0, hN0⟩ := bigJFixed_original_parameter Y n d hd j (orig := orig) ho ins hX (k 0)
    (E.symm (pushF (zF i)))
  refine ⟨max N1 N0, fun s hs D hD Φ hΦ => ?_⟩
  have hb1 := hN1 s ((le_max_left N1 N0).trans hs) D hD Φ hΦ
  have hb0 := hN0 s ((le_max_right N1 N0).trans hs) D hD Φ hΦ
  have hcap : pushF (equivariantOpCap F (equivariantChowCoefficientMap F (g ^ (k 0))) (zF i))
      = ((equivariantOpCap X (equivariantChowCoefficientMap X g)) ^ (k 0)) (pushF (zF i)) := by
    have h := equivariantChowProperCap F X I.equivariant I.proper
      (equivariantChowCoefficientMap X (g ^ (k 0))) (zF i)
    rw [equivariantChowCoefficientMap_pullback] at h
    calc pushF (equivariantOpCap F (equivariantChowCoefficientMap F (g ^ (k 0))) (zF i))
        = equivariantOpCap X (equivariantChowCoefficientMap X (g ^ (k 0))) (pushF (zF i)) :=
          h.symm
      _ = ((equivariantOpCap X (equivariantChowCoefficientMap X g)) ^ (k 0)) (pushF (zF i)) := by
          rw [map_pow (equivariantChowCoefficientMap X) g (k 0),
            map_pow (equivariantOpCap X) (equivariantChowCoefficientMap X g) (k 0)]
  have hPhi1 : Φ (E.symm (((equivariantOpCap X (equivariantChowCoefficientMap X g)) ^ (k 0))
        (pushF (zF i)))) =
      (u : ℂ) ^ (k 0) • (borelStageRestriction PUnit.{1} s
        (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ (k 0))) *
          Φ (E.symm (pushF (zF i)))) := by
    calc Φ (E.symm (((equivariantOpCap X (equivariantChowCoefficientMap X g)) ^ (k 0))
          (pushF (zF i))))
        = Φ ((a : ℚ) ^ (k 0) •
            (((equivariantOpCap X₀ (equivariantChowCoefficientMap X₀ g)) ^ (k 0))
              (E.symm (pushF (zF i))))) := by
          have ht := htrans (pushF (zF i))
          exact congrArg Φ ht
      _ = (((a : ℚ) ^ (k 0) : ℚ) : ℂ) •
            Φ (((equivariantOpCap X₀ (equivariantChowCoefficientMap X₀ g)) ^ (k 0))
              (E.symm (pushF (zF i)))) :=
          linear Φ ((a : ℚ) ^ (k 0)) _
      _ = (u : ℂ) ^ (k 0) • (borelStageRestriction PUnit.{1} s
            (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ (k 0))) *
              Φ (E.symm (pushF (zF i)))) := by
          rw [Rat.cast_pow, ha]
          exact congrArg ((u : ℂ) ^ (k 0) • ·) hb0
  rw [hmk, hcap, hPhi1]
  rw [bigJFixed_shifted_test_eq] at hb1 ⊢
  have hcoeff : coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (g ^ (k 0)))
      = ((u : ℂ) • LaurentPolynomial.T 1) ^ (k 0) := by
    rw [map_pow, map_pow, hu]
  rw [hcoeff]
  have halg : LaurentPolynomial.T (t' : ℤ) * (((u : ℂ) • LaurentPolynomial.T (1 : ℤ)) ^ (k 0) * wF i)
      = ((u : ℂ) ^ (k 0)) • (LaurentPolynomial.T ((t' + k 0 : ℕ) : ℤ) * wF i) := by
    rw [smul_pow]
    simp only [LaurentPolynomial.T_pow, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add,
      Nat.cast_add, mul_one]
  rw [halg]
  have htrunc : LaurentPolynomial.trunc (((u : ℂ) ^ (k 0)) •
      (LaurentPolynomial.T ((t' + k 0 : ℕ) : ℤ) * wF i))
      = ((u : ℂ) ^ (k 0)) • LaurentPolynomial.trunc
        (LaurentPolynomial.T ((t' + k 0 : ℕ) : ℤ) * wF i) := by
    ext n
    simp [LaurentPolynomial.coeff_trunc]
  rw [htrunc, map_smul, map_smul, hb1]
  have hpow : borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
      (Polynomial.X ^ (t' + k 0)))
      = borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
          (Polynomial.X ^ t')) *
        borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
          (Polynomial.X ^ (k 0))) := by
    rw [pow_add, map_mul, borelStageRestriction_mul]
  rw [hpow]
  simp only [mul_smul_comm, mul_assoc]

end HodgeAtoms
