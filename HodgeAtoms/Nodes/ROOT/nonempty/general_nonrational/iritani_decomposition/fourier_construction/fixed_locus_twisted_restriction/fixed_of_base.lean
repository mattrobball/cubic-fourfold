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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_monomial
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
/-- Assemble the fixed integral from the base-lift computation on a single
proper fixed component, by monomial extension in the coefficients and summation. -/
theorem bigJFixed_fixed_of_base (Y : SmoothProjectiveComplexVariety)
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
    ∀ (t : ℕ),
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
    good s D → ∀ (Φ : equivariantChowTotalModule X₀ →+ OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ), bigJFixed_stage_law D
      (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
    bigJFixed_shifted_test s t term
      (Φ (E.symm (bigJFixed_lifted_sum X I.stack I.isDM I.equivariant I.proper s₀ a))) := by
  intro integrate ho ins β hT X₀ good b hres X R coeff χ hb hc incl c I F s₀ a term hproper U piF
    hcoarse polyF hterm zF pushF hX E hbase t
  letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let wF : LocalizedTrivialActionBettiIndex 1 I.stack → Laur :=
    fun i => integrate (complexAlgebraicSpaceRealization.obj U) (2 * i.2.1)
      (properDMStackBettiCycleClass I.isDM hproper piF hcoarse i.2.1 i.2.2) polyF
  have hterm' : term = ∑ i ∈ s₀, coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
      (a i)) * wF i := hterm
  have hlift0 : bigJFixed_lifted_sum X I.stack I.isDM I.equivariant I.proper s₀ a =
      pushF (∑ i ∈ s₀, equivariantOpCap F (equivariantChowCoefficientMap F (a i)) (zF i)) :=
    bigJFixed_lifted_sum_eq X I.stack I.isDM I.equivariant I.proper s₀ a
  have hlift : bigJFixed_lifted_sum X I.stack I.isDM I.equivariant I.proper s₀ a =
      ∑ i ∈ s₀, pushF (equivariantOpCap F (equivariantChowCoefficientMap F (a i)) (zF i)) := by
    rw [hlift0, map_sum]
  have linear0 {V : Type 1} {W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V]
      [Module ℂ W] (f : V →+ W) (q : ℚ) (y : V) : f (q • y) = (q : ℂ) • f y := by
    let : Module ℚ W := Module.compHom W (algebraMap ℚ ℂ)
    rw [map_rat_smul]
    change (algebraMap ℚ ℂ q) • f y = _
    exact congrArg (fun z : ℂ => z • f y) (by simpa using map_ratCast (algebraMap ℚ ℂ) q)
  have linear1 {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V]
      [Module ℂ W] (f : V →+ W) (q : ℚ) (y : V) : f (q • y) = (q : ℂ) • f y := by
    let : Module ℚ W := Module.compHom W (algebraMap ℚ ℂ)
    rw [map_rat_smul]
    change (algebraMap ℚ ℂ q) • f y = _
    exact congrArg (fun z : ℂ => z • f y) (by simpa using map_ratCast (algebraMap ℚ ℂ) q)
  let g : EquivariantChowCoefficients.{0} 1 :=
    equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
  obtain ⟨u, hu⟩ := bigJFixed_character_ratio coeff χ (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    (by simp) hc
  have hmono : ∀ (i : LocalizedTrivialActionBettiIndex 1 I.stack) (k : Fin 1 → ℕ) (t' : ℕ),
      ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
      good s D → ∀ (Φ : equivariantChowTotalModule X₀ →+ OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ), bigJFixed_stage_law D
        (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
      bigJFixed_shifted_test s t' (coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (characterTowerMonomial k)) * wF i)
        (Φ (E.symm (pushF (equivariantOpCap F
          (equivariantChowCoefficientMap F (characterTowerMonomial k)) (zF i))))) :=
    fun i k t' => bigJFixed_fixed_monomial Y n d hd j (orig := orig) integrate ho ins b R coeff χ hb hc u hu incl c s₀ a term hproper U piF hcoarse polyF hterm hX hbase i k t'
  have hspan : ∀ (i : LocalizedTrivialActionBettiIndex 1 I.stack) (_hi : i ∈ s₀) (t' : ℕ),
      ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
      good s D → ∀ (Φ : equivariantChowTotalModule X₀ →+ OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ), bigJFixed_stage_law D
        (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
      bigJFixed_shifted_test s t' (coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (a i)) * wF i)
        (Φ (E.symm (pushF (equivariantOpCap F (equivariantChowCoefficientMap F (a i)) (zF i))))) := by
    intro i hi t'
    obtain ⟨m0, hm0⟩ := characterMonomial_span s₀ a
    have key : ∀ c ∈ Submodule.span ℚ
        {x | ∃ k : Fin 1 → ℕ, (∀ j, k j ≤ m0) ∧ x = characterTowerMonomial k},
        ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
        ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
          (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
        good s D → ∀ (Φ : equivariantChowTotalModule X₀ →+ OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ), bigJFixed_stage_law D
          (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
        bigJFixed_shifted_test s t' (coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
            c) * wF i)
          (Φ (E.symm (pushF (equivariantOpCap F (equivariantChowCoefficientMap F c) (zF i))))) := by
      intro c hc
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨k, _hk, rfl⟩ := hc
        exact hmono i k t'
      | zero =>
        refine ⟨0, fun s _hs D _hD Φ _hΦ => ?_⟩
        simp [bigJFixed_shifted_test_eq]
      | add x y _hx _hy ihx ihy =>
        obtain ⟨Nx, hNx⟩ := ihx
        obtain ⟨Ny, hNy⟩ := ihy
        refine ⟨max Nx Ny, fun s hs D hD Φ hΦ => ?_⟩
        have hx := hNx s ((le_max_left Nx Ny).trans hs) D hD Φ hΦ
        have hy := hNy s ((le_max_right Nx Ny).trans hs) D hD Φ hΦ
        rw [bigJFixed_shifted_test_eq] at hx hy ⊢
        have hcoeff : coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (x + y)) * wF i
            = coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) x) * wF i +
              coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) y) * wF i := by
          rw [map_add, map_add, add_mul]
        have hcap : equivariantOpCap F (equivariantChowCoefficientMap F (x + y)) (zF i)
            = equivariantOpCap F (equivariantChowCoefficientMap F x) (zF i) +
              equivariantOpCap F (equivariantChowCoefficientMap F y) (zF i) := by
          rw [map_add, map_add, LinearMap.add_apply]
        rw [hcoeff, hcap, map_add, map_add, map_add, mul_add, map_add, map_add, map_add, mul_add, hx, hy]
      | smul q x _hx ihx =>
        obtain ⟨Nx, hNx⟩ := ihx
        refine ⟨Nx, fun s hs D hD Φ hΦ => ?_⟩
        have hx := hNx s hs D hD Φ hΦ
        rw [bigJFixed_shifted_test_eq] at hx ⊢
        have hcoeff : coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (q • x))
            = (q : ℂ) • coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) x) :=
          linear1 ((coeff.comp (algebraMap (EquivariantChowCoefficients.{0} 1)
            (Localization (equivariantChowDenominators.{0} 1)))).toAddMonoidHom) q x
        have hcap : equivariantOpCap F (equivariantChowCoefficientMap F (q • x)) (zF i)
            = q • equivariantOpCap F (equivariantChowCoefficientMap F x) (zF i) := by
          simp [map_rat_smul]
        rw [hcoeff, hcap]
        simp only [map_rat_smul]
        rw [linear0 Φ q]
        have htermq : LaurentPolynomial.T (t' : ℤ) *
            ((q : ℂ) • coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) x) * wF i)
            = (q : ℂ) • (LaurentPolynomial.T (t' : ℤ) *
              (coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) x) * wF i)) := by
          rw [smul_mul_assoc, mul_smul_comm]
        rw [htermq]
        have htruncq : LaurentPolynomial.trunc ((q : ℂ) • (LaurentPolynomial.T (t' : ℤ) *
            (coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) x) * wF i)))
            = (q : ℂ) • LaurentPolynomial.trunc (LaurentPolynomial.T (t' : ℤ) *
              (coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) x) * wF i)) := by
          ext n
          simp [LaurentPolynomial.coeff_trunc]
        rw [htruncq, map_smul, map_smul, hx, mul_smul_comm]
    exact key (a i) (hm0 i hi)
  choose Ni hNi using fun i hi => hspan i hi t
  refine ⟨s₀.sup (fun i => if h : i ∈ s₀ then Ni i h else 0), fun s hs D hD Φ hΦ => ?_⟩
  rw [hterm', hlift]
  rw [bigJFixed_shifted_test_eq]
  rw [Finset.mul_sum, map_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : Ni i hi ≤ s₀.sup (fun i => if h : i ∈ s₀ then Ni i h else 0) := by
    have h := Finset.le_sup (s := s₀) (f := fun i => if h : i ∈ s₀ then Ni i h else 0) hi
    rwa [dif_pos hi] at h
  have hNi' := hNi i hi s (hle.trans hs) D hD Φ hΦ
  rwa [bigJFixed_shifted_test_eq] at hNi'


end HodgeAtoms
