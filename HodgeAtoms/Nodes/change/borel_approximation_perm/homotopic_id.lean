module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Homotopy.Basic
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.api
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular TauCeti

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

namespace HodgeAtoms

universe u

local notation "Hβ(" K ":" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

/-- Coordinate permutation on the finite Borel approximation `E_s ×_{ℂˣ} Z`, acting on
the nonzero vector in `ℂ^{s+1} \ {0}` by permuting coordinates via `π` and fixing `Z`. -/
def borelApproximationPerm (Z : Type u) [TopologicalSpace Z] [MulAction ℂˣ Z]
    (s : ℕ) (π : Equiv.Perm (Fin (s + 1))) :
    borelApproximation Z s ⟶ borelApproximation Z s :=
  let permVec : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) →
      Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) := fun v =>
    ⟨fun j => v.val (π j), fun h => v.property (funext fun j => by
      have hj := congrFun h (π.symm j)
      simpa using hj)⟩
  have hcont : Continuous permVec := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact (continuous_apply (π j)).comp continuous_subtypeVal
  TopCat.ofHom
    ⟨Quotient.map' (Prod.map permVec id) fun p q ⟨c, hc⟩ =>
        ⟨c, by
          cases hc
          apply Prod.ext
          · apply Subtype.ext
            funext j
            rfl
          · rfl⟩,
      (hcont.prodMap continuous_id).quotient_map' _⟩

/-- Action of `borelApproximationPerm` on a representative `[v, x]`. -/
theorem borelApproximationPerm_mk (Z : Type u) [TopologicalSpace Z] [MulAction ℂˣ Z]
    (s : ℕ) (π : Equiv.Perm (Fin (s + 1)))
    (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (x : Z) :
    borelApproximationPerm Z s π (TauCeti.BalancedProduct.mk ℂˣ v x) =
      TauCeti.BalancedProduct.mk ℂˣ
        ⟨fun j => v.val (π j), fun h => v.property (funext fun j => by
          have hj := congrFun h (π.symm j)
          simpa using hj)⟩ x := by
  rfl

/-- The identity permutation acts as the identity on `borelApproximation Z s`. -/
theorem borelApproximationPerm_one (Z : Type u) [TopologicalSpace Z] [MulAction ℂˣ Z]
    (s : ℕ) :
    borelApproximationPerm Z s 1 = 𝟙 (borelApproximation Z s) := by
  ext z
  induction z using TauCeti.BalancedProduct.ind with
  | h v x =>
    rw [borelApproximationPerm_mk]
    rfl

/-- Composition of coordinate permutations on `borelApproximation Z s`. -/
theorem borelApproximationPerm_mul (Z : Type u) [TopologicalSpace Z] [MulAction ℂˣ Z]
    (s : ℕ) (π ρ : Equiv.Perm (Fin (s + 1))) :
    borelApproximationPerm Z s (π * ρ) =
      borelApproximationPerm Z s π ≫ borelApproximationPerm Z s ρ := by
  ext z
  induction z using TauCeti.BalancedProduct.ind with
  | h v x =>
    change borelApproximationPerm Z s (π * ρ) (TauCeti.BalancedProduct.mk ℂˣ v x) =
      borelApproximationPerm Z s ρ
        (borelApproximationPerm Z s π (TauCeti.BalancedProduct.mk ℂˣ v x))
    rw [borelApproximationPerm_mk, borelApproximationPerm_mk, borelApproximationPerm_mk]
    rfl

/-- Every coordinate permutation on the finite Borel approximation `E_s ×_{ℂˣ} Z` is
homotopic to the identity map. -/
theorem borelApproximationPerm_homotopic_id (Z : Type u) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) (π : Equiv.Perm (Fin (s + 1))) :
    ContinuousMap.Homotopic (borelApproximationPerm Z s π).hom
      (ContinuousMap.id (borelApproximation Z s)) := by
  -- Helper: descend a continuous `ℂˣ`-equivariant homotopy on `ℂ^{s+1} \ {0}` to `borelApproximation Z s`.
  have hdescend :
      ∀ (F : unitInterval × Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) →
          Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
        (_hFcont : Continuous F)
        (_hFequiv : ∀ (t : unitInterval) (c : ℂˣ) (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)),
          F (t, c • v) = c • F (t, v))
        (f₀ f₁ : C(borelApproximation Z s, borelApproximation Z s))
        (_hf₀ : ∀ v x, f₀ (TauCeti.BalancedProduct.mk ℂˣ v x) =
          TauCeti.BalancedProduct.mk ℂˣ (F (0, v)) x)
        (_hf₁ : ∀ v x, f₁ (TauCeti.BalancedProduct.mk ℂˣ v x) =
          TauCeti.BalancedProduct.mk ℂˣ (F (1, v)) x),
        f₀.Homotopic f₁ := by
    intro F hFcont hFequiv f₀ f₁ hf₀ hf₁
    let G : unitInterval → borelApproximation Z s → borelApproximation Z s := fun t =>
      Quotient.map' (Prod.map (fun v => F (t, v)) id) fun p q ⟨c, hc⟩ =>
        ⟨c, by
          cases hc
          exact Prod.ext (hFequiv t c _).symm rfl⟩
    have hGcont : Continuous (fun p : unitInterval × borelApproximation Z s => G p.1 p.2) := by
      let q : unitInterval × (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Z) →
          unitInterval × borelApproximation Z s :=
        Prod.map id fun p => TauCeti.BalancedProduct.mk ℂˣ p.1 p.2
      have hq : IsOpenQuotientMap q :=
        IsOpenQuotientMap.prodMap IsOpenQuotientMap.id
          (isOpenQuotientMap_balancedProductMk (G := ℂˣ)
            (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (A := Z))
      refine hq.isQuotientMap.continuous_iff.mpr ?_
      show Continuous fun p : unitInterval × (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Z) =>
        TauCeti.BalancedProduct.mk ℂˣ (F (p.1, p.2.1)) p.2.2
      exact continuous_quotient_mk'.comp
        ((hFcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
    exact ⟨{
      toFun := fun p => G p.1 p.2
      continuous_toFun := hGcont
      map_zero_left := fun z => by
        induction z using TauCeti.BalancedProduct.ind with
        | h v x => exact (hf₀ v x).symm
      map_one_left := fun z => by
        induction z using TauCeti.BalancedProduct.ind with
        | h v x => exact (hf₁ v x).symm }⟩
  -- Single transposition `swap a b` (`a ≠ b`) via a 2-step path in `GL₂(ℂ)`.
  have hswap : ∀ (a b : Fin (s + 1)), a ≠ b →
      ContinuousMap.Homotopic (borelApproximationPerm Z s (Equiv.swap a b)).hom
        (ContinuousMap.id (borelApproximation Z s)) := by
    intro a b hab
    let rotRaw : unitInterval × Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) → Fin (s + 1) → ℂ :=
      fun p j =>
        if j = a then ((1 - (p.1 : ℝ)) : ℂ) * p.2.val a + ((p.1 : ℝ) : ℂ) * p.2.val b
        else if j = b then -((p.1 : ℝ) : ℂ) * p.2.val a + ((1 - (p.1 : ℝ)) : ℂ) * p.2.val b
        else p.2.val j
    have hrot_ne : ∀ p, rotRaw p ≠ 0 := by
      intro ⟨t, v⟩ h
      have hpos : (0 : ℝ) < (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by nlinarith
      have hdet : (((1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      have ha : ((1 - (t : ℝ)) : ℂ) * v.val a + ((t : ℝ) : ℂ) * v.val b = 0 := by
        simpa [rotRaw] using congrFun h a
      have hb : -((t : ℝ) : ℂ) * v.val a + ((1 - (t : ℝ)) : ℂ) * v.val b = 0 := by
        simpa [rotRaw, hab.symm] using congrFun h b
      have hva : v.val a = 0 := by
        have hmul : (((1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 : ℝ) : ℂ) * v.val a = 0 := by
          have hlin : (((1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 : ℝ) : ℂ) * v.val a =
              ((1 - (t : ℝ)) : ℂ) * (((1 - (t : ℝ)) : ℂ) * v.val a + ((t : ℝ) : ℂ) * v.val b) -
              ((t : ℝ) : ℂ) * (-((t : ℝ) : ℂ) * v.val a + ((1 - (t : ℝ)) : ℂ) * v.val b) := by
            push_cast
            ring
          rw [hlin, ha, hb]
          ring
        exact (mul_eq_zero.mp hmul).resolve_left hdet
      have hvb : v.val b = 0 := by
        have hmul : (((1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 : ℝ) : ℂ) * v.val b = 0 := by
          have hlin : (((1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 : ℝ) : ℂ) * v.val b =
              ((t : ℝ) : ℂ) * (((1 - (t : ℝ)) : ℂ) * v.val a + ((t : ℝ) : ℂ) * v.val b) +
              ((1 - (t : ℝ)) : ℂ) * (-((t : ℝ) : ℂ) * v.val a + ((1 - (t : ℝ)) : ℂ) * v.val b) := by
            push_cast
            ring
          rw [hlin, ha, hb]
          ring
        exact (mul_eq_zero.mp hmul).resolve_left hdet
      apply v.property
      funext j
      by_cases hja : j = a
      · subst hja; exact hva
      · by_cases hjb : j = b
        · subst hjb; exact hvb
        · simpa [rotRaw, hja, hjb] using congrFun h j
    let rotF : unitInterval × Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) →
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
      fun p => ⟨rotRaw p, hrot_ne p⟩
    have hrotCont : Continuous rotF := by
      have hct : Continuous fun p : unitInterval × Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) =>
          ((p.1 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
      have hcc (j : Fin (s + 1)) :
          Continuous fun p : unitInterval × Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) =>
            p.2.val j :=
        (continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd)
      refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
      show Continuous fun p : unitInterval × Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) => rotRaw p j
      dsimp only [rotRaw]
      split_ifs
      · exact ((continuous_const.sub hct).mul (hcc a)).add (hct.mul (hcc b))
      · exact ((hct.neg).mul (hcc a)).add ((continuous_const.sub hct).mul (hcc b))
      · exact hcc j
    have hrotEquiv : ∀ (t : unitInterval) (c : ℂˣ) (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)),
        rotF (t, c • v) = c • rotF (t, v) := by
      intro t c v
      apply Subtype.ext
      funext j
      show rotRaw (t, c • v) j = (c : ℂ) * rotRaw (t, v) j
      dsimp only [rotRaw]
      split_ifs
      · change ((1 - (t : ℝ)) : ℂ) * ((c : ℂ) * v.val a) + ((t : ℝ) : ℂ) * ((c : ℂ) * v.val b) =
          (c : ℂ) * (((1 - (t : ℝ)) : ℂ) * v.val a + ((t : ℝ) : ℂ) * v.val b)
        ring
      · change -((t : ℝ) : ℂ) * ((c : ℂ) * v.val a) + ((1 - (t : ℝ)) : ℂ) * ((c : ℂ) * v.val b) =
          (c : ℂ) * (-((t : ℝ) : ℂ) * v.val a + ((1 - (t : ℝ)) : ℂ) * v.val b)
        ring
      · rfl
    -- Midpoint map `fMid`: `[v, x] ↦ [rotF (1, v), x]`
    let fMid : C(borelApproximation Z s, borelApproximation Z s) :=
      ⟨Quotient.map' (Prod.map (fun v => rotF (1, v)) id) fun p q ⟨c, hc⟩ =>
          ⟨c, by cases hc; exact Prod.ext (hrotEquiv 1 c _).symm rfl⟩,
        ((hrotCont.comp (continuous_const.prodMk continuous_id)).prodMap
          continuous_id).quotient_map' _⟩
    have h1 : (ContinuousMap.id (borelApproximation Z s)).Homotopic fMid := by
      refine hdescend rotF hrotCont hrotEquiv (ContinuousMap.id _) fMid (fun v x => ?_) (fun v x => rfl)
      show TauCeti.BalancedProduct.mk ℂˣ v x = TauCeti.BalancedProduct.mk ℂˣ (rotF (0, v)) x
      congr 1
      apply Subtype.ext
      funext j
      show v.val j = rotRaw (0, v) j
      dsimp only [rotRaw]
      split_ifs with hja hjb
      · subst hja; simp
      · subst hjb; simp
      · rfl
    -- Step 2: rotate coordinate `b` by `e^{i π t}` to undo the minus sign on `b`.
    let phaseRaw : unitInterval × Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) → Fin (s + 1) → ℂ :=
      fun p j =>
        if j = b then Complex.exp (((Real.pi * (p.1 : ℝ) : ℝ) : ℂ) * Complex.I) * rotRaw (1, p.2) b
        else rotRaw (1, p.2) j
    have hphase_ne : ∀ p, phaseRaw p ≠ 0 := by
      intro ⟨t, v⟩ h
      apply hrot_ne (1, v)
      funext j
      by_cases hjb : j = b
      · subst hjb
        have h0 : Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) * rotRaw (1, v) j = 0 := by
          simpa [phaseRaw] using congrFun h j
        exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
      · simpa [phaseRaw, hjb] using congrFun h j
    let phaseF : unitInterval × Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) →
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
      fun p => ⟨phaseRaw p, hphase_ne p⟩
    have hphaseCont : Continuous phaseF := by
      refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
      show Continuous fun p : unitInterval × Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) => phaseRaw p j
      dsimp only [phaseRaw]
      split_ifs
      · have hrotb : Continuous fun p : unitInterval × Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) =>
            rotRaw (1, p.2) b :=
          (continuous_apply b).comp
            (continuous_subtypeVal.comp (hrotCont.comp (continuous_const.prodMk continuous_snd)))
        exact (Complex.continuous_exp.comp (by fun_prop)).mul hrotb
      · exact (continuous_apply j).comp
          (continuous_subtypeVal.comp (hrotCont.comp (continuous_const.prodMk continuous_snd)))
    have hphaseEquiv : ∀ (t : unitInterval) (c : ℂˣ) (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)),
        phaseF (t, c • v) = c • phaseF (t, v) := by
      intro t c v
      apply Subtype.ext
      funext j
      have hrot1 : rotRaw (1, c • v) j = (c : ℂ) * rotRaw (1, v) j :=
        congrFun (congrArg Subtype.val (hrotEquiv 1 c v)) j
      show phaseRaw (t, c • v) j = (c : ℂ) * phaseRaw (t, v) j
      dsimp only [phaseRaw]
      split_ifs with hjb
      · subst hjb
        rw [hrot1]
        ring
      · exact hrot1
    have h2 : fMid.Homotopic (borelApproximationPerm Z s (Equiv.swap a b)).hom := by
      refine hdescend phaseF hphaseCont hphaseEquiv fMid
        (borelApproximationPerm Z s (Equiv.swap a b)).hom (fun v x => ?_) (fun v x => ?_)
      · show TauCeti.BalancedProduct.mk ℂˣ (rotF (1, v)) x =
          TauCeti.BalancedProduct.mk ℂˣ (phaseF (0, v)) x
        congr 1
        apply Subtype.ext
        funext j
        show rotRaw (1, v) j = phaseRaw (0, v) j
        dsimp only [phaseRaw]
        split_ifs with hjb
        · subst hjb; simp
        · rfl
      · rw [borelApproximationPerm_mk]
        congr 1
        apply Subtype.ext
        funext j
        show v.val (Equiv.swap a b j) = phaseRaw (1, v) j
        dsimp only [phaseRaw, rotRaw]
        by_cases hja : j = a
        · subst hja
          simp [hab, Equiv.swap_apply_left]
        · by_cases hjb : j = b
          · subst hjb
            simp [hab.symm, Equiv.swap_apply_right, Complex.exp_pi_mul_I]
          · simp [hja, hjb, Equiv.swap_apply_of_ne_of_ne hja hjb]
    exact (h1.trans h2).symm
  -- Induction on `π` as a product of transpositions.
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    rw [borelApproximationPerm_one]
    exact ContinuousMap.Homotopic.refl _
  | swap_mul ρ a b hab ih =>
    rw [borelApproximationPerm_mul]
    exact ih.comp (hswap a b hab)

/-- Any coordinate permutation on `borelApproximation Z s` induces the identity on singular
cohomology. -/
theorem borelApproximationPerm_singularCohomologyMap (Z : Type u) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) (π : Equiv.Perm (Fin (s + 1)))
    {C : Type*} [Category C] [Limits.HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (q : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (borelApproximationPerm Z s π) q =
      𝟙 _ := by
  have h := (borelApproximationPerm_homotopic_id Z s π).some
  have heq := TopCat.Homotopy.congr_singularCohomologyMap
    (f := borelApproximationPerm Z s π) (g := 𝟙 (borelApproximation Z s)) h R k M q
  exact heq.trans (TopCat.singularCohomologyMap_id (borelApproximation Z s) q)

/-- Any coordinate permutation on `borelApproximation Z s` induces the identity on the
ordinary singular cohomology ring. -/
theorem borelApproximationPerm_ordinaryCohomologyPullback (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) (π : Equiv.Perm (Fin (s + 1)))
    (K : Type) [CommRing K] (α : OrdinaryCohomologyRing (borelApproximation Z s) K) :
    ordinaryCohomologyPullback K (borelApproximationPerm Z s π).hom α = α := by
  refine DirectSum.induction_on α (map_zero _) (fun q x => ?_) (fun a b ha hb => by
    rw [map_add, ha, hb])
  change ordinaryCohomologyPullback K (borelApproximationPerm Z s π).hom
      (DirectSum.lof K ℕ (fun r => ↥((borelApproximation Z s).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) r)) q x) =
    DirectSum.lof K ℕ (fun r => ↥((borelApproximation Z s).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) r)) q x
  rw [HodgeAtoms.Stack.ordinaryCohomologyPullback_lof]
  rw [borelApproximationPerm_singularCohomologyMap]
  rfl

/-- Any coordinate permutation on `borelApproximation Z s` induces the identity on singular
homology. -/
theorem borelApproximationPerm_homologyMap (Z : Type u) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) (π : Equiv.Perm (Fin (s + 1)))
    (R : Type u) [CommRing R] (q : ℕ) :
    homologyMap R q (borelApproximationPerm Z s π) = LinearMap.id := by
  have h := (borelApproximationPerm_homotopic_id Z s π).some
  have heq := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := borelApproximationPerm Z s π) (g := 𝟙 (borelApproximation Z s)) h
    (ModuleCat.of R R) q
  exact (congrArg ModuleCat.Hom.hom heq).trans
    (homologyMap_id R (borelApproximation Z s) q)

/-- Postcomposing the base projection of a virtual Borel pushforward with a coordinate
permutation on the finite Borel approximation of a point does not change the pushforward. -/
theorem virtualBorelPushforward_comp_borelApproximationPerm
    (K : Type) [CommRing K] {X : TopCat.{0}} (s v : ℕ)
    [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s)]
    (orientation : TauCeti.HomologicalOrientation (borelApproximation PUnit s)
      (Fin (2 * s) → ℝ) (2 * s))
    (p : X ⟶ borelApproximation PUnit s) (π : Equiv.Perm (Fin (s + 1)))
    (virtualClass : Homology K X v) (α : DirectSum ℕ (Hβ(K : X))) :
    virtualBorelPushforward K (2 * s) v orientation
        (p ≫ borelApproximationPerm PUnit s π) virtualClass α =
      virtualBorelPushforward K (2 * s) v orientation p virtualClass α := by
  rw [virtualBorelPushforward_apply, virtualBorelPushforward_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have hhom : homologyMap K (v - j) (p ≫ borelApproximationPerm PUnit s π) =
        homologyMap K (v - j) p := by
      rw [homologyMap_comp, borelApproximationPerm_homologyMap, LinearMap.id_comp]
    rw [hhom]
  · rfl

end HodgeAtoms
