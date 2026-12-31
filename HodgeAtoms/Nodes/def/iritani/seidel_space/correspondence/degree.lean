module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.integral_degree
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreGrading
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.SeidelFibreCohomology
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibrePullback
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift_existsUnique
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.restriction_pair
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_loop
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport_degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.cohomology_api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Polynomial.Roots

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-! ## A projection helper for pullback-stable components

If the pullback of a class `x` along a torus-equivariant map has pure degree `w`, then the
pullback of the degree-`w` homogeneous component of `x` agrees with the pullback of the whole
class. -/

/-- The pullback of a class whose pullback has pure degree `w` depends only on the degree-`w`
homogeneous component. -/
theorem torusBorelPullback_decompose_eq {ι κ Y Z : Type} [Finite ι] [Finite κ]
    [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction (ι → ℂˣ) Y] [MulAction (κ → ℂˣ) Z]
    [ContinuousSMul (ι → ℂˣ) Y] [ContinuousSMul (κ → ℂˣ) Z]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y)
    (w : ℤ) (x : torusBorelCohomology κ Z)
    [DirectSum.Decomposition (torusBorelDegree κ Z)]
    (hx : torusBorelPullback φ hφ f hf x ∈ torusBorelDegree ι Y w) :
    torusBorelPullback φ hφ f hf
      ((DirectSum.decompose (torusBorelDegree κ Z) x w : torusBorelDegree κ Z w) :
        torusBorelCohomology κ Z) = torusBorelPullback φ hφ f hf x := by
  classical
  letI := (torusBorelDegree_isInternal ι Y).chooseDecomposition
  have hxcomp : ∀ u : ℤ, ((DirectSum.decompose (torusBorelDegree κ Z) x u :
      torusBorelDegree κ Z u) : torusBorelCohomology κ Z) ∈ torusBorelDegree κ Z u :=
    fun u => (DirectSum.decompose (torusBorelDegree κ Z) x u).2
  have hT : ∀ u : ℤ, torusBorelPullback φ hφ f hf
      ((DirectSum.decompose (torusBorelDegree κ Z) x u :
        torusBorelDegree κ Z u) : torusBorelCohomology κ Z) ∈ torusBorelDegree ι Y u :=
    fun u => torusBorelPullback_mem_torusBorelDegree φ hφ f hf (hxcomp u)
  have hsum_x : x = ∑ u ∈ (DirectSum.decompose (torusBorelDegree κ Z) x).support,
      ((DirectSum.decompose (torusBorelDegree κ Z) x u :
        torusBorelDegree κ Z u) : torusBorelCohomology κ Z) :=
    (DirectSum.sum_support_decompose (torusBorelDegree κ Z) x).symm
  have hpull : torusBorelPullback φ hφ f hf x =
      ∑ u ∈ (DirectSum.decompose (torusBorelDegree κ Z) x).support,
        torusBorelPullback φ hφ f hf
          ((DirectSum.decompose (torusBorelDegree κ Z) x u :
            torusBorelDegree κ Z u) : torusBorelCohomology κ Z) := by
    conv_lhs => rw [hsum_x]
    rw [map_sum]
  -- The degree-`w` component of the pullback is the pullback of the degree-`w` component.
  have hR' : DirectSum.decompose (torusBorelDegree ι Y)
        (torusBorelPullback φ hφ f hf x) w =
      DirectSum.decompose (torusBorelDegree ι Y)
        (torusBorelPullback φ hφ f hf
          ((DirectSum.decompose (torusBorelDegree κ Z) x w :
            torusBorelDegree κ Z w) : torusBorelCohomology κ Z)) w := by
    have hdecomp : ∀ u ∈ (DirectSum.decompose (torusBorelDegree κ Z) x).support,
        DirectSum.decompose (torusBorelDegree ι Y)
          (torusBorelPullback φ hφ f hf
            ((DirectSum.decompose (torusBorelDegree κ Z) x u :
              torusBorelDegree κ Z u) : torusBorelCohomology κ Z)) =
        DirectSum.of (fun i => ↥(torusBorelDegree ι Y i)) u
          (⟨torusBorelPullback φ hφ f hf
            ((DirectSum.decompose (torusBorelDegree κ Z) x u :
              torusBorelDegree κ Z u) : torusBorelCohomology κ Z), hT u⟩ :
            torusBorelDegree ι Y u) :=
      fun u _ => DirectSum.decompose_of_mem (torusBorelDegree ι Y) (hT u)
    rw [hpull, DirectSum.decompose_sum, DFinsupp.finsetSum_apply]
    by_cases hwmem : w ∈ (DirectSum.decompose (torusBorelDegree κ Z) x).support
    · refine Finset.sum_eq_single w (fun u hu huw => ?_) (fun hw' => ?_)
      · rw [hdecomp u hu]
        exact DirectSum.of_eq_of_ne u w _ (Ne.symm huw)
      · exact absurd hwmem hw'
    · have h2 : (DirectSum.decompose (torusBorelDegree κ Z) x) w = 0 :=
        DFinsupp.notMem_support_iff.mp hwmem
      have h3 : ((DirectSum.decompose (torusBorelDegree κ Z) x w :
          torusBorelDegree κ Z w) : torusBorelCohomology κ Z) = 0 :=
        congrArg Subtype.val h2
      have hTw : torusBorelPullback φ hφ f hf
          ((DirectSum.decompose (torusBorelDegree κ Z) x w :
            torusBorelDegree κ Z w) : torusBorelCohomology κ Z) = 0 := by
        rw [h3, map_zero]
      have hzero : (DirectSum.decompose (torusBorelDegree ι Y)
          (torusBorelPullback φ hφ f hf
            ((DirectSum.decompose (torusBorelDegree κ Z) x w :
              torusBorelDegree κ Z w) : torusBorelCohomology κ Z))) w = 0 := by
        rw [hTw]
        simp
      have hsum0 : ∑ u ∈ (DirectSum.decompose (torusBorelDegree κ Z) x).support,
          (DirectSum.decompose (torusBorelDegree ι Y)
            (torusBorelPullback φ hφ f hf
              ((DirectSum.decompose (torusBorelDegree κ Z) x u :
                torusBorelDegree κ Z u) : torusBorelCohomology κ Z))) w = 0 := by
        refine Finset.sum_eq_zero (fun u hu => ?_)
        have hwu : w ≠ u := by
          intro h
          apply hwmem
          rwa [← h] at hu
        rw [hdecomp u hu]
        exact DirectSum.of_eq_of_ne u w _ hwu
      rw [hsum0, hzero]
  have hcoe := congrArg Subtype.val hR'
  rw [DirectSum.decompose_of_mem_same (torusBorelDegree ι Y) hx,
      DirectSum.decompose_of_mem_same (torusBorelDegree ι Y) (hT w)] at hcoe
  exact hcoe.symm

/-! ## Degreewise compatibility of the rank-one Borel comparison

The two auxiliary lemmas below are the degreewise compatibility of the unique comparison
`BorelCohomologyRing Y ℂ ≃ₐ[ℂ] torusBorelCohomology Unit Y` with the finite models: its value
on a homogeneous degree-`j` class vanishes in degrees `k ≠ j` on every finite model, and on
every model beyond the support of a class the `k`-th component is the pullback of the stable
realization of the `k`-th component. They are used for one-parameter specializations of
equivariant classes. -/

/-- On a homogeneous class of degree `j ≤ m`, the `k`-th component on the `m`-th finite model. -/
theorem unitTorusBorelComparison_of_component (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] :
    letI := unitTorusAction Y
    ∀ (f : BorelCohomologyRing Y ℂ →ₐ[ℂ] torusBorelCohomology Unit Y)
    (hf : ∀ (k : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Y k) (n : ℕ) (h : k ≤ n),
      (f (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) k x)).val n =
        ordinaryCohomologyPullback ℂ (unitTorusBorelMap Y n).hom
          (DirectSum.of (fun k => ((borelApproximation Y n).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) k
            ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k n h).symm x)))
    (j m k : ℕ) (hjm : j ≤ m) (x : borelCohomology (ModuleCat.of ℂ ℂ) Y j),
    ((f (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) j x)).val
      m) k = if hjk : j = k then
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Y m).hom) k).hom
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k m (hjk ▸ hjm)).symm (hjk ▸ x))
    else 0 := by
  letI := unitTorusAction Y
  intro f hf j m k hjm x
  rw [hf j x m hjm, Stack.ordinaryCohomologyPullback_apply]
  simp only [TopCat.ofHom_hom]
  split_ifs with hjk
  · subst hjk
    rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne j k _ (Ne.symm hjk), map_zero]

/-- The `k`-th component on the `m`-th finite model of the image of a class supported in degrees
at most `m`. -/
theorem unitTorusBorelComparison_component (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] :
    letI := unitTorusAction Y
    ∀ (f : BorelCohomologyRing Y ℂ →ₐ[ℂ] torusBorelCohomology Unit Y)
    (hf : ∀ (k : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Y k) (n : ℕ) (h : k ≤ n),
      (f (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) k x)).val n =
        ordinaryCohomologyPullback ℂ (unitTorusBorelMap Y n).hom
          (DirectSum.of (fun k => ((borelApproximation Y n).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) k
            ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k n h).symm x)))
    (y : BorelCohomologyRing Y ℂ) (m k : ℕ) (hkm : k ≤ m) (hy : ∀ j, m < j → y j = 0),
    ((f y).val m) k =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Y m).hom) k).hom
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k m hkm).symm (y k)) := by
  classical
  letI := unitTorusAction Y
  intro f hf y m k hkm hy
  have e1 : ∀ s : Finset ℕ, ((∑ j ∈ s, f (DirectSum.of (fun k =>
      (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) j (y j))).val m) k =
      ∑ j ∈ s, ((f (DirectSum.of (fun k =>
        (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) j (y j))).val m) k := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  conv_lhs => rw [← DirectSum.sum_support_of y, map_sum]
  rw [e1, Finset.sum_eq_single k]
  · rw [unitTorusBorelComparison_of_component Y f hf k m k hkm]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro j hj hjk
    have hjm : j ≤ m := by
      by_contra hc
      exact (DFinsupp.mem_support_iff.mp hj) (hy j (by omega))
    rw [unitTorusBorelComparison_of_component Y f hf j m k hjm]
    split_ifs with h
    · exact absurd h hjk
    · rfl
  · intro hk
    rw [DFinsupp.notMem_support_iff.mp hk, map_zero, map_zero]
    rfl

/-! ## Step 1.1: the one-parameter restriction preserves pure degree -/

/-- The restriction of a class of pure degree `e` to every one-parameter subgroup has its `k`-th
coefficient zero for `k ≠ e`. -/
theorem torusBorelOneParameterRestriction_mem_degree (a b : ℤ) (Y : Type)
    [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y] [ContinuousSMul (Bool → ℂˣ) Y]
    (e : ℕ) (x : torusBorelCohomology Bool Y)
    (hx : x ∈ torusBorelDegree Bool Y (e : ℤ)) :
    letI := loopCocharacterAction a b Y
    letI := loopCocharacterAction_continuousSMul a b Y
    ∀ k : ℕ, (torusBorelOneParameterRestriction a b Y x) k ≠ 0 → k = e := by
  letI := loopCocharacterAction a b Y
  letI := loopCocharacterAction_continuousSMul a b Y
  classical
  intro k hk
  by_contra hke
  letI := unitTorusAction Y
  letI : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  set F := (unitTorusBorelComparison_existsUnique Y).choose with hFdef
  have hF := (unitTorusBorelComparison_existsUnique Y).choose_spec.1
  set u : torusBorelCohomology Unit Y :=
    torusBorelPullback (ι := Unit) (κ := Bool) (Y := Y) (Z := Y)
      ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      ((loopCocharacter_continuous a b).comp (continuous_apply ())) (ContinuousMap.id Y)
      (fun _ _ => rfl) x with hudef
  have hunfold : torusBorelOneParameterRestriction a b Y x = F.symm.toAlgHom u := by
    rw [torusBorelOneParameterRestriction_apply a b Y x]
  set y : BorelCohomologyRing Y ℂ := F.symm.toAlgHom u with hydef
  have hu : u ∈ torusBorelDegree Unit Y (e : ℤ) := torusBorelPullback_mem_torusBorelDegree _ _ _ _ hx
  have hyk : y k ≠ 0 := fun hy0 => hk (by rw [hunfold, hydef]; exact hy0)
  -- a stage beyond the support of `y` which also sees `k`
  let N := y.support.sup id
  have hyN : ∀ j, N < j → y j = 0 := by
    intro j hj
    by_contra h
    have hjmem : j ∈ y.support := DFinsupp.mem_support_iff.mpr h
    have hle : j ≤ N := Finset.le_sup (f := id) hjmem
    omega
  let M := max N k
  have hkm : k ≤ M := le_max_right N k
  have hy : ∀ j, M < j → y j = 0 := fun j hj => hyN j (by omega)
  have huM : (u.val M) k = 0 := by
    have hde := (torusBorelDegree_mem_iff Unit Y).mp hu M k (by
      intro h
      exact hke (Nat.cast_inj.mp h))
    exact hde
  have hFy : F.toAlgHom y = u := by
    rw [hydef]
    exact AlgEquiv.apply_symm_apply F u
  have hcomp : (u.val M) k =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Y M).hom) k).hom
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k M hkm).symm (y k)) := by
    rw [← hFy]
    exact unitTorusBorelComparison_component Y F.toAlgHom hF y M k hkm hy
  rw [hcomp] at huM
  have hbij : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Y M).hom) k).hom := by
    have hh : IsIso (TopCat.ofHom (unitTorusBorelMap Y M).hom) := isIso_unitTorusBorelMap Y M
    exact ConcreteCategory.bijective_of_isIso _
  have hv : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k M hkm).symm (y k) = 0 :=
    hbij.1 (huM.trans (map_zero _).symm)
  have hfin : y k = 0 := by
    rw [← LinearEquiv.apply_symm_apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k M hkm) (y k),
      hv, map_zero]
  exact hyk hfin

/-! ## Step 1.2: the degree equation for descendant values and the pairing -/

/-- Any monomial coefficient of a descendant polynomial of insertions of pure degrees lies on
the line `2 * (μ true + μ false) = Σ_i eᵢ - 2 dim - ν(δ) - 2n + 6`. -/
theorem isTorusGromovWittenValue_coeff_degree
    (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over))
    (e : Fin n → ℕ) (hv : ∀ i, v i ∈ torusBorelDegree Bool (ComplexPoint V.over) (e i))
    (p : MvPolynomial Bool ℂ) (hp : IsTorusGromovWittenValue V n δ v p)
    (m : Bool →₀ ℕ) (hm : p.coeff m ≠ 0) :
    2 * ((m true + m false : ℕ) : ℤ) =
      (∑ i : Fin n, (e i : ℤ)) - 2 * (TopologicalSpace.dim V.over.left : ℤ) -
        novikovCurveDegree V δ - 2 * (n : ℤ) + 6 := by
  classical
  set r := m true + m false with hrdef
  by_contra hcontra
  -- For every integer `a`, the specialization of `p` in `X ↦ a` along `true` and `1` along
  -- `false` has vanishing `r`-coefficient.
  have hpa : ∀ a : ℤ, (MvPolynomial.aeval
      (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X) p).coeff r = 0 := by
    intro a
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter a 1).hom.hom V.over
    letI := loopCocharacterAction a 1 (ComplexPoint V.over)
    letI := loopCocharacterAction_continuousSMul a 1 (ComplexPoint V.over)
    have hp' := (isTorusGromovWittenValue_iff V n δ v p).mp hp a 1
    have hins : ∀ i k, ((torusBorelOneParameterRestriction a 1 (ComplexPoint V.over) (v i)) k)
        ≠ 0 → k = e i := by
      intro i k hk
      exact torusBorelOneParameterRestriction_mem_degree a 1 (ComplexPoint V.over) (e i) (v i)
        (hv i) k hk
    by_contra hA
    have hdeg := integral_coeff_eq V n δ
      (fun i => torusBorelOneParameterRestriction a 1 (ComplexPoint V.over) (v i))
      e (fun _ => 0)
      (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X) p) hp' hins r hA
    simp only [Nat.cast_zero, mul_zero, add_zero] at hdeg
    exact hcontra hdeg
  -- The univariate polynomial whose coefficients see the diagonal `μ true + μ false = r`.
  set q : Polynomial ℂ := ∑ j ∈ Finset.range (r + 1),
    Polynomial.monomial j (p.coeff (Finsupp.single true j + Finsupp.single false (r - j)))
    with hqdef
  have hdmm : ∀ μ : Bool →₀ ℕ,
      μ = Finsupp.single true (μ true) + Finsupp.single false (μ false) := by
    intro μ
    ext b
    cases b <;> simp [Finsupp.single_apply]
  have hg_true : ∀ j : ℕ, (Finsupp.single true j + Finsupp.single false (r - j)) true = j := by
    intro j
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp
  have hg_false : ∀ j : ℕ, (Finsupp.single true j + Finsupp.single false (r - j)) false =
      r - j := by
    intro j
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp
  have hgsum : ∀ j : ℕ, j ≤ r →
      (Finsupp.single true j + Finsupp.single false (r - j)) true +
        (Finsupp.single true j + Finsupp.single false (r - j)) false = r := by
    intro j hj
    rw [hg_true, hg_false]
    omega
  have hqeval : ∀ a : ℤ, q.eval (a : ℂ) =
      ∑ j ∈ Finset.range (r + 1),
        p.coeff (Finsupp.single true j + Finsupp.single false (r - j)) * (a : ℂ) ^ j := by
    intro a
    rw [hqdef, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl (fun j _ => Polynomial.eval_monomial)
  have hterm : ∀ (μ : Bool →₀ ℕ) (a : ℤ),
      (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X)
        (MvPolynomial.monomial μ (p.coeff μ))).coeff r =
        if μ true + μ false = r then p.coeff μ * (a : ℂ) ^ (μ true) else 0 := by
    intro μ a
    rw [Int.cast_one, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_bool]
    simp only [Bool.coe_true, Bool.coe_false, if_true, if_false]
    have hx : (Polynomial.C (a : ℂ) * Polynomial.X) ^ (μ true) =
        Polynomial.C ((a : ℂ) ^ (μ true)) * Polynomial.X ^ (μ true) := by
      rw [mul_pow, ← map_pow]
    have hy : (Polynomial.C (1 : ℂ) * Polynomial.X) ^ (μ false) =
        Polynomial.X ^ (μ false) := by
      rw [mul_pow, map_one, one_pow, one_mul]
    rw [hx, hy]
    have hpow : Polynomial.C ((a : ℂ) ^ (μ true)) * Polynomial.X ^ (μ true) *
        Polynomial.X ^ (μ false) =
        Polynomial.C ((a : ℂ) ^ (μ true)) * Polynomial.X ^ (μ true + μ false) := by
      rw [mul_assoc, ← pow_add]
    rw [hpow, Polynomial.algebraMap_eq]
    rw [← mul_assoc, ← Polynomial.C_mul]
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
  have hpeq : ∀ a : ℤ, (MvPolynomial.aeval
      (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X) p).coeff r = q.eval (a : ℂ) := by
    intro a
    have hsum : (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) *
          Polynomial.X else Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X) p) =
        ∑ μ ∈ p.support, MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) *
          Polynomial.X else Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X)
            (MvPolynomial.monomial μ (p.coeff μ)) := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      rw [map_sum]
    have hB : p.support.filter (fun μ => μ true + μ false = r) =
        ((Finset.range (r + 1)).filter (fun j =>
          p.coeff (Finsupp.single true j + Finsupp.single false (r - j)) ≠ 0)).image
          (fun j => Finsupp.single true j + Finsupp.single false (r - j)) := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hmem, hsumeq⟩
        have hcoeff : p.coeff (Finsupp.single true (μ true) +
            Finsupp.single false (r - μ true)) ≠ 0 := by
          have h : r - μ true = μ false := by omega
          rw [h, ← hdmm μ]
          exact MvPolynomial.mem_support_iff.mp hmem
        refine ⟨μ true, ⟨by omega, hcoeff⟩, ?_⟩
        conv_rhs => rw [hdmm μ]
        have h : r - μ true = μ false := by omega
        rw [h]
      · rintro ⟨j, ⟨hjr, hjne⟩, rfl⟩
        have hj : j ≤ r := by omega
        refine ⟨MvPolynomial.mem_support_iff.mpr hjne, ?_⟩
        rw [hgsum j hj]
    rw [hsum, Polynomial.finsetSum_coeff, Finset.sum_congr rfl (fun μ _ => hterm μ a),
      ← Finset.sum_filter, hB,
      Finset.sum_image (fun j _ j' _ h => by
        have := congrArg (fun ν => ν true) h
        rwa [hg_true, hg_true] at this)]
    rw [hqeval, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hg_true j]
    by_cases h : p.coeff (Finsupp.single true j + Finsupp.single false (r - j)) = 0
    · have h' : ¬ (p.coeff (Finsupp.single true j + Finsupp.single false (r - j)) ≠ 0) := by
        simpa using h
      rw [if_neg h', h, zero_mul]
    · rw [if_pos h]
  have hroot : ∀ a : ℤ, q.IsRoot (a : ℂ) := by
    intro a
    rw [Polynomial.IsRoot, ← hpeq a]
    exact hpa a
  have hq0 : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact Set.infinite_of_injective_forall_mem Int.cast_injective hroot
  have hmr : p.coeff m = 0 := by
    have hmcoeff : q.coeff (m true) =
        p.coeff (Finsupp.single true (m true) + Finsupp.single false (r - m true)) := by
      rw [hqdef, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single (m true)]
      · simp
      · intro j hj hjm
        have hjm' : ¬ m true = j := fun h => hjm h.symm
        simp [hjm']
      · intro hmrange
        exfalso
        apply hmrange
        exact Finset.mem_range.mpr (by
          have hle : m true ≤ r := by rw [hrdef]; omega
          omega)
    have h1 : p.coeff (Finsupp.single true (m true) + Finsupp.single false (r - m true)) = 0 := by
      rw [← hmcoeff, hq0]
      simp
    have hmdecomp : m = Finsupp.single true (m true) + Finsupp.single false (m false) := by
      ext b
      cases b <;> simp [Finsupp.single_apply]
    rw [hmdecomp]
    have h2 : r - m true = m false := by rw [hrdef]; omega
    rwa [h2] at h1
  exact hm hmr

/-- Coefficients of the fibre pairing of two pure classes of degrees `dx` and `t` lie on
the line `2 * (μ true + μ false) = dx + t - 2 dim`. -/
theorem seidelFibrePairing_coeff_degree (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y)
    (dx t : ℕ) (x aInf : SeidelFibreCohomology k (ComplexPoint Y.over))
    (hx : x ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece (dx : ℤ))
    (haInf : aInf ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece (t : ℤ))
    (m : Bool →₀ ℕ) (hm : (seidelFibrePairing k Y action x aInf).coeff m ≠ 0) :
    2 * ((m true + m false : ℕ) : ℤ) =
      (dx : ℤ) + (t : ℤ) - 2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
  letI := seidelFibreModObj k Y
  letI := seidelFibreAction k (ComplexPoint Y.over)
  letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
  have hp : IsTorusGromovWittenValue Y 3 0 ![x, aInf, 1]
      (seidelFibrePairing k Y action x aInf) :=
    seidelFibrePairing_isTorusGromovWittenValue k Y action x aInf
  have hx' : x ∈ torusBorelDegree Bool (ComplexPoint Y.over) (dx : ℤ) := by
    rw [← torusBorelGrading_piece]
    exact hx
  have haInf' : aInf ∈ torusBorelDegree Bool (ComplexPoint Y.over) (t : ℤ) := by
    rw [← torusBorelGrading_piece]
    exact haInf
  have h1 : (1 : torusBorelCohomology Bool (ComplexPoint Y.over)) ∈
      torusBorelDegree Bool (ComplexPoint Y.over) (0 : ℤ) := by
    rw [torusBorelDegree_mem_iff]
    intro n j hj
    change (1 : OrdinaryCohomologyRing (torusBorelApproximation Bool (ComplexPoint Y.over) n) ℂ)
      j = 0
    rw [DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ (by
      intro h
      exact hj (by exact_mod_cast h))]
  have hv : ∀ i : Fin 3, ![x, aInf, 1] i ∈
      torusBorelDegree Bool (ComplexPoint Y.over) ((![dx, t, 0] i : ℕ) : ℤ) := by
    intro i
    fin_cases i
    · exact hx'
    · exact haInf'
    · exact h1
  have hdeg := isTorusGromovWittenValue_coeff_degree Y 3 0 ![x, aInf, 1] ![dx, t, 0] hv
    (seidelFibrePairing k Y action x aInf) hp m hm
  rw [Fin.sum_univ_three, map_zero (novikovCurveDegree Y)] at hdeg
  simp at hdeg
  have hdim : TopologicalSpace.dim ↥Y.over.left = TopologicalSpace.dim ↥Y.scheme := rfl
  rw [Nat.cast_add, hdim]
  exact hdeg

/-! ## Step 1.4: degree laws for the Seidel maps -/

/-- The sign operator preserves pure cohomological degree. -/
theorem torusBorelSign_mem_degree (κ Y : Type) [TopologicalSpace Y] [MulAction (κ → ℂˣ) Y]
    {w : ℤ} {x : torusBorelCohomology κ Y} (hx : x ∈ torusBorelDegree κ Y w) :
    torusBorelSign κ Y x ∈ torusBorelDegree κ Y w := by
  rw [torusBorelDegree_mem_iff] at hx ⊢
  intro n k hk
  rw [torusBorelSign_apply κ Y x n k, hx n k hk, smul_zero]

/-- The Gysin image of a pure class restricts to the product with the Euler class on the fibre
over `[1,0]` and to zero on the other fibre, so it is detected by its degree-`w + 2` component. -/
theorem seidelGysinZero_mem_degree (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {w : ℤ} {a : SeidelFibreCohomology 0 Y}
    (ha : a ∈ (seidelFibreGrading 0 Y).piece w) :
    seidelGysinZero k Y a ∈ torusBorelDegree Bool (SeidelSpace k Y) (w + 2) := by
  letI := (torusBorelDegree_isInternal Bool (SeidelSpace k Y)).chooseDecomposition
  letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction 0 Y
  letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul 0 Y
  letI := seidelSpaceAction_continuousSMul k Y
  have ha' : a ∈ torusBorelDegree Bool Y w := by
    rw [← torusBorelGrading_piece]
    exact ha
  set x := seidelGysinZero k Y a with hxdef
  have hres0 : seidelRestrictZero k Y x = seidelFibreLoopParameter 0 Y * a :=
    seidelGysinZero_restrictZero k Y a
  have hresI : seidelRestrictInfinity k Y x = 0 := seidelGysinZero_restrictInfinity k Y a
  have hz0 : seidelFibreLoopParameter 0 Y ∈ torusBorelDegree Bool Y 2 := by
    rw [seidelFibreLoopParameter_def]
    exact torusBorelCharacterClass_mem_degree Bool Y _ (continuous_apply false)
  have hprod : seidelFibreLoopParameter 0 Y * a ∈ torusBorelDegree Bool Y (w + 2) := by
    have h := torusBorelDegree_mul_mem Bool Y hz0 ha'
    rwa [add_comm 2 w] at h
  have hres0mem : seidelRestrictZero k Y x ∈
      @torusBorelDegree Bool Y _ (seidelFibreAction 0 Y) (w + 2) := by
    rw [hres0]
    exact hprod
  have hresImem : seidelRestrictInfinity k Y x ∈
      @torusBorelDegree Bool Y _ (seidelFibreAction k Y) (w + 2) := by
    rw [hresI]
    exact Submodule.zero_mem _
  set xw := ((DirectSum.decompose (torusBorelDegree Bool (SeidelSpace k Y)) x (w + 2) :
      torusBorelDegree Bool (SeidelSpace k Y) (w + 2)) :
    torusBorelCohomology Bool (SeidelSpace k Y)) with hxwdef
  have hxw_mem : xw ∈ torusBorelDegree Bool (SeidelSpace k Y) (w + 2) :=
    (DirectSum.decompose (torusBorelDegree Bool (SeidelSpace k Y)) x (w + 2)).2
  have h0eq : seidelRestrictZero k Y xw = seidelRestrictZero k Y x := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction 0 Y
    letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul 0 Y
    rw [seidelRestrictZero_eq]
    exact torusBorelPullback_decompose_eq (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (seidelFibreZero k Y) (seidelFibreZero_equivariant k Y) (w + 2) x
      (by rw [← seidelRestrictZero_eq]; exact hres0mem)
  have hIeq : seidelRestrictInfinity k Y xw = seidelRestrictInfinity k Y x := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction k Y
    letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul k Y
    rw [seidelRestrictInfinity_eq]
    exact torusBorelPullback_decompose_eq (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (seidelFibreInfinity k Y) (seidelFibreInfinity_equivariant k Y) (w + 2) x
      (by rw [← seidelRestrictInfinity_eq]; exact hresImem)
  have hxx : seidelRestrictZero k Y x = seidelFibreLoopParameter 0 Y * a ∧
      seidelRestrictInfinity k Y x = seidelTransport k Y
        (seidelFibreLoopParameter 0 Y * a + seidelFibreLoopParameter 0 Y * (-a)) := by
    refine ⟨hres0, ?_⟩
    have hz : seidelFibreLoopParameter 0 Y * a + seidelFibreLoopParameter 0 Y * (-a) = 0 := by
      rw [← mul_add, add_neg_cancel, mul_zero]
    rw [hz, map_zero, hresI]
  have hxw : seidelRestrictZero k Y xw = seidelFibreLoopParameter 0 Y * a ∧
      seidelRestrictInfinity k Y xw = seidelTransport k Y
        (seidelFibreLoopParameter 0 Y * a + seidelFibreLoopParameter 0 Y * (-a)) := by
    refine ⟨h0eq.trans hres0, ?_⟩
    have hz : seidelFibreLoopParameter 0 Y * a + seidelFibreLoopParameter 0 Y * (-a) = 0 := by
      rw [← mul_add, add_neg_cancel, mul_zero]
    rw [hIeq, hresI, hz, map_zero]
  have key : x = xw :=
    (seidelRestrictionPair_existsUnique k Y (seidelFibreLoopParameter 0 Y * a) (-a)).unique
      hxx hxw
  rw [key]
  exact hxw_mem

/-- The Gysin image of a pure class over the other fibre restricts to zero on the fibre
over `[1,0]` and to minus the product with the Euler class over `[0,1]`. -/
theorem seidelGysinInfinity_mem_degree (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {w : ℤ} {a : SeidelFibreCohomology k Y}
    (ha : a ∈ (seidelFibreGrading k Y).piece w) :
    seidelGysinInfinity k Y a ∈ torusBorelDegree Bool (SeidelSpace k Y) (w + 2) := by
  letI := (torusBorelDegree_isInternal Bool (SeidelSpace k Y)).chooseDecomposition
  letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction k Y
  letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul k Y
  letI := seidelSpaceAction_continuousSMul k Y
  have ha' : a ∈ torusBorelDegree Bool Y w := by
    rw [← torusBorelGrading_piece]
    exact ha
  set x := seidelGysinInfinity k Y a with hxdef
  have hres0 : seidelRestrictZero k Y x = 0 := seidelGysinInfinity_restrictZero k Y a
  have hresI : seidelRestrictInfinity k Y x = -(seidelFibreLoopParameter k Y * a) :=
    seidelGysinInfinity_restrictInfinity k Y a
  have hzk : seidelFibreLoopParameter k Y ∈ torusBorelDegree Bool Y 2 := by
    rw [seidelFibreLoopParameter_def]
    exact torusBorelCharacterClass_mem_degree Bool Y _ (continuous_apply false)
  have hprod : seidelFibreLoopParameter k Y * a ∈ torusBorelDegree Bool Y (w + 2) := by
    have h := torusBorelDegree_mul_mem Bool Y hzk ha'
    rwa [add_comm 2 w] at h
  have hneg : -(seidelFibreLoopParameter k Y * a) ∈ torusBorelDegree Bool Y (w + 2) :=
    Submodule.neg_mem _ hprod
  have hres0mem : seidelRestrictZero k Y x ∈
      @torusBorelDegree Bool Y _ (seidelFibreAction 0 Y) (w + 2) := by
    rw [hres0]
    exact Submodule.zero_mem _
  have hresImem : seidelRestrictInfinity k Y x ∈
      @torusBorelDegree Bool Y _ (seidelFibreAction k Y) (w + 2) := by
    rw [hresI]
    exact hneg
  set xw := ((DirectSum.decompose (torusBorelDegree Bool (SeidelSpace k Y)) x (w + 2) :
      torusBorelDegree Bool (SeidelSpace k Y) (w + 2)) :
    torusBorelCohomology Bool (SeidelSpace k Y)) with hxwdef
  have hxw_mem : xw ∈ torusBorelDegree Bool (SeidelSpace k Y) (w + 2) :=
    (DirectSum.decompose (torusBorelDegree Bool (SeidelSpace k Y)) x (w + 2)).2
  have h0eq : seidelRestrictZero k Y xw = seidelRestrictZero k Y x := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction 0 Y
    letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul 0 Y
    rw [seidelRestrictZero_eq]
    exact torusBorelPullback_decompose_eq (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (seidelFibreZero k Y) (seidelFibreZero_equivariant k Y) (w + 2) x
      (by rw [← seidelRestrictZero_eq]; exact hres0mem)
  have hIeq : seidelRestrictInfinity k Y xw = seidelRestrictInfinity k Y x := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction k Y
    letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul k Y
    rw [seidelRestrictInfinity_eq]
    exact torusBorelPullback_decompose_eq (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (seidelFibreInfinity k Y) (seidelFibreInfinity_equivariant k Y) (w + 2) x
      (by rw [← seidelRestrictInfinity_eq]; exact hresImem)
  have h1 : seidelTransport k Y
      (seidelFibreLoopParameter 0 Y * -((seidelTransport k Y).symm a)) =
        -(seidelFibreLoopParameter k Y * a) := by
    have hneg : seidelFibreLoopParameter 0 Y * -((seidelTransport k Y).symm a) =
        -(seidelFibreLoopParameter 0 Y * (seidelTransport k Y).symm a) := by
      have hadd : seidelFibreLoopParameter 0 Y * -((seidelTransport k Y).symm a) +
          seidelFibreLoopParameter 0 Y * (seidelTransport k Y).symm a = 0 := by
        rw [← mul_add, neg_add_cancel, mul_zero]
      exact eq_neg_of_add_eq_zero_left hadd
    rw [hneg, map_neg, seidelTransport_loopParameter_mul k Y,
      AlgEquiv.apply_symm_apply (seidelTransport k Y) a]
  have hxx : seidelRestrictZero k Y x = 0 ∧
      seidelRestrictInfinity k Y x = seidelTransport k Y
        (0 + seidelFibreLoopParameter 0 Y * -((seidelTransport k Y).symm a)) := by
    refine ⟨hres0, ?_⟩
    rw [zero_add, h1, hresI]
  have hxw : seidelRestrictZero k Y xw = 0 ∧
      seidelRestrictInfinity k Y xw = seidelTransport k Y
        (0 + seidelFibreLoopParameter 0 Y * -((seidelTransport k Y).symm a)) := by
    refine ⟨h0eq.trans hres0, ?_⟩
    rw [hIeq, hresI, zero_add, h1]
  have key : x = xw :=
    (seidelRestrictionPair_existsUnique k Y 0 (-((seidelTransport k Y).symm a))).unique
      hxx hxw
  rw [key]
  exact hxw_mem

/-- The bulk lift of a class supported in a single degree `d` lies in pure degree `d`. -/
theorem seidelBulkLift_mem_degree (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {d : ℕ} {τ : BorelCohomologyRing Y ℂ}
    (hτ : ∀ q ≠ d, τ q = 0) :
    seidelBulkLift k Y τ ∈ torusBorelDegree Bool (SeidelSpace k Y) (d : ℤ) := by
  letI := (torusBorelDegree_isInternal Bool (SeidelSpace k Y)).chooseDecomposition
  letI := seidelSpaceAction_continuousSMul k Y
  classical
  set x := seidelBulkLift k Y τ with hxdef
  have hres0 : seidelRestrictZero k Y x = seidelFibrePullback 0 Y τ := by
    rw [hxdef]
    exact seidelBulkLift_restrictZero k Y τ
  have hresI : seidelRestrictInfinity k Y x =
      seidelTransport k Y (seidelFibrePullback 0 Y τ) := by
    rw [hxdef]
    exact seidelBulkLift_restrictInfinity k Y τ
  set τ0 := seidelFibrePullback 0 Y τ with hτ0def
  have hpull0 : τ0 ∈ @torusBorelDegree Bool Y _ (seidelFibreAction 0 Y) (d : ℤ) := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction 0 Y
    letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul 0 Y
    exact borelToTorusPullback_mem_degree_support (seidelFibreCharacter 0)
      (seidelFibreCharacter_continuous 0) (ContinuousMap.id Y) (fun _ _ => rfl) hτ
  have hpull0' : τ0 ∈ (seidelFibreGrading 0 Y).piece (d : ℤ) := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction 0 Y
    letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul 0 Y
    rw [torusBorelGrading_piece]
    exact hpull0
  have hpullI : seidelTransport k Y τ0 ∈
      @torusBorelDegree Bool Y _ (seidelFibreAction k Y) (d : ℤ) := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction k Y
    letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul k Y
    have hmap : (seidelTransport k Y).toLinearMap τ0 ∈
        ((seidelFibreGrading 0 Y).piece (d : ℤ)).map (seidelTransport k Y).toLinearMap :=
      Submodule.mem_map_of_mem hpull0'
    rw [seidelTransport_degree k Y (d : ℤ)] at hmap
    rw [torusBorelGrading_piece] at hmap
    exact hmap
  have hres0mem : seidelRestrictZero k Y x ∈
      @torusBorelDegree Bool Y _ (seidelFibreAction 0 Y) (d : ℤ) := by
    rw [hres0]
    exact hpull0
  have hresImem : seidelRestrictInfinity k Y x ∈
      @torusBorelDegree Bool Y _ (seidelFibreAction k Y) (d : ℤ) := by
    rw [hresI]
    exact hpullI
  set xw := ((DirectSum.decompose (torusBorelDegree Bool (SeidelSpace k Y)) x (d : ℤ) :
      torusBorelDegree Bool (SeidelSpace k Y) (d : ℤ)) :
    torusBorelCohomology Bool (SeidelSpace k Y)) with hxwdef
  have hxw_mem : xw ∈ torusBorelDegree Bool (SeidelSpace k Y) (d : ℤ) :=
    (DirectSum.decompose (torusBorelDegree Bool (SeidelSpace k Y)) x (d : ℤ)).2
  have h0eq : seidelRestrictZero k Y xw = seidelRestrictZero k Y x := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction 0 Y
    letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul 0 Y
    rw [seidelRestrictZero_eq]
    exact torusBorelPullback_decompose_eq (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (seidelFibreZero k Y) (seidelFibreZero_equivariant k Y) (d : ℤ) x
      (by rw [← seidelRestrictZero_eq]; exact hres0mem)
  have hIeq : seidelRestrictInfinity k Y xw = seidelRestrictInfinity k Y x := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction k Y
    letI : ContinuousSMul (Bool → ℂˣ) Y := seidelFibreAction_continuousSMul k Y
    rw [seidelRestrictInfinity_eq]
    exact torusBorelPullback_decompose_eq (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (seidelFibreInfinity k Y) (seidelFibreInfinity_equivariant k Y) (d : ℤ) x
      (by rw [← seidelRestrictInfinity_eq]; exact hresImem)
  have key : x = xw :=
    (seidelBulkLift_existsUnique k Y τ).unique ⟨hres0, hresI⟩ ⟨h0eq.trans hres0, hIeq.trans hresI⟩
  rw [key]
  exact hxw_mem

/-- Classes of the Seidel space pull back to pure-degree classes on the Seidel variety. -/
theorem SeidelVariety.classes_mem_degree {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) {w : ℤ}
    {x : torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))}
    (hx : x ∈ torusBorelDegree Bool (SeidelSpace k (ComplexPoint Y.over)) w) :
    letI := E.pointsAction
    E.classes x ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) w := by
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  letI := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  rw [SeidelVariety.classes_apply]
  exact torusBorelPullback_mem_torusBorelDegree (MonoidHom.id (Bool → ℂˣ)) continuous_id
    ⟨E.points.symm, E.points.symm.continuous⟩
    (fun t x => E.points.symm_apply_apply (t • E.points.symm x)) hx

end HodgeAtoms
