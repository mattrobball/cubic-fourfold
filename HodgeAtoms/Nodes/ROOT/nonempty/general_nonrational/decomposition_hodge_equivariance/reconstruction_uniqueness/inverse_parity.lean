module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import Mathlib.RingTheory.HahnSeries.Multiplication

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry TauCeti
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- If a family `f` of Novikov super-series over `LaurentSeries ℂ` with vanishing constant term at
zero is supported only on even Laurent exponents, then its unique admissible coordinate inverse `F`
is also supported only on even Laurent exponents. -/
theorem laurentEvenSupport_of_admissibleInverse
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (f F : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D e)
    (hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0)
    (hfeven : ∀ i d m k, (((f i).coeff d).coeff m).coeff k ≠ 0 → Even k)
    (hF : IsAdmissibleCoordinateInverse p e f F)
    (huniq : ∀ F', IsAdmissibleCoordinateInverse p e f F' → F' = F) :
    ∀ i d m k, (((F i).coeff d).coeff m).coeff k ≠ 0 → Even k := by
  classical
  let Lc := LaurentSeries ℂ
  let S₀ := TauCeti.NovikovSeries
    (TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc)) D e
  let mon (u : K → S₀) (n : K →₀ ℕ) : S₀ :=
    (List.map (fun i => u i ^ n i) (n.support.sort)).prod
  let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.X p (AlgHom.id Lc Lc) i)
  -- Sign involution on `LaurentSeries ℂ`: `k ↦ (-1)^k * a_k`.
  let ρfun (a : Lc) : Lc :=
    { coeff := fun k => (-1 : ℂ) ^ k * a.coeff k
      isPWO_support' := a.isPWO_support'.mono fun k hk h0 => hk (by dsimp only; rw [h0, mul_zero]) }
  have hρ_coeff (a : Lc) (k : ℤ) : (ρfun a).coeff k = (-1 : ℂ) ^ k * a.coeff k := rfl
  have hρ_supp (a : Lc) : (ρfun a).support = a.support := by
    ext k
    simp only [HahnSeries.mem_support, hρ_coeff, ne_eq]
    exact mul_ne_zero_iff_left (zpow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0))
  let ρ : Lc →+* Lc :=
    { toFun := ρfun
      map_one' := by
        apply HahnSeries.ext; funext k
        rw [hρ_coeff, HahnSeries.coeff_one]
        split_ifs with hk
        · subst hk; simp
        · simp
      map_zero' := by
        apply HahnSeries.ext; funext k
        simp [hρ_coeff]
      map_add' := fun a b => by
        apply HahnSeries.ext; funext k
        rw [hρ_coeff, HahnSeries.coeff_add, HahnSeries.coeff_add, hρ_coeff, hρ_coeff, mul_add]
      map_mul' := fun a b => by
        apply HahnSeries.ext; funext k
        rw [hρ_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
        refine Finset.sum_congr ?_ fun ij hij => ?_
        · ext ij
          simp only [Finset.mem_antidiagonal, hρ_supp]
        · have hsum : ij.1 + ij.2 = k := (Finset.mem_antidiagonal.mp hij).2.2
          rw [hρ_coeff, hρ_coeff, ← hsum, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
          ring }
  have hρ_apply (a : Lc) (k : ℤ) : (ρ a).coeff k = (-1 : ℂ) ^ k * a.coeff k := rfl
  -- Lift `ρ` coefficientwise to a ring endomorphism `T : S₀ →+* S₀`.
  let Tfun (a : S₀) : S₀ :=
    { coeff := fun d =>
        { coeff := fun m => ρ ((a.coeff d).coeff m)
          coeff_eq_zero_of_not_oddSquarefree := fun hm => by
            rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, map_zero] }
      finite_lt := fun C => (hfin C).subset fun _ h => h.2 }
  have hT_coeff (a : S₀) (d : D) (m : K →₀ ℕ) :
      ((Tfun a).coeff d).coeff m = ρ ((a.coeff d).coeff m) := rfl
  let T : S₀ →+* S₀ :=
    { toFun := Tfun
      map_one' := by
        refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
        rw [hT_coeff]
        by_cases hd : d = 0
        · subst hd
          rw [NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one]
          split_ifs <;> simp
        · rw [NovikovSeries.coeff_one, ite_eq_right hd, SuperMvPowerSeries.coeff_zero, map_zero]
      map_zero' := by
        refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
        simp [hT_coeff]
      map_add' := fun a b => by
        refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
        rw [hT_coeff, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
          NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, hT_coeff, hT_coeff, map_add]
      map_mul' := fun a b => by
        refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
        by_cases hm : OddSquarefree p m
        · let s : Finset (D × D) := (finite_add_eq_of_energy hp hfin d).toFinset
          have hs : ∀ q, q ∈ s ↔ q.1 + q.2 = d := fun q => Set.Finite.mem_toFinset _
          rw [hT_coeff, novikovSuper_coeff_mul a b d s hs hm,
            novikovSuper_coeff_mul (Tfun a) (Tfun b) d s hs hm, map_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) with hu | hu <;>
            simp [hu, hT_coeff, map_mul]
        · rw [hT_coeff, SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm,
            SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, map_zero] }
  have hT_apply (a : S₀) (d : D) (m : K →₀ ℕ) :
      ((T a).coeff d).coeff m = ρ ((a.coeff d).coeff m) := rfl
  have hT_single_one (d : D) : T (NovikovSeries.single d 1) = NovikovSeries.single d 1 := by
    refine NovikovSeries.ext fun d' => SuperMvPowerSeries.ext (funext fun m => ?_)
    rw [hT_apply]
    by_cases hd : d' = d
    · subst hd
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one]
      split_ifs <;> simp
    · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero, map_zero]
  have hT_gen (i : K) : T (gen i) = gen i := by
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    rw [hT_apply]
    by_cases hd : d = 0
    · subst hd
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_X]
      split_ifs <;> simp
    · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero, map_zero]
  have hT_mon (u : K → S₀) (n : K →₀ ℕ) : T (mon u n) = mon (fun i => T (u i)) n := by
    change T ((List.map (fun i => u i ^ n i) (n.support.sort)).prod) =
      (List.map (fun i => T (u i) ^ n i) (n.support.sort)).prod
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply, map_pow]
  have hT_sub : ∀ (u : K → S₀) (_ : ∀ i, ((u i).coeff 0).coeff 0 = 0) (a b : S₀),
      NovikovSuperSubstitution p e u a b →
      NovikovSuperSubstitution p e (fun i => T (u i)) (T a) (T b) := by
    intro u hu a b hab
    have hTu : ∀ i, ((T (u i)).coeff 0).coeff 0 = 0 := fun i => by
      rw [hT_apply, hu i, map_zero]
    obtain ⟨out, hout⟩ :=
      novikovSuperSubstitution_exists (par := p) (energy := e) hp hfin (fun i => T (u i)) hTu (T a)
    suffices hEq : out = T b by rwa [← hEq]
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
    let s1 := (novikovSuper_monomials_finite (par := p) (energy := e) hp hfin u hu d n).toFinset
    let s2 := (novikovSuper_monomials_finite (par := p) (energy := e) hp hfin
      (fun i => T (u i)) hTu d n).toFinset
    have h1 := novikovSuperSubstitution_coeff_eq_sum hab d n (s1 ∪ s2)
      (fun t ht => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ht))
    have h2 := novikovSuperSubstitution_coeff_eq_sum hout d n (s1 ∪ s2)
      (fun t ht => Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ht))
    rw [h2, hT_apply, h1, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, hT_apply, ← hT_apply (NovikovSeries.single t.1 1 * mon u t.2) d n,
      map_mul, hT_single_one, hT_mon]
  -- `T` fixes `f` because `f` has only even Laurent exponents.
  have hTf : (fun i => T (f i)) = f := by
    funext i
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    apply HahnSeries.ext; funext k
    rw [hT_apply, hρ_apply]
    by_cases h0 : (((f i).coeff d).coeff m).coeff k = 0
    · rw [h0, mul_zero]
    · obtain ⟨l, hl⟩ := even_iff_two_dvd.mp (hfeven i d m k h0)
      rw [hl, zpow_mul]
      have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
      rw [hsq, one_zpow, one_mul]
  -- Therefore `T ∘ F` is also an admissible coordinate inverse of `f`.
  have hFspec := (isAdmissibleCoordinateInverse_iff p e f F).mp hF
  have hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0 := fun i => (hFspec i).1
  have hTF_inv : IsAdmissibleCoordinateInverse p e f (fun i => T (F i)) := by
    rw [isAdmissibleCoordinateInverse_iff]
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hT_apply, hF0 i, map_zero]
    · have h := hT_sub F hF0 (f i) (gen i) (hFspec i).2.1
      rw [hT_gen i, congrFun hTf i] at h
      exact h
    · have h := hT_sub f hf0 (F i) (gen i) (hFspec i).2.2
      rw [hT_gen i, hTf] at h
      exact h
  have hTF : (fun i => T (F i)) = F := huniq (fun i => T (F i)) hTF_inv
  -- Read off even support of `F` from `T (F i) = F i`.
  intro i d m k hne
  by_contra hnot
  obtain ⟨l, hl⟩ := Int.not_even_iff_odd.mp hnot
  subst hl
  have heq : (((T (F i)).coeff d).coeff m).coeff (2 * l + 1) =
      (((F i).coeff d).coeff m).coeff (2 * l + 1) := by
    rw [congrFun hTF i]
  rw [hT_apply, hρ_apply, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul] at heq
  have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [hsq, one_zpow, one_mul, zpow_one, neg_one_mul] at heq
  have h2 : (2 : ℂ) * (((F i).coeff d).coeff m).coeff (2 * l + 1) = 0 := by
    linear_combination -heq
  exact hne ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- Parity compatibility of the admissible inverse coordinate `F` for the Iritani blowup
reconstruction input: every nonzero coefficient `((F i).coeff d).coeff m` satisfies
`(oddDegree p m : ZMod 2) = p i`. -/
theorem inverseCoordinate_parity
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let degV : K → ℤ := Sum.elim (fun i => i.1)
      (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
    let wt (d : DX) (m : K →₀ ℕ) (k z : ℤ) :=
      lattice.1.2.2.2 (d.val, 0) + m.sum (fun i a => (a : ℤ) * (2 - deg i)) +
        (if Even r then -2 else -1) * k + 2 * z
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h
      bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R),
      actual coords Ψ M →
      let f (i : K) := coords i - scalar (((coords i).coeff 0).coeff 0)
      ∀ (hInvN : ∃! F, IsAdmissibleCoordinateInverse p e f F),
      let F := iritaniCoordinateInverse p e f hInvN
      (∀ i d m k, (((F i).coeff d).coeff m).coeff k ≠ 0 → wt d m k 0 = 2 - degV i) →
      ∀ i d m, ((F i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i := by
  classical
  intro K DX e p S₀ R scalar deg lattice degV wt actual coords Ψ M hactual f hInvN F hHomF
  have hF_spec : IsAdmissibleCoordinateInverse p e f F :=
    iritaniCoordinateInverse_spec p e f hInvN
  have huniq : ∀ F', IsAdmissibleCoordinateInverse p e f F' → F' = F := by
    intro F' hF'
    have h1 := hInvN.unique hF' hF_spec
    exact h1
  have hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0 := by
    intro i
    change (((coords i - scalar (((coords i).coeff 0).coeff 0)).coeff 0).coeff 0) = 0
    rw [NovikovSeries.coeff_sub, SuperMvPowerSeries.coeff_sub,
      NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_zero_C, sub_self]
  have hPosFin := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hp : ∀ d : DX, d ≠ 0 → 0 < e d := hPosFin.1
  have hfin : ∀ c : ℝ, {d : DX | e d < c}.Finite := hPosFin.2
  have hlatEven : ∀ l, Even (lattice.1.2.2.2 l) :=
    (blowupExponentFacts X I r hr codimension g).2.2.2.2
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hsumCast (m : K →₀ ℕ) :
      ((m.sum (fun j a => (a : ℤ) * (2 - deg j)) : ℤ) : ZMod 2) =
        (TauCeti.oddDegree p m : ZMod 2) := by
    induction m using Finsupp.induction with
    | zero =>
      simp [map_zero]
    | single_add j a m' hj ha ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
        Finsupp.sum_single_index (by simp), Int.cast_add, ih,
        map_add, Nat.cast_add, TauCeti.oddDegree_single]
      congr 1
      have hdegj : (deg j : ZMod 2) = p j := by
        cases j <;> exact Int.cast_natCast _
      have hpj : p j = 0 ∨ p j = 1 := by
        have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        exact h (p j)
      push_cast
      rw [h2z, hdegj]
      rcases hpj with h0 | h1
      · simp [h0]
      · simp [h1]
  have hdegVCast (i : K) : (degV i : ZMod 2) = p i := by
    cases i with
    | inl i => exact Int.cast_natCast _
    | inr i =>
      show (((i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2 : ℤ) : ZMod 2) = (i.1 : ZMod 2)
      push_cast
      rw [h2z, zero_mul, add_zero, add_zero]
  have hEvenTerm : ∀ i d m k, (((F i).coeff d).coeff m).coeff k ≠ 0 →
      (((if Even r then (-2 : ℤ) else -1) * k : ℤ) : ZMod 2) = 0 := by
    by_cases hrEven : Even r
    · intro i d m k _
      rw [ite_eq_left hrEven]
      push_cast
      rw [h2z]
      simp
    · have hfeven : ∀ i d m k, (((f i).coeff d).coeff m).coeff k ≠ 0 → Even k := by
        obtain ⟨curve, -, hfam, -⟩ := (iritaniReconstructionInputSeries_def X I r hr codimension g
          ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M).mp hactual
        obtain ⟨_, _, _, _, hcoords, -⟩ :=
          (isTranslatedSliceCoordinateFamily_iff p e _ curve (if Even r then 1 else 2) _ _
            coords _).mp hfam
        have hceven : ∀ i d m k, (((coords i).coeff d).coeff m).coeff k ≠ 0 → Even k := by
          intro i d m k hne
          have hc := hcoords i d m k
          rw [ite_eq_right hrEven] at hc
          by_contra hnot
          have hndvd : ¬ ((2 : ℕ) : ℤ) ∣ k := fun hd => hnot (even_iff_two_dvd.mpr (by simpa using hd))
          rw [ite_eq_right hndvd] at hc
          exact hne hc
        intro i d m k hne
        change (((coords i - scalar (((coords i).coeff 0).coeff 0)).coeff d).coeff m).coeff k ≠ 0
          at hne
        rw [NovikovSeries.coeff_sub, SuperMvPowerSeries.coeff_sub, HahnSeries.coeff_sub] at hne
        by_cases h1 : (((coords i).coeff d).coeff m).coeff k = 0
        · rw [h1, zero_sub, neg_ne_zero] at hne
          by_cases hd : d = 0
          · subst hd
            by_cases hm : m = 0
            · subst hm
              rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_zero_C] at hne
              exact hceven i 0 0 k hne
            · rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C_of_ne_zero hm,
                HahnSeries.coeff_zero] at hne
              exact absurd rfl hne
          · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero,
              HahnSeries.coeff_zero] at hne
            exact absurd rfl hne
        · exact hceven i d m k h1
      have hFeven := laurentEvenSupport_of_admissibleInverse p e hp hfin f F hf0 hfeven hF_spec huniq
      intro i d m k hne
      rw [ite_eq_right hrEven]
      obtain ⟨l, hl⟩ := even_iff_two_dvd.mp (hFeven i d m k hne)
      rw [hl]
      push_cast
      rw [h2z]
      simp
  intro i d m hne
  have hex : ∃ k : ℤ, (((F i).coeff d).coeff m).coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (HahnSeries.ext (funext hall))
  obtain ⟨k, hk⟩ := hex
  have hwt := hHomF i d m k hk
  have hcast := congrArg (Int.cast : ℤ → ZMod 2) hwt
  change ((lattice.1.2.2.2 (d.val, 0) + m.sum (fun j a => (a : ℤ) * (2 - deg j)) +
      (if Even r then -2 else -1) * k + 2 * (0 : ℤ) : ℤ) : ZMod 2) =
    ((2 - degV i : ℤ) : ZMod 2) at hcast
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (hlatEven (d.val, 0))
  have hlat0 : ((lattice.1.2.2.2 (d.val, 0) : ℤ) : ZMod 2) = 0 := by
    rw [ht]; push_cast; rw [h2z, zero_mul]
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  rw [Int.cast_add, Int.cast_add, Int.cast_add, hlat0, hsumCast m,
    hEvenTerm i d m k hk, Int.cast_sub, hdegVCast i] at hcast
  simp only [mul_zero, Int.cast_zero, zero_add, add_zero, Int.cast_ofNat, h2z, zero_sub,
    hneg] at hcast
  exact hcast

end HodgeAtoms
