module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.ordered_inverse
import Mathlib.RingTheory.HahnSeries.Multiplication

public noncomputable section

open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Row-sum characterization of admissible loop bulk substitution `IsLoopBulkSubstitution p e u a b`
when `u` has vanishing constant term at zero: `b` is obtained from `a` by the finite sum over
contributing monomials weighted by `HahnSeries.mapRingHom LaurentPolynomial.C` of the scalar
monomial substitution coefficients. -/
theorem loopBulkSubstitution_iff_rowSum
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (a b : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) :
    IsLoopBulkSubstitution p e u a b ↔
    ∀ (d : D) (m : K →₀ ℕ),
      (b.coeff d).coeff m =
        ∑ t ∈ (novikovSuper_monomials_finite (par := p) (energy := e) hp hfin u hu d m).toFinset,
          HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
            (((NovikovSeries.single t.1 1 *
                (List.map (fun i => u i ^ t.2 i) (t.2.support.sort)).prod).coeff d).coeff m) *
          (a.coeff t.1).coeff t.2 := by
  classical
  let Lc := LaurentSeries ℂ
  let Ac := LaurentSeries (LaurentPolynomial ℂ)
  let S₀ := 𝒮(p, e, Lc)
  let R := 𝒮(p, e, Ac)
  let ι : Lc →+* Ac := HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  let mon (n : K →₀ ℕ) : S₀ :=
    (List.map (fun i => u i ^ n i) (n.support.sort)).prod
  let w (t x : D × (K →₀ ℕ)) : Lc :=
    ((NovikovSeries.single t.1 1 * mon t.2).coeff x.1).coeff x.2
  let N (x : D × (K →₀ ℕ)) : Finset (D × (K →₀ ℕ)) :=
    (novikovSuper_monomials_finite (par := p) (energy := e) hp hfin u hu x.1 x.2).toFinset
  let projH (z : ℤ) (v : Ac) : Lc :=
    { coeff := fun k => (v.coeff k).coeff z
      isPWO_support' := v.isPWO_support'.mono fun k hk h0 => hk (by dsimp only; simp [h0]) }
  have hprojH_coeff (z : ℤ) (v : Ac) (k : ℤ) : (projH z v).coeff k = (v.coeff k).coeff z := rfl
  have hprojH_supp (z : ℤ) (v : Ac) : (projH z v).support ⊆ v.support :=
    fun k hk h0 => hk (by simp [hprojH_coeff, h0])
  have hlp_sum (s : Finset (ℤ × ℤ)) (g : ℤ × ℤ → LaurentPolynomial ℂ) (z : ℤ) :
      (∑ i ∈ s, g i).coeff z = ∑ i ∈ s, (g i).coeff z := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  have hprojH_sum (z : ℤ) (s : Finset (D × (K →₀ ℕ))) (g : (D × (K →₀ ℕ)) → Ac) (k : ℤ) :
      ((∑ i ∈ s, g i).coeff k).coeff z = ∑ i ∈ s, ((g i).coeff k).coeff z := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, HahnSeries.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  have hprojH_mul (z : ℤ) (l : Lc) (v : Ac) :
      projH z (ι l * v) = l * projH z v := by
    apply HahnSeries.ext; funext k
    rw [hprojH_coeff]
    have hιsupp : (ι l).support ⊆ l.support := by
      rw [HahnSeries.mapRingHom_apply]
      exact HahnSeries.support_map_subset l
        (ZeroHomClass.toZeroHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ))
    rw [HahnSeries.coeff_mul_left' l.isPWO_support hιsupp,
      HahnSeries.coeff_mul_right' v.isPWO_support (hprojH_supp z v),
      hlp_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [HahnSeries.coeff_mapRingHom, LaurentPolynomial.coeff_C_mul, hprojH_coeff]
  let slice (z : ℤ) (x : R) : S₀ :=
    { coeff := fun d =>
        { coeff := fun m => projH z ((x.coeff d).coeff m)
          coeff_eq_zero_of_not_oddSquarefree := fun hm => by
            apply HahnSeries.ext; funext k
            rw [hprojH_coeff, SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm]
            simp only [HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] }
      finite_lt := fun C => (hfin C).subset fun _ h => h.2 }
  -- Construct the candidate output `b0` from the row sum.
  let b0 : R :=
    { coeff := fun d =>
        { coeff := fun m => ∑ t ∈ N (d, m), ι (w t (d, m)) * (a.coeff t.1).coeff t.2
          coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
            refine Finset.sum_eq_zero fun t _ => ?_
            have hw0 : w t (d, m) = 0 :=
              SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm
            rw [hw0, map_zero, zero_mul] }
      finite_lt := fun C => (hfin C).subset fun _ h => h.2 }
  have hb0_sub : IsLoopBulkSubstitution p e u a b0 := by
    rw [isLoopBulkSubstitution_iff]
    intro z
    refine ⟨slice z a, slice z b0, fun d m k => ⟨rfl, rfl⟩, ?_⟩
    obtain ⟨out, hout⟩ :=
      novikovSuperSubstitution_exists (par := p) (energy := e) hp hfin u hu (slice z a)
    suffices hEq : out = slice z b0 by rwa [← hEq]
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    have hsum := novikovSuperSubstitution_coeff_eq_sum hout d m (N (d, m))
      (fun t ht => (Set.Finite.mem_toFinset _).mpr ht)
    rw [hsum]
    apply HahnSeries.ext; funext k
    change (∑ t ∈ N (d, m), projH z ((a.coeff t.1).coeff t.2) * w t (d, m)).coeff k =
      ((∑ t ∈ N (d, m), ι (w t (d, m)) * (a.coeff t.1).coeff t.2).coeff k).coeff z
    rw [hprojH_sum]
    have hHsum : ∀ (s : Finset (D × (K →₀ ℕ))) (g : (D × (K →₀ ℕ)) → Lc),
        (∑ t ∈ s, g t).coeff k = ∑ t ∈ s, (g t).coeff k := by
      intro s g
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, HahnSeries.coeff_add, ih]
    rw [hHsum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hmul := congrArg (fun x : Lc => x.coeff k) (hprojH_mul z (w t (d, m)) ((a.coeff t.1).coeff t.2))
    rw [hprojH_coeff] at hmul
    rw [hmul, mul_comm]
  constructor
  · intro hab d m
    have hEq : b = b0 := IsLoopBulkSubstitution_unique_output p e u a b b0 hab hb0_sub
    rw [hEq]
  · intro hrow
    have hEq : b = b0 := by
      refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
      exact hrow d m
    rwa [hEq]

/-- Substituting a family `u` with vanishing constant term at zero preserves the `(0, 0)`
coefficient of a loop bulk series. -/
theorem loopBulkSubstitution_origin
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (a b : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)))
    (hab : IsLoopBulkSubstitution p e u a b) :
    (b.coeff 0).coeff 0 = (a.coeff 0).coeff 0 := by
  rw [isLoopBulkSubstitution_iff] at hab
  apply HahnSeries.ext; funext k
  apply LaurentPolynomial.ext; intro z
  obtain ⟨az, bz, hslice, hsub⟩ := hab z
  have horig := novikovSuperSubstitution_origin (par := p) (energy := e) hp hu hsub
  have h1 := (hslice 0 0 k).2
  have h2 := (hslice 0 0 k).1
  rw [← h1, ← h2, horig]

/-- If the `z`-th loop slice of `a` is supported only at `(0, 0)` (in particular if it vanishes or
is a constant series), then any admissible loop bulk substitution by a family `u` with vanishing
constant term at zero leaves the `z`-th loop slice unchanged. -/
theorem loopBulkSubstitution_const_slice_eq
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (a b : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)))
    (hab : IsLoopBulkSubstitution p e u a b)
    (z : ℤ)
    (hconst : ∀ (d : D) (m : K →₀ ℕ) (k : ℤ), (d ≠ 0 ∨ m ≠ 0) →
      (((a.coeff d).coeff m).coeff k).coeff z = 0) :
    ∀ (d : D) (m : K →₀ ℕ) (k : ℤ),
      (((b.coeff d).coeff m).coeff k).coeff z = (((a.coeff d).coeff m).coeff k).coeff z := by
  classical
  rw [isLoopBulkSubstitution_iff] at hab
  obtain ⟨az, bz, hslice, hsub⟩ := hab z
  intro d m k
  rw [← (hslice d m k).2, ← (hslice d m k).1]
  have haz_zero : ∀ t : D × (K →₀ ℕ), t ≠ (0, 0) → (az.coeff t.1).coeff t.2 = 0 := by
    intro t ht
    apply HahnSeries.ext; funext l
    rw [(hslice t.1 t.2 l).1, HahnSeries.coeff_zero]
    apply hconst t.1 t.2 l
    by_contra hnot
    push Not at hnot
    exact ht (Prod.ext hnot.1 hnot.2)
  let s : Finset (D × (K →₀ ℕ)) :=
    insert (0, 0) (novikovSuper_monomials_finite (par := p) (energy := e) hp hfin u hu d m).toFinset
  have hsum := novikovSuperSubstitution_coeff_eq_sum hsub d m s
    (fun t ht => Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr ht))
  rw [hsum, Finset.sum_eq_single_of_mem (0, 0) (Finset.mem_insert_self _ _) (fun t _ ht => by
    rw [haz_zero t ht, zero_mul])]
  rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one]
  by_cases hdm : d = 0 ∧ m = 0
  · rcases hdm with ⟨rfl, rfl⟩
    rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one,
      ite_eq_left rfl, mul_one]
  · have hzero_rhs : (az.coeff d).coeff m = 0 := haz_zero (d, m) (fun h => hdm ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
    rw [hzero_rhs]
    by_cases hd : d = 0
    · subst hd
      have hm : m ≠ 0 := fun hm => hdm ⟨rfl, hm⟩
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one,
        ite_eq_right hm, mul_zero]
    · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero, mul_zero]

/-- Slice-by-slice ordered inverse and injectivity for `IsLoopBulkSubstitution`: under the
hypotheses of `orderedInverse`, loop bulk substitution by `F` is reversed by `f` and is injective
on its inputs. -/
theorem loopBulkSubstitution_orderedInverse
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (f F : K → 𝒮(p, e, LaurentSeries ℂ))
    (hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0)
    (hF : IsAdmissibleCoordinateInverse p e f F)
    (hpar : ∀ i d m, ((F i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i) :
    (∀ a b : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)),
      IsLoopBulkSubstitution p e F a b → IsLoopBulkSubstitution p e f b a) ∧
    (∀ a a' b : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)),
      IsLoopBulkSubstitution p e F a b → IsLoopBulkSubstitution p e F a' b → a = a') := by
  have hord := orderedInverse p e hp hfin f F hf0 hF hpar
  refine ⟨?_, ?_⟩
  · intro a b hab
    rw [isLoopBulkSubstitution_iff] at hab ⊢
    intro z
    obtain ⟨az, bz, hslice, hsub⟩ := hab z
    exact ⟨bz, az, fun d m k => ⟨(hslice d m k).2, (hslice d m k).1⟩, hord.1 az bz hsub⟩
  · intro a a' b hab ha'b
    rw [isLoopBulkSubstitution_iff] at hab ha'b
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    apply HahnSeries.ext; funext k
    apply LaurentPolynomial.ext; intro z
    obtain ⟨az, bz, hs1, hsub1⟩ := hab z
    obtain ⟨a'z, b'z, hs2, hsub2⟩ := ha'b z
    have hbz : bz = b'z := by
      refine NovikovSeries.ext fun d' => SuperMvPowerSeries.ext (funext fun m' => ?_)
      apply HahnSeries.ext; funext k'
      rw [(hs1 d' m' k').2, (hs2 d' m' k').2]
    subst hbz
    have haz : az = a'z := hord.2 az a'z bz hsub1 hsub2
    rw [← (hs1 d m k).1, ← (hs2 d m k).1, haz]

/-- The origin projection `a ↦ single 0 (C ((a.coeff 0).coeff 0))` is an idempotent ring
endomorphism of `𝒮(p, e, A)` when `e` is positive on nonzero classes, so applying it entrywise to
matrices preserves multiplication, the identity matrix, units, and `Ring.inverse`. -/
theorem origin_ringHom_matrix
    {D K A : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d) :
    let R := 𝒮(p, e, A)
    let origin (a : R) : R :=
      NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))
    (∀ a, origin (origin a) = origin a) ∧
    (∀ (M₁ M₂ : Matrix K K R), (M₁ * M₂).map origin = M₁.map origin * M₂.map origin) ∧
    ((1 : Matrix K K R).map origin = 1) ∧
    (∀ (M : Matrix K K R), IsUnit M →
      IsUnit (M.map origin) ∧ (Ring.inverse M).map origin = Ring.inverse (M.map origin)) := by
  classical
  intro R origin
  have horig_idem : ∀ a : R, origin (origin a) = origin a := by
    intro a
    show NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A)
      (((NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))).coeff 0).coeff 0)) =
      origin a
    rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_zero_C]
  let origHom : R →+* R :=
    { toFun := origin
      map_one' := by
        refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
        show ((NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A)
          (((1 : R).coeff 0).coeff 0))).coeff d).coeff m = ((1 : R).coeff d).coeff m
        rw [NovikovSeries.coeff_one, ite_eq_left rfl,
          SuperMvPowerSeries.coeff_one, ite_eq_left rfl]
        by_cases hd : d = 0
        · subst hd
          rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_one,
            ite_eq_left rfl,
            SuperMvPowerSeries.coeff_C, SuperMvPowerSeries.coeff_one]
        · rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_one,
            ite_eq_right hd]
      map_zero' := by
        refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
        show ((NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A)
          (((0 : R).coeff 0).coeff 0))).coeff d).coeff m = ((0 : R).coeff d).coeff m
        rw [NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero, map_zero,
          NovikovSeries.single_zero]
      map_add' := fun a b => by
        refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
        show ((NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A)
          (((a + b).coeff 0).coeff 0))).coeff d).coeff m =
          ((origin a + origin b).coeff d).coeff m
        rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, NovikovSeries.coeff_add,
          SuperMvPowerSeries.coeff_add]
        by_cases hd : d = 0
        · subst hd
          rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same,
            NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C,
            SuperMvPowerSeries.coeff_C, SuperMvPowerSeries.coeff_C]
          split_ifs <;> simp
        · rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_single_of_ne hd,
            NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero, add_zero]
      map_mul' := fun a b => by
        refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
        have h0mul : ((a * b).coeff 0).coeff 0 = (a.coeff 0).coeff 0 * (b.coeff 0).coeff 0 := by
          rw [novikovSuper_coeff_zero_mul hp a b, superCoeff_mul _ _ (oddSquarefree_zero p)]
          have hanti : Finset.HasAntidiagonal.antidiagonal (0 : K →₀ ℕ) = {(0, 0)} := by
            ext q
            simp [Prod.ext_iff]
          rw [hanti, Finset.sum_singleton]
          have hk0 : koszulExponent p 0 0 = 0 := by
            rw [TauCeti.koszulExponent_apply]
            simp
          rw [hk0, pow_zero, one_smul]
        show ((NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A)
          (((a * b).coeff 0).coeff 0))).coeff d).coeff m =
          ((origin a * origin b).coeff d).coeff m
        rw [h0mul]
        change ((NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A)
          ((a.coeff 0).coeff 0 * (b.coeff 0).coeff 0))).coeff d).coeff m =
          (((NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A)
            ((a.coeff 0).coeff 0))) * origin b).coeff d).coeff m
        rw [NovikovSeries.coeff_single_zero_mul, SuperMvPowerSeries.coeff_C_mul]
        by_cases hd : d = 0
        · subst hd
          rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same,
            SuperMvPowerSeries.coeff_C, SuperMvPowerSeries.coeff_C]
          split_ifs <;> simp
        · rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_single_of_ne hd,
            SuperMvPowerSeries.coeff_zero, mul_zero] }
  let matHom : Matrix K K R →+* Matrix K K R :=
    { toFun := fun M => M.map origin
      map_one' := Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.one_apply]
        by_cases hij : i = j
        · rw [ite_eq_left hij]
          exact origHom.map_one
        · rw [ite_eq_right hij]
          exact origHom.map_zero
      map_zero' := Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.zero_apply]
        exact origHom.map_zero
      map_add' := fun M₁ M₂ => Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.map_apply, Matrix.map_apply]
        exact origHom.map_add (M₁ i j) (M₂ i j)
      map_mul' := fun M₁ M₂ => Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]
        change origHom (∑ l : K, M₁ i l * M₂ l j) = ∑ l : K, origHom (M₁ i l) * origHom (M₂ l j)
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => origHom.map_mul (M₁ i l) (M₂ l j) }
  have hmat_apply (M : Matrix K K R) : matHom M = M.map origin := rfl
  refine ⟨horig_idem, fun M₁ M₂ => ?_, ?_, fun M hM => ?_⟩
  · simpa [hmat_apply] using matHom.map_mul M₁ M₂
  · simpa [hmat_apply] using matHom.map_one
  · have hUnit : IsUnit (matHom M) := hM.map matHom
    refine ⟨hUnit, ?_⟩
    have hmul : matHom (Ring.inverse M) * matHom M = 1 := by
      rw [← matHom.map_mul, Ring.inverse_mul_cancel M hM, matHom.map_one]
    calc
      matHom (Ring.inverse M) = matHom (Ring.inverse M) * (matHom M * Ring.inverse (matHom M)) := by
        rw [Ring.mul_inverse_cancel (matHom M) hUnit, mul_one]
      _ = (matHom (Ring.inverse M) * matHom M) * Ring.inverse (matHom M) := by rw [mul_assoc]
      _ = Ring.inverse (matHom M) := by rw [hmul, one_mul]

/-- Entrywise coefficient formulas for multiplying a matrix of Novikov super-series on the left or
right by a constant (origin-fixed) matrix. -/
theorem const_matrix_mul_coeff
    {D K A : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (C M : Matrix K K (𝒮(p, e, A)))
    (hC : C.map (fun a => NovikovSeries.single 0
      (SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))) = C)
    (i j : K) (d : D) (m : K →₀ ℕ) :
    (((C * M) i j).coeff d).coeff m =
      ∑ l : K, ((C i l).coeff 0).coeff 0 * ((M l j).coeff d).coeff m ∧
    (((M * C) i j).coeff d).coeff m =
      ∑ l : K, ((M i l).coeff d).coeff m * ((C l j).coeff 0).coeff 0 := by
  have hCentry (a b : K) :
      C a b = NovikovSeries.single 0
        (SuperMvPowerSeries.C p (AlgHom.id A A) (((C a b).coeff 0).coeff 0)) := by
    have h := congrFun (congrFun hC a) b
    simpa [Matrix.map_apply] using h.symm
  constructor
  · rw [Matrix.mul_apply, NovikovSeries.coeff_sum, superCoeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [hCentry i l]
    rw [NovikovSeries.coeff_single_zero_mul, SuperMvPowerSeries.coeff_C_mul]
  · rw [Matrix.mul_apply, NovikovSeries.coeff_sum, superCoeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [hCentry l j]
    have hpow : (AlgHom.id A A) ^ oddDegree p m = AlgHom.id A A := one_pow _
    rw [NovikovSeries.coeff_mul_single_zero, SuperMvPowerSeries.coeff_mul_C, hpow,
      AlgHom.id_apply]

/-- Left multiplication by an origin-fixed matrix preserves entrywise admissible loop bulk
substitution. -/
theorem loopBulkSubstitution_matrix_const_mul
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (C M₁ M₂ : Matrix K K (𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))))
    (hC : C.map (fun a => NovikovSeries.single 0
      (SuperMvPowerSeries.C p (AlgHom.id _ _) ((a.coeff 0).coeff 0))) = C)
    (hsub : ∀ i j, IsLoopBulkSubstitution p e u (M₁ i j) (M₂ i j)) :
    ∀ i j, IsLoopBulkSubstitution p e u ((C * M₁) i j) ((C * M₂) i j) := by
  intro i j
  rw [loopBulkSubstitution_iff_rowSum p e hp hfin u hu]
  intro d m
  rw [(const_matrix_mul_coeff p e C M₂ hC i j d m).1]
  have hrow : ∀ l : K,
      ((M₂ l j).coeff d).coeff m =
        ∑ t ∈ (novikovSuper_monomials_finite (par := p) (energy := e) hp hfin u hu d m).toFinset,
          HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
            (((NovikovSeries.single t.1 1 *
                (List.map (fun r => u r ^ t.2 r) (t.2.support.sort)).prod).coeff d).coeff m) *
          ((M₁ l j).coeff t.1).coeff t.2 :=
    fun l => (loopBulkSubstitution_iff_rowSum p e hp hfin u hu (M₁ l j) (M₂ l j)).mp (hsub l j) d m
  trans (∑ l : K, ∑ t ∈ (novikovSuper_monomials_finite (par := p) (energy := e) hp hfin u hu d m).toFinset,
      ((C i l).coeff 0).coeff 0 *
        (HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
            (((NovikovSeries.single t.1 1 *
                (List.map (fun r => u r ^ t.2 r) (t.2.support.sort)).prod).coeff d).coeff m) *
          ((M₁ l j).coeff t.1).coeff t.2))
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [hrow l, Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [(const_matrix_mul_coeff p e C M₁ hC i j t.1 t.2).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

end HodgeAtoms
