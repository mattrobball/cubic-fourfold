module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
public import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
public import TauCeti.Geometry.Toric.Algebraic.Normal
public import TauCeti.Geometry.Toric.Algebraic.TorusAction.Action
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.torus_spectrum
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open TauCeti.Toric
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- The `j`-th coordinate character of `(Fin n → ℤ)`. -/
def weightedCoordChar {n : ℕ} (j : Fin n) : (Fin n → ℤ) →+ ℤ where
  toFun v := v j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem weightedCoordChar_apply {n : ℕ} (j : Fin n) (v : Fin n → ℤ) :
    weightedCoordChar j v = v j := by
  simp [weightedCoordChar]

theorem weightedCoordChar_single {n : ℕ} (j k : Fin n) :
    weightedCoordChar j (Pi.single k 1) = if k = j then 1 else 0 := by
  simp [weightedCoordChar, Pi.single_apply, eq_comm]

/-- The cone spanned by the coordinate rays outside `I`. -/
noncomputable def weightedCone {n : ℕ} (I : Set (Fin n)) : PointedCone ℝ (Fin n → ℝ) :=
  PointedCone.hull ℝ
    (((Int.castAddHom ℝ).compLeft (Fin n)) '' ((fun j => Pi.single j (1 : ℤ)) '' {j | j ∉ I}))

theorem mem_weightedCone_dualSemigroup_iff {n : ℕ} (I : Set (Fin n))
    (m : (Fin n → ℤ) →+ ℤ) :
    m ∈ dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I) ↔
      ∀ j ∉ I, 0 ≤ m (Pi.single j 1) := by
  classical
  rw [weightedCone, mem_dualSemigroup_hull_image]
  constructor
  · intro h j hj
    exact h (Pi.single j 1) ⟨j, hj, rfl⟩
  · intro h v hv
    obtain ⟨j, hj, rfl⟩ := hv
    exact h j hj

theorem weightedCoordChar_mem_dualSemigroup {n : ℕ} (I : Set (Fin n)) (j : Fin n) :
    weightedCoordChar j ∈
      dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I) := by
  rw [mem_weightedCone_dualSemigroup_iff]
  intro k _
  rw [weightedCoordChar_single]
  split <;> norm_num

theorem neg_weightedCoordChar_mem_dualSemigroup {n : ℕ} {I : Set (Fin n)} {j : Fin n}
    (hj : j ∈ I) :
    -weightedCoordChar j ∈
      dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I) := by
  rw [mem_weightedCone_dualSemigroup_iff]
  intro k hk
  have hkj : k ≠ j := fun h => hk (h ▸ hj)
  simp [weightedCoordChar_single, hkj]

theorem addMonoidHom_eq_sum_weightedCoordChar {n : ℕ} (m : (Fin n → ℤ) →+ ℤ) (v : Fin n → ℤ) :
    m v = ∑ j, m (Pi.single j 1) * v j := by
  classical
  have hv : v = ∑ j, (Pi.single j (v j) : Fin n → ℤ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsingle : (Pi.single j (v j) : Fin n → ℤ) =
      v j • (Pi.single j (1 : ℤ) : Fin n → ℤ) := by
    ext k
    by_cases hk : k = j
    · simp [Pi.single_apply, Pi.smul_apply, hk]
    · simp [Pi.single_apply, Pi.smul_apply, hk, Ne.symm hk]
  rw [hsingle, map_zsmul, smul_eq_mul, mul_comm]

theorem weightedCone_isLatticeRational {n : ℕ} (I : Set (Fin n)) :
    IsLatticeRational ((Int.castAddHom ℝ).compLeft (Fin n)) (weightedCone I) := by
  classical
  rw [isLatticeRational_iff]
  refine ⟨(Finset.univ.filter (· ∉ I)).image (fun j => Pi.single j (1 : ℤ)), ?_⟩
  rw [weightedCone]
  congr 2
  simp [Finset.coe_image, Finset.coe_filter]

theorem weightedCone_salient {n : ℕ} (I : Set (Fin n)) :
    ((weightedCone I : PointedCone ℝ (Fin n → ℝ)) : ConvexCone ℝ (Fin n → ℝ)).Salient := by
  classical
  refine ConvexCone.Salient.anti ?_ ConvexCone.salient_positive
  intro x hx
  obtain ⟨c, hc, hc0, rfl⟩ := PointedCone.mem_hull_set.mp hx
  rw [ConvexCone.mem_positive, Pi.le_def]
  intro j
  simp only [Finsupp.sum, Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun y hy => ?_
  have hy' := hc hy
  obtain ⟨v, ⟨k, _, rfl⟩, rfl⟩ := hy'
  have hcoord : (0 : ℝ) ≤ (((Int.castAddHom ℝ).compLeft (Fin n))
      (Pi.single k (1 : ℤ) : Fin n → ℤ)) j := by
    by_cases hjk : j = k
    · simp [AddMonoidHom.compLeft_apply, Pi.single_apply, hjk]
    · simp [AddMonoidHom.compLeft_apply, Pi.single_apply, hjk, Ne.symm hjk]
  exact mul_nonneg (hc0 _) hcoord

theorem weightedCone_isToricCone {n : ℕ} (I : Set (Fin n)) :
    IsToricCone ((Int.castAddHom ℝ).compLeft (Fin n)) (weightedCone I) :=
  ⟨weightedCone_isLatticeRational I, weightedCone_salient I⟩

/-- The sum of the coordinate characters indexed by a finset. -/
noncomputable def weightedUChar {n : ℕ} (s : Finset (Fin n)) : (Fin n → ℤ) →+ ℤ :=
  ∑ i ∈ s, weightedCoordChar i

theorem weightedUChar_apply {n : ℕ} {s : Finset (Fin n)} (v : Fin n → ℤ) :
    weightedUChar s v = ∑ i ∈ s, v i := by
  simp [weightedUChar, AddMonoidHom.coe_finsetSum, Finset.sum_apply]

theorem weightedUChar_single {n : ℕ} {s : Finset (Fin n)} (j : Fin n) :
    weightedUChar s (Pi.single j 1) = if j ∈ s then 1 else 0 := by
  rw [weightedUChar_apply]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, Finset.sum_eq_single j (fun i _ hij => by
      have hji : j ≠ i := Ne.symm hij
      simp [Pi.single_apply, hji]) (fun h => absurd hj h)]
    simp
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    simp [Pi.single_apply, hji]

theorem exists_nat_add_weightedUChar_mem {n : ℕ} {I : Set (Fin n)} {s : Finset (Fin n)}
    (hsI : ∀ j ∈ s, j ∈ I) (hscover : ∀ j ∈ I, j ∈ s)
    {m : (Fin n → ℤ) →+ ℤ}
    (hm : m ∈ dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)) :
    ∃ K : ℕ, m + K • weightedUChar s ∈
      dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I) ∧
      ∀ j, 0 ≤ (m + K • weightedUChar s) (Pi.single j 1) := by
  refine ⟨∑ j, (-(m (Pi.single j 1))).toNat, ?_, ?_⟩
  · rw [mem_weightedCone_dualSemigroup_iff] at hm ⊢
    intro j hj
    have hjI : (0 : ℤ) ≤ m (Pi.single j 1) := hm j hj
    have hjs : j ∉ s := fun h => hj (hsI j h)
    simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul,
      weightedUChar_single, ite_eq_right hjs, nsmul_eq_mul, mul_zero, add_zero]
    exact hjI
  · intro j
    have hK : (-(m (Pi.single j 1))).toNat ≤ ∑ k, (-(m (Pi.single k 1))).toNat :=
      Finset.single_le_sum (f := fun k => (-(m (Pi.single k 1))).toNat)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
    have hle : -(m (Pi.single j 1)) ≤ ((∑ k, (-(m (Pi.single k 1))).toNat : ℕ) : ℤ) := by
      have h1 : -(m (Pi.single j 1)) ≤ ((-(m (Pi.single j 1))).toNat : ℤ) := by omega
      exact h1.trans (by exact_mod_cast hK)
    by_cases hj : j ∈ I
    · have hjs : j ∈ s := hscover j hj
      simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul,
        weightedUChar_single, ite_eq_left hjs, nsmul_eq_mul, mul_one]
      omega
    · have hjI : (0 : ℤ) ≤ m (Pi.single j 1) := by
        rw [mem_weightedCone_dualSemigroup_iff] at hm
        exact hm j hj
      have hjs : j ∉ s := fun h => hj (hsI j h)
      simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul,
        weightedUChar_single, ite_eq_right hjs, nsmul_eq_mul, mul_zero, add_zero]
      exact hjI

/-- The algebra map from the polynomial ring to the dual semigroup algebra sending the
`j`-th variable to the `j`-th coordinate monomial. -/
noncomputable def weightedMvMap {n : ℕ} (I : Set (Fin n)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative
        (dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I))) :=
  MvPolynomial.aeval (fun j => MonoidAlgebra.single
    (Multiplicative.ofAdd ⟨weightedCoordChar j, weightedCoordChar_mem_dualSemigroup I j⟩) 1)

theorem weightedMvMap_X {n : ℕ} {I : Set (Fin n)} (j : Fin n) :
    weightedMvMap I (MvPolynomial.X j) = MonoidAlgebra.single
      (Multiplicative.ofAdd ⟨weightedCoordChar j, weightedCoordChar_mem_dualSemigroup I j⟩) 1 := by
  simp [weightedMvMap]

theorem weightedExpMonoidHom_apply_single {n : ℕ} (j : Fin n) :
    (∑ k, (Finsupp.single j (1 : ℕ)) k • weightedCoordChar k) =
      weightedCoordChar j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have hk0 : (Finsupp.single j (1 : ℕ)) k = 0 := by
      simp [Finsupp.single_apply, Ne.symm hk]
    simp [hk0]
  · simp

/-- The monoid homomorphism from exponent finsupps to the dual semigroup, sending an
exponent vector to the corresponding sum of coordinate characters. -/
noncomputable def weightedExpMonoidHom {n : ℕ} (I : Set (Fin n)) :
    Multiplicative (Fin n →₀ ℕ) →* Multiplicative
      (dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)) where
  toFun s := Multiplicative.ofAdd ⟨∑ j, (s.toAdd j) • weightedCoordChar j, by
    refine AddSubmonoid.sum_mem _ fun j _ => ?_
    exact AddSubmonoid.nsmul_mem _ (weightedCoordChar_mem_dualSemigroup I j) _⟩
  map_one' := by simp
  map_mul' a b := by
    rw [← ofAdd_add]
    congr 1
    apply Subtype.ext
    simp [toAdd_mul, Finsupp.add_apply, add_nsmul, Finset.sum_add_distrib]

theorem weightedExpMonoidHom_injective {n : ℕ} {I : Set (Fin n)} :
    Function.Injective (weightedExpMonoidHom I) := by
  intro a b hab
  rw [← ofAdd_toAdd a, ← ofAdd_toAdd b]
  congr 1
  ext j
  have key : ∀ s : Multiplicative (Fin n →₀ ℕ),
      (∑ k, (s.toAdd k) • weightedCoordChar k) (Pi.single j 1) = s.toAdd j := by
    intro s
    simp [AddMonoidHom.coe_finsetSum, Finset.sum_apply, AddMonoidHom.smul_apply,
      weightedCoordChar_single, nsmul_eq_mul, Pi.single_apply]
  have h := congrArg (fun y : Multiplicative
      (dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)) =>
        (Multiplicative.toAdd y).1 (Pi.single j 1)) hab
  simp only [weightedExpMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h
  have ha := key a
  have hb := key b
  rw [h] at ha
  exact_mod_cast ha.symm.trans hb

theorem weightedExpMonoidHom_ofAdd_single {n : ℕ} {I : Set (Fin n)} (j : Fin n) :
    weightedExpMonoidHom I (Multiplicative.ofAdd (Finsupp.single j (1 : ℕ))) =
      Multiplicative.ofAdd ⟨weightedCoordChar j, weightedCoordChar_mem_dualSemigroup I j⟩ := by
  apply Multiplicative.ext
  apply Subtype.ext
  simp only [weightedExpMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  exact weightedExpMonoidHom_apply_single j

theorem weightedMvMap_X_single {n : ℕ} {I : Set (Fin n)} (j : Fin n) :
    weightedMvMap I (AddMonoidAlgebra.single (Finsupp.single j (1 : ℕ)) (1 : ℂ)) =
      MonoidAlgebra.single
        (Multiplicative.ofAdd ⟨weightedCoordChar j, weightedCoordChar_mem_dualSemigroup I j⟩) 1 := by
  have hX : AddMonoidAlgebra.single (Finsupp.single j (1 : ℕ)) (1 : ℂ) =
      MvPolynomial.X j := rfl
  rw [hX]
  exact weightedMvMap_X j

theorem weightedMvMap_apply {n : ℕ} {I : Set (Fin n)}
    (x : MvPolynomial (Fin n) ℂ) :
    weightedMvMap I x =
      MonoidAlgebra.mapDomainRingHom ℂ (weightedExpMonoidHom I)
        ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (Fin n →₀ ℕ)) x) := by
  induction x using MvPolynomial.induction_on with
  | C a =>
      have hC : (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (Fin n →₀ ℕ))
          (MvPolynomial.C a) = MonoidAlgebra.single 1 a := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        simp
      simp [weightedMvMap, hC, MonoidAlgebra.mapDomain_single]
  | add x y hx hy => simp [hx, hy, MonoidAlgebra.mapDomain_add]
  | mul_X x j hx =>
      simp only [map_mul, hx, weightedMvMap_X_single, MvPolynomial.X, MvPolynomial.monomial,
        AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single,
        MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        weightedExpMonoidHom_ofAdd_single]

theorem weightedMvMap_injective {n : ℕ} {I : Set (Fin n)} :
    Function.Injective (weightedMvMap I) := by
  have hfun : (weightedMvMap I : MvPolynomial (Fin n) ℂ →
        MonoidAlgebra ℂ (Multiplicative
          (dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)))) =
      (MonoidAlgebra.mapDomainRingHom ℂ (weightedExpMonoidHom I)) ∘
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (Fin n →₀ ℕ)) :=
    funext weightedMvMap_apply
  rw [hfun]
  exact (MonoidAlgebra.mapDomain_injective weightedExpMonoidHom_injective).comp
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (Fin n →₀ ℕ)).injective

theorem weightedMvMap_prod_pow_X_eq_single {n : ℕ} {I : Set (Fin n)} (e : Fin n → ℕ)
    {m : (Fin n → ℤ) →+ ℤ}
    (hm : m ∈ dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I))
    (hval : (∑ j, (e j) • weightedCoordChar j) = m) :
    weightedMvMap I (∏ j, (MvPolynomial.X j) ^ (e j)) =
      MonoidAlgebra.single (Multiplicative.ofAdd ⟨m, hm⟩) 1 := by
  rw [map_prod]
  simp_rw [map_pow, weightedMvMap_X, MonoidAlgebra.single_pow]
  rw [MonoidAlgebra.prod_single]
  simp only [← ofAdd_nsmul, ← ofAdd_sum, one_pow, Finset.prod_const_one]
  congr 2
  apply Subtype.ext
  show AddSubmonoid.subtype _ (∑ j, (e j) • (⟨weightedCoordChar j,
    weightedCoordChar_mem_dualSemigroup I j⟩ :
      dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I))) = m
  rw [map_sum, ← hval]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul]
  rfl

theorem weightedCoordChar_isUnit {n : ℕ} {I : Set (Fin n)} {i : Fin n} (hi : i ∈ I) :
    IsUnit (MonoidAlgebra.single
      (Multiplicative.ofAdd ⟨weightedCoordChar i, weightedCoordChar_mem_dualSemigroup I i⟩)
      (1 : ℂ) :
      MonoidAlgebra ℂ (Multiplicative
        (dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)))) := by
  refine ⟨⟨MonoidAlgebra.single
      (Multiplicative.ofAdd ⟨weightedCoordChar i, weightedCoordChar_mem_dualSemigroup I i⟩) 1,
    MonoidAlgebra.single
      (Multiplicative.ofAdd ⟨-weightedCoordChar i, neg_weightedCoordChar_mem_dualSemigroup hi⟩)
      1, ?_, ?_⟩, rfl⟩
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.single_mul_single, ← ofAdd_add, mul_one]
    congr 1
    have h0 : (⟨weightedCoordChar i, weightedCoordChar_mem_dualSemigroup I i⟩ +
        ⟨-weightedCoordChar i, neg_weightedCoordChar_mem_dualSemigroup hi⟩ :
        dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)) = 0 := by
      apply Subtype.ext
      simp [AddSubmonoid.coe_add, AddSubmonoid.coe_neg]
    rw [h0]
    rfl
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.single_mul_single, ← ofAdd_add, mul_one]
    congr 1
    have h0 : (⟨-weightedCoordChar i, neg_weightedCoordChar_mem_dualSemigroup hi⟩ +
        ⟨weightedCoordChar i, weightedCoordChar_mem_dualSemigroup I i⟩ :
        dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)) = 0 := by
      apply Subtype.ext
      simp [AddSubmonoid.coe_add, AddSubmonoid.coe_neg]
    rw [h0]
    rfl

/-- The weighted sum of the coordinates of a character: the additive character map
associated to a weight vector `w`. -/
noncomputable def weightedPsiAddHom {n : ℕ} (w : Fin n → ℤ) :
    ((Fin n → ℤ) →+ ℤ) →+ ℤ where
  toFun m := ∑ j, m (Pi.single j 1) * w j
  map_zero' := by simp
  map_add' x y := by
    simp [map_add, add_mul, Finset.sum_add_distrib]

theorem weightedPsiAddHom_apply {n : ℕ} {w : Fin n → ℤ} (m : (Fin n → ℤ) →+ ℤ) :
    weightedPsiAddHom w m = ∑ j, m (Pi.single j 1) * w j := by
  simp [weightedPsiAddHom]

instance weightedMultiplicativeHomGroupFG (n : ℕ) :
    Group.FG (Multiplicative ((Fin n → ℤ) →+ ℤ)) := by
  rw [Group.fg_iff]
  refine ⟨Set.range (fun j => Multiplicative.ofAdd (weightedCoordChar j)), ?_,
    Set.finite_range _⟩
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨m, rfl⟩ : ∃ m : (Fin n → ℤ) →+ ℤ, Multiplicative.ofAdd m = x :=
    ⟨x.toAdd, ofAdd_toAdd x⟩
  have hm : m = ∑ j, (m (Pi.single j 1)) • weightedCoordChar j := by
    refine AddMonoidHom.ext fun v => ?_
    rw [addMonoidHom_eq_sum_weightedCoordChar]
    simp [AddMonoidHom.coe_finsetSum, Finset.sum_apply, AddMonoidHom.smul_apply,
      weightedCoordChar_apply, smul_eq_mul, mul_comm]
  rw [hm, ofAdd_sum]
  refine Subgroup.prod_mem _ fun j _ => ?_
  rw [ofAdd_zsmul]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure
    (⟨j, rfl⟩ : Multiplicative.ofAdd (weightedCoordChar j) ∈
      Set.range (fun j => Multiplicative.ofAdd (weightedCoordChar j)))) _

/-- The character group of the coordinate lattice, as a finitely generated
commutative group object. -/
noncomputable abbrev weightedCharacterGroup (n : ℕ) : TauCeti.FGCommGrpCat.{0} :=
  TauCeti.FGCommGrpCat.of (Multiplicative ((Fin n → ℤ) →+ ℤ))

theorem weightedPsiAddHom_weightedCoordChar_sum {n : ℕ} {w : Fin n → ℤ}
    (c : Fin n → ℤ) :
    weightedPsiAddHom w (∑ j, (c j) • weightedCoordChar j) = ∑ j, c j * w j := by
  simp [weightedPsiAddHom, map_sum, weightedCoordChar_single, nsmul_eq_mul,
    Pi.single_apply, Finset.mul_sum]

theorem weightedPsiAddHom_surjective_of_forall_pow_eq_one {n : ℕ} {w : Fin n → ℤ}
    (hpoint : ∀ t : ℂˣ, (∀ i, t ^ w i = 1) → t = 1) :
    Function.Surjective (weightedPsiAddHom w) := by
  classical
  obtain ⟨g, hgspan⟩ := IsPrincipalIdealRing.principal (Ideal.span (Set.range w))
  have hg_dvd : ∀ j, g ∣ w j := fun j => by
    have hj : w j ∈ Ideal.span (Set.range w) := Ideal.subset_span ⟨j, rfl⟩
    rw [hgspan] at hj
    exact Ideal.mem_span_singleton.mp hj
  have hg_mem : g ∈ Ideal.span (Set.range w) := by
    rw [hgspan]
    exact Ideal.subset_span rfl
  obtain ⟨coeff, hcoeff⟩ := Ideal.mem_span_range_iff_exists_fun.mp hg_mem
  by_cases hg0 : g = 0
  · exfalso
    have hw0 : ∀ i, w i = 0 := fun i => by
      have h := hg_dvd i
      rw [hg0] at h
      exact eq_zero_of_zero_dvd h
    have h2 := hpoint (Units.mk0 (2 : ℂ) (by norm_num)) (fun i => by simp [hw0 i])
    have h2' := Units.ext_iff.mp h2
    simp only [Units.mk0_val, Units.val_one] at h2'
    norm_num at h2'
  by_cases hd1 : g.natAbs = 1
  · intro k
    have hgg : g * g = 1 := by
      have hunit : IsUnit g := Int.isUnit_iff_natAbs_eq.mpr hd1
      rcases Int.isUnit_iff.mp hunit with h | h <;> rw [h] <;> norm_num
    refine ⟨∑ j, (k * g * coeff j) • weightedCoordChar j, ?_⟩
    rw [weightedPsiAddHom_weightedCoordChar_sum]
    have hsum : (∑ j, (k * g * coeff j) * w j) = (k * g) * (∑ j, coeff j * w j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hcoeff, mul_assoc, hgg, mul_one]
  · exfalso
    have hdpos : 0 < g.natAbs := Int.natAbs_pos.mpr hg0
    have hd2 : 2 ≤ g.natAbs := by omega
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ g.natAbs :=
      ⟨_, Complex.isPrimitiveRoot_exp _ (by omega)⟩
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
    set t : ℂˣ := Units.mk0 ζ hζ0 with ht_def
    have ht1 : ∀ i, t ^ w i = 1 := fun i => by
      apply Units.ext
      have hdvd : ((g.natAbs : ℤ)) ∣ w i :=
        Int.natCast_dvd.mpr (Int.natAbs_dvd_natAbs.mpr (hg_dvd i))
      simp only [ht_def, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
        Units.mk0_val, Units.val_one]
      exact (hζ.zpow_eq_one_iff_dvd (w i)).mpr hdvd
    have ht := hpoint t ht1
    have hζ1 : ζ = 1 := by
      have h := Units.ext_iff.mp ht
      simpa [ht_def] using h
    exact hζ.ne_one (by omega) hζ1

/-- The product of the variables in `s` goes to the sum of the coordinate characters in `s`. -/
theorem weightedMvMap_prod_X {n : ℕ} {I : Set (Fin n)} {s : Finset (Fin n)}
    (hu : weightedUChar s ∈
      dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)) :
    weightedMvMap I (∏ i ∈ s, MvPolynomial.X i) =
      MonoidAlgebra.single (Multiplicative.ofAdd ⟨weightedUChar s, hu⟩) 1 := by
  rw [map_prod]
  simp_rw [weightedMvMap_X]
  rw [MonoidAlgebra.prod_single]
  simp only [← ofAdd_sum]
  congr 1
  · congr 1
    apply Subtype.ext
    change AddSubmonoid.subtype _ (∑ i ∈ s, (⟨weightedCoordChar i,
      weightedCoordChar_mem_dualSemigroup I i⟩ :
        dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I))) =
      weightedUChar s
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  · simp

/-- A character with nonnegative values on all coordinate vectors is a sum of coordinate
characters. -/
theorem sum_toNat_smul_weightedCoordChar {n : ℕ} {m : (Fin n → ℤ) →+ ℤ}
    (hm : ∀ j, 0 ≤ m (Pi.single j 1)) :
    ∑ j, (m (Pi.single j 1)).toNat • weightedCoordChar j = m := by
  refine AddMonoidHom.ext fun v => ?_
  rw [addMonoidHom_eq_sum_weightedCoordChar m v, AddMonoidHom.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddMonoidHom.nsmul_apply, weightedCoordChar_apply, nsmul_eq_mul, Int.toNat_of_nonneg (hm j)]

/-- Every element of the dual semigroup algebra becomes a polynomial after multiplication by a
power of the product of the variables in `s`. -/
theorem exists_mul_pow_eq_weightedMvMap {n : ℕ} {I : Set (Fin n)} {s : Finset (Fin n)}
    (hsI : ∀ j ∈ s, j ∈ I) (hscover : ∀ j ∈ I, j ∈ s)
    (y : MonoidAlgebra ℂ (Multiplicative
      (dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)))) :
    ∃ (k : ℕ) (a : MvPolynomial (Fin n) ℂ),
      y * weightedMvMap I (∏ i ∈ s, MvPolynomial.X i) ^ k = weightedMvMap I a := by
  have hu : weightedUChar s ∈
      dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I) :=
    AddSubmonoid.sum_mem _ fun i _ => weightedCoordChar_mem_dualSemigroup I i
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨k, a, ha⟩ := hx
    obtain ⟨l, b, hb⟩ := hy
    refine ⟨k + l, a * (∏ i ∈ s, MvPolynomial.X i) ^ l + b * (∏ i ∈ s, MvPolynomial.X i) ^ k, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
    ring
  | single m c =>
    obtain ⟨m, rfl⟩ : ∃ m' : dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n))
        (weightedCone I), Multiplicative.ofAdd m' = m := ⟨m.toAdd, ofAdd_toAdd m⟩
    obtain ⟨k, hmem, hnonneg⟩ := exists_nat_add_weightedUChar_mem hsI hscover m.2
    refine ⟨k, MvPolynomial.C c *
      ∏ j, MvPolynomial.X j ^ ((m.1 + k • weightedUChar s) (Pi.single j 1)).toNat, ?_⟩
    rw [map_mul, weightedMvMap_prod_pow_X_eq_single _ hmem
      (sum_toNat_smul_weightedCoordChar hnonneg), weightedMvMap_prod_X hu,
      MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      MonoidAlgebra.single_mul_single, one_mul, one_pow, mul_one, ← ofAdd_nsmul, ← ofAdd_add]
    refine congrArg₂ (fun a b => MonoidAlgebra.single (Multiplicative.ofAdd a) b)
      (Subtype.ext rfl) ?_
    simp

/-- The product of the variables in a set `s` contained in `I` is invertible in the dual semigroup
algebra. -/
theorem isUnit_weightedMvMap_prod_X {n : ℕ} {I : Set (Fin n)} {s : Finset (Fin n)}
    (hsI : ∀ j ∈ s, j ∈ I) : IsUnit (weightedMvMap I (∏ i ∈ s, MvPolynomial.X i)) := by
  rw [map_prod]
  refine IsUnit.prod_iff.mpr fun i hi => ?_
  rw [weightedMvMap_X]
  exact weightedCoordChar_isUnit (hsI i hi)

/-- The dual semigroup algebra of the weighted cone is the localization of the polynomial ring at
the product of the variables in `I`. -/
theorem weightedMvMap_isLocalization {n : ℕ} {I : Set (Fin n)} {s : Finset (Fin n)}
    (hsI : ∀ j ∈ s, j ∈ I) (hscover : ∀ j ∈ I, j ∈ s) :
    let := (weightedMvMap I).toRingHom.toAlgebra
    IsLocalization.Away (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ))
      (MonoidAlgebra ℂ (Multiplicative
        (dualSemigroup (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)))) := by
  intro _
  exact IsLocalization.Away.mk _ (isUnit_weightedMvMap_prod_X hsI)
    (exists_mul_pow_eq_weightedMvMap hsI hscover)
    fun a b hab => ⟨0, by rw [weightedMvMap_injective hab]⟩

end HodgeAtoms
