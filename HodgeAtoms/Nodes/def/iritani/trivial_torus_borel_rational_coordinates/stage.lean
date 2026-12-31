module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api
public import TauCeti.Topology.ComplexProjectiveSpace.Inclusion
public import TauCeti.Analysis.Normed.Module.Normalize

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

local notation "Vn[" n "]" => Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)

/-- A nonzero vector read in Euclidean space. -/
def euclidOfVec {n : ℕ} (v : Vn[n]) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 v.1

theorem euclidOfVec_apply {n : ℕ} (v : Vn[n]) :
    euclidOfVec v = WithLp.toLp 2 v.val := by
  simp only [euclidOfVec]

theorem euclidOfVec_ne_zero {n : ℕ} (v : Vn[n]) : euclidOfVec v ≠ 0 :=
  fun h => v.2 (congrArg WithLp.ofLp h)

theorem continuous_euclidOfVec {n : ℕ} : Continuous (euclidOfVec (n := n)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℂ)).comp continuous_subtypeVal

/-- The unit vector in the direction of a nonzero vector. -/
def normVec {n : ℕ} (v : Vn[n]) : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  TauCeti.normalizeToSphere euclidOfVec continuous_euclidOfVec
    (fun v => euclidOfVec_ne_zero v) v

theorem continuous_normVec {n : ℕ} : Continuous (normVec (n := n)) :=
  (TauCeti.normalizeToSphere euclidOfVec continuous_euclidOfVec
    (fun v => euclidOfVec_ne_zero v)).continuous

theorem coe_normVec {n : ℕ} (v : Vn[n]) :
    ((normVec v : EuclideanSpace ℂ (Fin (n + 1))) =
      NormedSpace.normalize (euclidOfVec v)) :=
  TauCeti.coe_normalizeToSphere_apply _ _ _ _

/-- Rescaling a nonzero vector by a unit does not change its projective class. -/
theorem mk_normVec_smul {n : ℕ} (c : ℂˣ) (v : Vn[n]) :
    TauCeti.ComplexProjectiveSpace.mk n (normVec (c • v)) =
      TauCeti.ComplexProjectiveSpace.mk n (normVec v) := by
  let va : EuclideanSpace ℂ (Fin (n + 1)) := euclidOfVec v
  let vb : EuclideanSpace ℂ (Fin (n + 1)) := euclidOfVec (c • v)
  have hvec : vb = (c : ℂ) • va := by
    ext i
    simp [vb, va, euclidOfVec, Units.smul_def, smul_eq_mul]
  have hva : va ≠ 0 := euclidOfVec_ne_zero v
  let phase : ℂ := ‖(c : ℂ)‖⁻¹ * (c : ℂ)
  have hphase : ‖phase‖ = 1 := by
    dsimp [phase]
    simp [norm_inv, Complex.norm_real, norm_ne_zero_iff.mpr (Units.ne_zero c)]
  let e : Metric.sphere (0 : ℂ) 1 := ⟨phase, by
    rw [mem_sphere_zero_iff_norm]; exact hphase⟩
  have hxa : normVec (c • v) = e • normVec v := by
    apply Subtype.ext
    simp only [coe_normVec, TauCeti.Sphere.coe_sphere_smul]
    change NormedSpace.normalize vb = phase • NormedSpace.normalize va
    rw [NormedSpace.normalize, NormedSpace.normalize, hvec, norm_smul]
    ext i
    simp [phase, smul_eq_mul]
    ring
  rw [hxa, TauCeti.ComplexProjectiveSpace.mk_smul]

/-- The unit vector of a sphere point, read as a nonzero vector. -/
def vecOfSphere {n : ℕ} (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    Vn[n] :=
  ⟨WithLp.ofLp w.1, fun h => by
    have hnorm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hw : w.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    exact hw (by simpa using congrArg (WithLp.toLp 2) h)⟩

theorem continuous_vecOfSphere {n : ℕ} : Continuous (vecOfSphere (n := n)) :=
  ((PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℂ)).comp
    continuous_subtypeVal).subtype_mk _

theorem euclidOfVec_vecOfSphere {n : ℕ}
    (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    euclidOfVec (vecOfSphere w) = w.1 :=
  WithLp.toLp_ofLp _ _

theorem normVec_vecOfSphere {n : ℕ}
    (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    normVec (vecOfSphere w) = w := by
  apply Subtype.ext
  rw [coe_normVec, euclidOfVec_vecOfSphere]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (mem_sphere_zero_iff_norm.mp w.2)

theorem vecOfSphere_smul {n : ℕ} (c : Metric.sphere (0 : ℂ) 1)
    (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    vecOfSphere (c • w) = unitSphereToUnits ℂ c • vecOfSphere w := by
  apply Subtype.ext
  simp only [vecOfSphere, TauCeti.Sphere.coe_sphere_smul]
  ext i
  simp [PiLp.smul_apply, smul_eq_mul, Units.smul_def, unitSphereToUnits_apply_coe]

/-- Iterated successor inclusions `ℂℙⁿ → ℂℙⁿ⁺ᵏ`. -/
def cpInclAux (n : ℕ) : ∀ k : ℕ,
    C(TauCeti.ComplexProjectiveSpace n, TauCeti.ComplexProjectiveSpace (n + k))
  | 0 => ContinuousMap.id _
  | k + 1 => (TauCeti.ComplexProjectiveSpace.inclusion (n + k)).comp (cpInclAux n k)

/-- The inclusion of complex projective spaces along `n ≤ m`, iterating the
successor inclusion. -/
def cpIncl {n m : ℕ} (h : n ≤ m) :
    C(TauCeti.ComplexProjectiveSpace n, TauCeti.ComplexProjectiveSpace m) :=
  cast (congrArg (fun t => C(TauCeti.ComplexProjectiveSpace n,
    TauCeti.ComplexProjectiveSpace t)) (Nat.add_sub_cancel' h)) (cpInclAux n (m - n))

theorem cast_cpContinuousMap_apply {X : Type} [TopologicalSpace X] {a b : ℕ} (e : a = b)
    (f : C(X, TauCeti.ComplexProjectiveSpace a)) (x : X) :
    cast (congrArg (fun t => C(X, TauCeti.ComplexProjectiveSpace t)) e) f x =
      cast (congrArg TauCeti.ComplexProjectiveSpace e) (f x) := by
  subst e; rfl

theorem cast_self {α : Type} (h : α = α) (y : α) : cast h y = y := by
  cases h; rfl

theorem cpIncl_apply {n m : ℕ} (h : n ≤ m)
    (x : TauCeti.ComplexProjectiveSpace n) :
    cpIncl h x = cast (congrArg TauCeti.ComplexProjectiveSpace (Nat.add_sub_cancel' h))
      (cpInclAux n (m - n) x) :=
  cast_cpContinuousMap_apply (Nat.add_sub_cancel' h) _ _

theorem cast_inclusion_apply {a b : ℕ} (e : a = b)
    (y : TauCeti.ComplexProjectiveSpace a) :
    cast (congrArg (fun t => TauCeti.ComplexProjectiveSpace (t + 1)) e)
        (TauCeti.ComplexProjectiveSpace.inclusion a y) =
      TauCeti.ComplexProjectiveSpace.inclusion b
        (cast (congrArg TauCeti.ComplexProjectiveSpace e) y) := by
  subst e; rfl

theorem cast_inclusion_heq {a b : ℕ} (e : a = b)
    (y : TauCeti.ComplexProjectiveSpace a) :
    HEq (TauCeti.ComplexProjectiveSpace.inclusion a y)
      (TauCeti.ComplexProjectiveSpace.inclusion b
        (cast (congrArg TauCeti.ComplexProjectiveSpace e) y)) := by
  subst e; exact HEq.rfl

theorem cpIncl_refl (n : ℕ) :
    cpIncl (n := n) (Nat.le_refl n) = ContinuousMap.id _ := by
  ext x
  rw [cpIncl_apply]
  apply cast_eq_iff_heq.2
  have h1 : HEq (cpInclAux n (n - n) x) (cpInclAux n 0 x) := by
    rw [Nat.sub_self]
  have h2 : cpInclAux n 0 x = x := rfl
  exact h1.trans (heq_of_eq h2)

theorem cpIncl_succ {n m : ℕ} (h : n ≤ m) :
    cpIncl (Nat.le_succ_of_le h) =
      (TauCeti.ComplexProjectiveSpace.inclusion m).comp (cpIncl h) := by
  ext x
  rw [ContinuousMap.comp_apply, cpIncl_apply, cpIncl_apply]
  apply cast_eq_iff_heq.2
  have haux : HEq (cpInclAux n (m + 1 - n) x)
      (TauCeti.ComplexProjectiveSpace.inclusion (n + (m - n)) (cpInclAux n (m - n) x)) := by
    have e : m + 1 - n = (m - n) + 1 := by omega
    rw [e]
    exact HEq.rfl
  exact haux.trans (cast_inclusion_heq (Nat.add_sub_cancel' h) _)

/-- A coordinate of a vector in `ℂ^(m+1)` extended by one zero coordinate into
`ℂ^(m+2)` is the corresponding extended function value. -/
theorem piLpExtendByZero_coord {m : ℕ}
    (x : EuclideanSpace ℂ (Fin (m + 1))) (j : Fin (m + 2)) :
    (LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.le_succ (m + 1))) x) j =
      Function.extend (Fin.castLEEmb (Nat.le_succ (m + 1))) (WithLp.ofLp x) 0 j := rfl

/-- Normalizing a zero-padded vector is the projective inclusion of the
normalization. -/
theorem normVec_pad_succ {n m : ℕ} (h : n ≤ m) (v : Vn[n]) :
    normVec (padNonzero (Nat.le_succ_of_le h) v) =
      TauCeti.ComplexProjectiveSpace.sphereInclusion m (normVec (padNonzero h v)) := by
  have hvec : euclidOfVec (padNonzero (Nat.le_succ_of_le h) v) =
      LinearIsometry.piLpExtendByZero 2 ℂ ℂ
        (Fin.castLEEmb (Nat.le_succ (m + 1))) (euclidOfVec (padNonzero h v)) := by
    ext j
    show (padNonzero (Nat.le_succ_of_le h) v).1 j =
      (LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.le_succ (m + 1)))
        (euclidOfVec (padNonzero h v))) j
    by_cases hj : j.val < m + 1
    · have hjj : j = Fin.castLEEmb (Nat.le_succ (m + 1)) ⟨j.val, hj⟩ := Fin.ext rfl
      rw [piLpExtendByZero_coord, hjj, (Fin.castLEEmb _).injective.extend_apply]
      show (padNonzero (Nat.le_succ_of_le h) v).1 j = (padNonzero h v).1 ⟨j.val, hj⟩
      simp only [padNonzero_apply]
    · have hjj : j ∉ Set.range (Fin.castLEEmb (Nat.le_succ (m + 1))) := by
        rintro ⟨i, hi⟩
        exact hj (by rw [← hi]; exact i.isLt)
      rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hjj]
      have hnj : ¬ j.val < n + 1 := by omega
      simp [padNonzero_apply, hnj]
  apply Subtype.ext
  rw [TauCeti.ComplexProjectiveSpace.coe_sphereInclusion, coe_normVec, coe_normVec, hvec]
  simp only [NormedSpace.normalize, LinearIsometry.norm_map]
  simp only [← LinearIsometry.coe_toLinearMap, LinearMap.map_smul_of_tower]

theorem mk_normVec_pad {n m : ℕ} (h : n ≤ m) (v : Vn[n]) :
    TauCeti.ComplexProjectiveSpace.mk m (normVec (padNonzero h v)) =
      cpIncl h (TauCeti.ComplexProjectiveSpace.mk n (normVec v)) := by
  induction m, h using Nat.le_induction with
  | base =>
    have hpad : padNonzero (Nat.le_refl n) v = v := by
      apply Subtype.ext
      funext j
      rw [padNonzero_apply, dite_eq_left j.isLt, Fin.eta]
    rw [hpad, cpIncl_refl]
    rfl
  | succ m h ih =>
    rw [cpIncl_succ h, ContinuousMap.comp_apply, ← ih,
      TauCeti.ComplexProjectiveSpace.inclusion_mk]
    congr 1
    exact normVec_pad_succ h v

variable (Y : Type) [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]

/-- Projection from the finite rank-two Borel model to its space factor, for a
trivial action. -/
def stageProjY (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y) (n : ℕ) :
    torusBorelApproximation Bool Y n ⟶ TopCat.of Y :=
  TopCat.ofHom
    { toFun := Quotient.lift (Prod.snd : TorusVectors Bool n × Y → Y) (by
        rintro ⟨u, x⟩ ⟨v, y⟩ ⟨t, ht⟩
        exact (congrArg Prod.snd ht).symm.trans (htrivial t y))
      continuous_toFun := Continuous.quotient_lift continuous_snd _ }

theorem stageProjY_mk (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y) (n : ℕ)
    (v : TorusVectors Bool n) (y : Y) :
    (stageProjY Y htrivial n).hom (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y) = y :=
  Quotient.lift_mk (s := MulAction.orbitRel (Bool → ℂˣ) (TorusVectors Bool n × Y))
    (Prod.snd : TorusVectors Bool n × Y → Y) (by
    rintro ⟨u, x⟩ ⟨v, y⟩ ⟨t, ht⟩
    exact (congrArg Prod.snd ht).symm.trans (htrivial t y)) (v, y)

theorem stageProjY_comp_inclusion (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y)
    {n m : ℕ} (h : n ≤ m) :
    torusBorelInclusion Bool Y h ≫ stageProjY Y htrivial m = stageProjY Y htrivial n := by
  ext z
  induction z using TauCeti.BalancedProduct.ind with
  | h v y =>
    show (stageProjY Y htrivial m).hom
        ((torusBorelInclusion Bool Y h).hom
          (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y)) =
      (stageProjY Y htrivial n).hom (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y)
    rw [torusBorelInclusion_mk]
    rfl

/-- The `i`-th projective projection from the finite rank-two Borel model. -/
def stageProjCP (i : Bool) (n : ℕ) :
    C(↥(torusBorelApproximation Bool Y n), TauCeti.ComplexProjectiveSpace n) where
  toFun := Quotient.lift
    (fun p : TorusVectors Bool n × Y =>
      TauCeti.ComplexProjectiveSpace.mk n (normVec (p.1 i))) (by
      rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨t, ht⟩
      have hai : a i = (t i) • b i := by
        have h1 := congrFun (congrArg Prod.fst ht) i
        show a i = (t • b) i
        exact h1.symm
      show TauCeti.ComplexProjectiveSpace.mk n (normVec (a i)) =
        TauCeti.ComplexProjectiveSpace.mk n (normVec (b i))
      rw [hai, mk_normVec_smul])
  continuous_toFun := Continuous.quotient_lift
    ((TauCeti.ComplexProjectiveSpace.continuous_mk n).comp
      ((continuous_normVec).comp ((continuous_apply i).comp continuous_fst))) _

theorem stageProjCP_mk (i : Bool) (n : ℕ) (v : TorusVectors Bool n) (y : Y) :
    stageProjCP Y i n (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y) =
      TauCeti.ComplexProjectiveSpace.mk n (normVec (v i)) :=
  Quotient.lift_mk (s := MulAction.orbitRel (Bool → ℂˣ) (TorusVectors Bool n × Y))
    (fun p : TorusVectors Bool n × Y =>
    TauCeti.ComplexProjectiveSpace.mk n (normVec (p.1 i))) (by
    rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨t, ht⟩
    have hai : a i = (t i) • b i := by
      have h1 := congrFun (congrArg Prod.fst ht) i
      show a i = (t • b) i
      exact h1.symm
    show TauCeti.ComplexProjectiveSpace.mk n (normVec (a i)) =
      TauCeti.ComplexProjectiveSpace.mk n (normVec (b i))
    rw [hai, mk_normVec_smul]) (v, y)

theorem stageProjCP_comp_inclusion (i : Bool) {n m : ℕ} (h : n ≤ m) :
    (stageProjCP Y i m).comp (torusBorelInclusion Bool Y h).hom =
      (cpIncl h).comp (stageProjCP Y i n) := by
  ext z
  induction z using TauCeti.BalancedProduct.ind with
  | h v y =>
    show (stageProjCP Y i m) ((torusBorelInclusion Bool Y h).hom
        (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y)) =
      cpIncl h (stageProjCP Y i n (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y))
    rw [torusBorelInclusion_mk, stageProjCP_mk Y i m (fun i => padNonzero h (v i)) y,
      stageProjCP_mk Y i n v y]
    exact mk_normVec_pad h (v i)

/-- A pair of sphere vectors as a family of nonzero vectors indexed by `Bool`. -/
def sphereVecPair {n : ℕ}
    (w1 w0 : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    TorusVectors Bool n :=
  fun i => cond i (vecOfSphere w1) (vecOfSphere w0)

theorem sphereVecPair_smul_left {n : ℕ} (c : Metric.sphere (0 : ℂ) 1)
    (w1 w0 : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphereVecPair (c • w1) w0 =
      (fun i => cond i (unitSphereToUnits ℂ c) 1) • sphereVecPair w1 w0 := by
  funext i
  cases i with
  | false =>
    show vecOfSphere w0 = (1 : ℂˣ) • vecOfSphere w0
    rw [one_smul]
  | true =>
    show vecOfSphere (c • w1) = unitSphereToUnits ℂ c • vecOfSphere w1
    exact vecOfSphere_smul c w1

theorem sphereVecPair_smul_right {n : ℕ} (c : Metric.sphere (0 : ℂ) 1)
    (w1 w0 : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphereVecPair w1 (c • w0) =
      (fun i => cond i 1 (unitSphereToUnits ℂ c)) • sphereVecPair w1 w0 := by
  funext i
  cases i with
  | false =>
    show vecOfSphere (c • w0) = unitSphereToUnits ℂ c • vecOfSphere w0
    exact vecOfSphere_smul c w0
  | true =>
    show vecOfSphere w1 = (1 : ℂˣ) • vecOfSphere w1
    rw [one_smul]

/-- The inverse stage map on sphere representatives. -/
def stageInvReps (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 × Y)) :
    ↥(torusBorelApproximation Bool Y n) :=
  TauCeti.BalancedProduct.mk (Bool → ℂˣ) (sphereVecPair p.1 p.2.1) p.2.2

theorem stageInvReps_smul_right (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y) (n : ℕ)
    (w1 : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (c : Metric.sphere (0 : ℂ) 1)
    (w0 : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (y : Y) :
    stageInvReps Y n (w1, c • w0, y) = stageInvReps Y n (w1, w0, y) := by
  rw [stageInvReps, stageInvReps, sphereVecPair_smul_right]
  exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨_, rfl, htrivial _ _⟩

theorem stageInvReps_smul_left (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y) (n : ℕ)
    (c : Metric.sphere (0 : ℂ) 1)
    (w1 : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (w0 : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (y : Y) :
    stageInvReps Y n (c • w1, w0, y) = stageInvReps Y n (w1, w0, y) := by
  rw [stageInvReps, stageInvReps, sphereVecPair_smul_left]
  exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨_, rfl, htrivial _ _⟩

/-- The inverse of the stage homeomorphism: for a trivial action, it sends
`([w1], [w0], y)` in `ℂℙⁿ × (ℂℙⁿ × Y)` to the balanced-product class of the
sphere representatives `(w1, w0, y)` in the finite Borel model. -/
def stageInvFun (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y) (n : ℕ) :
    TauCeti.ComplexProjectiveSpace n × (TauCeti.ComplexProjectiveSpace n × Y) →
      ↥(torusBorelApproximation Bool Y n) :=
  fun p =>
    TauCeti.ComplexProjectiveSpace.lift n
      (fun w1 => TauCeti.ComplexProjectiveSpace.lift n
        (fun w0 => stageInvReps Y n (w1, w0, p.2.2))
        (fun c w0 => stageInvReps_smul_right Y htrivial n w1 c w0 p.2.2) p.2.1)
      (fun c w1 => by
        generalize p.2.1 = x0
        induction x0 using TauCeti.ComplexProjectiveSpace.inductionOn with
        | h w0 =>
          rw [TauCeti.ComplexProjectiveSpace.lift_mk,
            TauCeti.ComplexProjectiveSpace.lift_mk]
          exact stageInvReps_smul_left Y htrivial n c w1 w0 p.2.2) p.1

theorem stageInvFun_mk (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y) (n : ℕ)
    (w1 w0 : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (y : Y) :
    stageInvFun Y htrivial n
        (TauCeti.ComplexProjectiveSpace.mk n w1,
          TauCeti.ComplexProjectiveSpace.mk n w0, y) =
      TauCeti.BalancedProduct.mk (Bool → ℂˣ) (sphereVecPair w1 w0) y := by
  rw [stageInvFun, TauCeti.ComplexProjectiveSpace.lift_mk,
    TauCeti.ComplexProjectiveSpace.lift_mk]
  rfl

theorem continuous_stageInvFun (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y) (n : ℕ) :
    Continuous (stageInvFun Y htrivial n) := by
  have hq : IsOpenQuotientMap
      (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
          (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 × Y) =>
        (TauCeti.ComplexProjectiveSpace.mk n p.1,
          TauCeti.ComplexProjectiveSpace.mk n p.2.1, p.2.2)) :=
    (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n).prodMap
      ((TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n).prodMap
        IsOpenQuotientMap.id)
  rw [hq.isQuotientMap.continuous_iff]
  have hcomp : (stageInvFun Y htrivial n) ∘
        (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
            (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 × Y) =>
          (TauCeti.ComplexProjectiveSpace.mk n p.1,
            TauCeti.ComplexProjectiveSpace.mk n p.2.1, p.2.2)) =
      fun p => TauCeti.BalancedProduct.mk (Bool → ℂˣ)
        (sphereVecPair p.1 p.2.1) p.2.2 :=
    funext fun p => stageInvFun_mk Y htrivial n p.1 p.2.1 p.2.2
  rw [hcomp]
  refine continuous_quotient_mk'.comp ?_
  refine Continuous.prodMk ?_ continuous_snd.snd
  apply continuous_pi
  intro i
  cases i with
  | false => exact continuous_vecOfSphere.comp (continuous_snd.fst)
  | true => exact continuous_vecOfSphere.comp continuous_fst

/-- The stage homeomorphism: the finite rank-two Borel model of a trivial action
is `ℂℙⁿ × (ℂℙⁿ × Y)`. -/
def stageHomeomorph (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y) (n : ℕ) :
    ↥(torusBorelApproximation Bool Y n) ≃ₜ
      TauCeti.ComplexProjectiveSpace n × (TauCeti.ComplexProjectiveSpace n × Y) where
  toFun z := (stageProjCP Y true n z, stageProjCP Y false n z,
    (stageProjY Y htrivial n).hom z)
  invFun := stageInvFun Y htrivial n
  left_inv z := by
    induction z using TauCeti.BalancedProduct.ind with
    | h v y =>
      have ht : ∀ i : Bool, ∃ t : ℂˣ, t • (v i) = vecOfSphere (normVec (v i)) := by
        intro i
        refine ⟨Units.mk0 (‖euclidOfVec (v i)‖⁻¹ : ℂ) ?_, ?_⟩
        · exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr (euclidOfVec_ne_zero (v i)))
        · apply Subtype.ext
          funext j
          simp only [Units.smul_coe, vecOfSphere, coe_normVec]
          simp [NormedSpace.normalize, euclidOfVec, smul_eq_mul, Units.smul_def,
            Pi.smul_apply]
      choose t ht using ht
      change stageInvFun Y htrivial n
          (stageProjCP Y true n (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y),
            stageProjCP Y false n (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y),
            (stageProjY Y htrivial n).hom
              (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y)) = _
      rw [stageProjCP_mk, stageProjCP_mk]
      change stageInvFun Y htrivial n
          (TauCeti.ComplexProjectiveSpace.mk n (normVec (v true)),
            TauCeti.ComplexProjectiveSpace.mk n (normVec (v false)), y) = _
      rw [stageInvFun_mk]
      refine TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨t, ?_, htrivial t y⟩
      funext i
      cases i with
      | false => exact ht false
      | true => exact ht true
  right_inv p := by
    obtain ⟨x1, x0, y⟩ := p
    induction x1 using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h w1 =>
      induction x0 using TauCeti.ComplexProjectiveSpace.inductionOn with
      | h w0 =>
        change (stageProjCP Y true n
            (stageInvFun Y htrivial n
              (TauCeti.ComplexProjectiveSpace.mk n w1,
                TauCeti.ComplexProjectiveSpace.mk n w0, y)),
          stageProjCP Y false n
            (stageInvFun Y htrivial n
              (TauCeti.ComplexProjectiveSpace.mk n w1,
                TauCeti.ComplexProjectiveSpace.mk n w0, y)),
          (stageProjY Y htrivial n).hom
            (stageInvFun Y htrivial n
              (TauCeti.ComplexProjectiveSpace.mk n w1,
                TauCeti.ComplexProjectiveSpace.mk n w0, y))) = _
        rw [stageInvFun_mk, stageProjCP_mk, stageProjCP_mk]
        exact Prod.ext (congrArg (TauCeti.ComplexProjectiveSpace.mk n)
            (normVec_vecOfSphere w1))
          (Prod.ext (congrArg (TauCeti.ComplexProjectiveSpace.mk n)
              (normVec_vecOfSphere w0))
            (stageProjY_mk Y htrivial n _ y))
  continuous_toFun :=
    (stageProjCP Y true n).continuous.prodMk
      ((stageProjCP Y false n).continuous.prodMk
        (stageProjY Y htrivial n).hom.continuous)
  continuous_invFun := continuous_stageInvFun Y htrivial n

/-- The stage homeomorphism as an isomorphism in `TopCat`. -/
def stageIso (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y) (n : ℕ) :
    torusBorelApproximation Bool Y n ≅
      TopCat.of (TauCeti.ComplexProjectiveSpace n ×
        (TauCeti.ComplexProjectiveSpace n × Y)) :=
  TopCat.isoOfHomeo (stageHomeomorph Y htrivial n)

theorem stageIso_hom_apply (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y) (n : ℕ)
    (z : ↥(torusBorelApproximation Bool Y n)) :
    (stageIso Y htrivial n).hom z =
      (stageProjCP Y true n z, stageProjCP Y false n z,
        (stageProjY Y htrivial n).hom z) := by
  simp only [stageIso, TopCat.isoOfHomeo_hom, TopCat.hom_ofHom, stageHomeomorph,
    Homeomorph.coe_toContinuousMap]
  rfl

end HodgeAtoms
