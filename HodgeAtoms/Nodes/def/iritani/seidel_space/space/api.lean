module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.space

public section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]

/-- The first coordinate of the vector `(1, 0)` is `1`. -/
@[blueprint "HodgeAtoms.seidelZeroVector_val_zero"]
theorem seidelZeroVector_val_zero : seidelZeroVector.val 0 = 1 := by simp [seidelZeroVector]

/-- The second coordinate of the vector `(1, 0)` is `0`. -/
@[blueprint "HodgeAtoms.seidelZeroVector_val_one"]
theorem seidelZeroVector_val_one : seidelZeroVector.val 1 = 0 := by simp [seidelZeroVector]

/-- The first coordinate of the vector `(0, 1)` is `0`. -/
@[blueprint "HodgeAtoms.seidelInfinityVector_val_zero"]
theorem seidelInfinityVector_val_zero : seidelInfinityVector.val 0 = 0 := by
  simp [seidelInfinityVector]

/-- The second coordinate of the vector `(0, 1)` is `1`. -/
@[blueprint "HodgeAtoms.seidelInfinityVector_val_one"]
theorem seidelInfinityVector_val_one : seidelInfinityVector.val 1 = 1 := by
  simp [seidelInfinityVector]

/-- The inclusion of the fibre over `[1,0]` at `y` is the class of `(1, 0)` and `y`. -/
@[blueprint "HodgeAtoms.seidelFibreZero_apply"]
theorem seidelFibreZero_apply (y : Y) :
    seidelFibreZero k Y y = seidelMk k seidelZeroVector y := by
  unfold seidelFibreZero
  rfl

/-- The inclusion of the fibre over `[0,1]` at `y` is the class of `(0, 1)` and `y`. -/
@[blueprint "HodgeAtoms.seidelFibreInfinity_apply"]
theorem seidelFibreInfinity_apply (y : Y) :
    seidelFibreInfinity k Y y = seidelMk k seidelInfinityVector y := by
  unfold seidelFibreInfinity
  rfl

/-- A unit acts on a nonzero vector of `ℂ²` by scalar multiplication of its coordinates. -/
@[blueprint "HodgeAtoms.seidelVector_smul_val"]
theorem seidelVector_smul_val (s : ℂˣ) (v : SeidelVector) (i : Fin 2) :
    (s • v).val i = (s : ℂ) * v.val i := rfl


/-- The residual action on the Seidel space: `(t, b)` scales the second coordinate of the vector
by `b` and moves the point of `Y` by `t`. -/
@[blueprint "HodgeAtoms.seidelSpaceAction_mk"]
theorem seidelSpaceAction_mk (t : Bool → ℂˣ) (v : SeidelVector) (y : Y) :
    t • seidelMk k v y =
      seidelMk k (scaleSecondCoordinate (t false) v) (t true • y) := rfl

/-- Two classes in the Seidel space agree exactly when the vector and the point of `Y` differ by
the defining diagonal action of `ℂˣ`. -/
@[blueprint "HodgeAtoms.seidelMk_eq_seidelMk_iff"]
theorem seidelMk_eq_seidelMk_iff {v v' : SeidelVector} {y y' : Y} :
    seidelMk k v y = seidelMk k v' y' ↔
      ∃ s : ℂˣ, s • v' = v ∧ (s ^ k : ℂˣ) • y' = y := by
  show (letI := cocharacterTwistAction k Y; TauCeti.BalancedProduct.mk ℂˣ v y) =
      (letI := cocharacterTwistAction k Y; TauCeti.BalancedProduct.mk ℂˣ v' y') ↔
    ∃ s : ℂˣ, s • v' = v ∧ (s ^ k : ℂˣ) • y' = y
  letI := cocharacterTwistAction k Y
  rw [TauCeti.BalancedProduct.mk_eq_mk_iff]
  exact exists_congr fun s => and_congr_right fun _ => Iff.rfl

/-- A class in the Seidel space determines the point of `Y` when the vector is nonzero. -/
@[blueprint "HodgeAtoms.seidelMk_right_injective"]
theorem seidelMk_right_injective {v : SeidelVector} (hv : v.val ≠ 0) {y y' : Y}
    (h : seidelMk k v y = seidelMk k v y') : y = y' := by
  have key := seidelMk_eq_seidelMk_iff (k := k) (Y := Y) (v := v) (v' := v) (y := y) (y' := y')
  obtain ⟨s, hs, hsy⟩ := key.mp h
  have hs1 : s = 1 := by
    obtain ⟨i, hi⟩ : ∃ i, v.val i ≠ 0 := Function.ne_iff.mp hv
    have h2 := congrFun (congrArg Subtype.val hs) i
    rw [seidelVector_smul_val] at h2
    refine Units.ext (mul_right_cancel₀ hi ?_)
    simpa using h2
  rw [hs1] at hsy
  simpa using hsy.symm

/-- The classes over the fibre of `E_k(Y)` at `[1,0]` determine the point of `Y`. -/
@[blueprint "HodgeAtoms.seidelFibreZero_injective"]
theorem seidelFibreZero_injective : Function.Injective (seidelFibreZero k Y) := by
  intro y y' h
  rw [seidelFibreZero_apply, seidelFibreZero_apply] at h
  exact seidelMk_right_injective k Y (by
    intro hz
    have h0 := congrFun hz 0
    simpa [seidelZeroVector] using h0) h

/-- The classes over the fibre of `E_k(Y)` at `[0,1]` determine the point of `Y`. -/
@[blueprint "HodgeAtoms.seidelFibreInfinity_injective"]
theorem seidelFibreInfinity_injective : Function.Injective (seidelFibreInfinity k Y) := by
  intro y y' h
  rw [seidelFibreInfinity_apply, seidelFibreInfinity_apply] at h
  exact seidelMk_right_injective k Y (by
    intro hz
    have h1 := congrFun hz 1
    simpa [seidelInfinityVector] using h1) h

/-- The two vectors `(1,0)` and `(0,1)` define different points of the projective line. -/
@[blueprint "HodgeAtoms.projectivization_mk'_seidelZeroVector_ne_seidelInfinityVector"]
theorem projectivization_mk'_seidelZeroVector_ne_seidelInfinityVector :
    Projectivization.mk' ℂ seidelZeroVector ≠
      Projectivization.mk' ℂ seidelInfinityVector := by
  intro h
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk'_eq_mk'_iff (K := ℂ) seidelZeroVector seidelInfinityVector).mp h
  have h2 : (a : ℂ) • seidelInfinityVector.val = seidelZeroVector.val :=
    congrArg Subtype.val ha
  have h4 := congrFun h2 1
  rw [Pi.smul_apply, smul_eq_mul] at h4
  have h5 : (a : ℂ) = 0 := by
    simpa [seidelInfinityVector, seidelZeroVector] using h4
  exact a.ne_zero h5

/-- The two fibres of the Seidel space at `[1,0]` and `[0,1]` are disjoint. -/
@[blueprint "HodgeAtoms.seidelFibreZero_ne_seidelFibreInfinity"]
theorem seidelFibreZero_ne_seidelFibreInfinity (y y' : Y) :
    seidelFibreZero k Y y ≠ seidelFibreInfinity k Y y' := by
  intro h
  rw [seidelFibreZero_apply, seidelFibreInfinity_apply] at h
  have key := seidelMk_eq_seidelMk_iff (k := k) (Y := Y)
    (v := seidelZeroVector) (v' := seidelInfinityVector) (y := y) (y' := y')
  obtain ⟨s, hs, -⟩ := key.mp h
  have h2 : (s : ℂ) • seidelInfinityVector.val = seidelZeroVector.val :=
    congrArg Subtype.val hs
  have h4 := congrFun h2 1
  rw [Pi.smul_apply, smul_eq_mul] at h4
  have h5 : (s : ℂ) = 0 := by
    simpa [seidelInfinityVector, seidelZeroVector] using h4
  exact s.ne_zero h5

/-- The projection of a class `[v, y]` of the Seidel space to the projective line is the class
of the vector `v`. -/
@[blueprint "HodgeAtoms.seidelProjection_mk"]
theorem seidelProjection_mk (v : SeidelVector) (y : Y) :
    seidelProjection k Y (seidelMk k v y) = Projectivization.mk' ℂ v := by
  rfl

/-- The projection of the fibre over `[1,0]` is the point `[1,0]` of the projective line. -/
@[blueprint "HodgeAtoms.seidelProjection_fibreZero"]
theorem seidelProjection_fibreZero (y : Y) :
    seidelProjection k Y (seidelFibreZero k Y y) =
      Projectivization.mk' ℂ seidelZeroVector := by
  rw [seidelFibreZero_apply, seidelProjection_mk]

/-- The projection of the fibre over `[0,1]` is the point `[0,1]` of the projective line. -/
@[blueprint "HodgeAtoms.seidelProjection_fibreInfinity"]
theorem seidelProjection_fibreInfinity (y : Y) :
    seidelProjection k Y (seidelFibreInfinity k Y y) =
      Projectivization.mk' ℂ seidelInfinityVector := by
  rw [seidelFibreInfinity_apply, seidelProjection_mk]

/-- The fibre over `[1,0]` of the projection is the range of the inclusion of the fibre over
`[1,0]`. -/
@[blueprint "HodgeAtoms.mem_range_seidelFibreZero_iff"]
theorem mem_range_seidelFibreZero_iff (z : SeidelSpace k Y) :
    z ∈ Set.range (seidelFibreZero k Y) ↔
      seidelProjection k Y z = Projectivization.mk' ℂ seidelZeroVector := by
  constructor
  · rintro ⟨y, rfl⟩
    exact seidelProjection_fibreZero k Y y
  · intro hz
    have hex : ∃ (v : SeidelVector) (y : Y), seidelMk k v y = z := by
      let _inst := cocharacterTwistAction k Y
      obtain ⟨p, hp⟩ := Quotient.exists_rep z
      exact ⟨p.1, p.2, hp⟩
    obtain ⟨v, y, rfl⟩ := hex
    rw [seidelProjection_mk] at hz
    obtain ⟨s, hs⟩ :=
      (Projectivization.mk'_eq_mk'_iff (K := ℂ) v seidelZeroVector).mp hz
    have hs' : s • seidelZeroVector = v := hs
    refine ⟨(s ^ k)⁻¹ • y, ?_⟩
    rw [seidelFibreZero_apply]
    exact ((seidelMk_eq_seidelMk_iff (k := k) (Y := Y) (v := v) (y := y)
      (v' := seidelZeroVector) (y' := (s ^ k)⁻¹ • y)).mpr
      ⟨s, hs', by rw [smul_inv_smul]⟩).symm

/-- The fibre over `[0,1]` of the projection is the range of the inclusion of the fibre over
`[0,1]`. -/
@[blueprint "HodgeAtoms.mem_range_seidelFibreInfinity_iff"]
theorem mem_range_seidelFibreInfinity_iff (z : SeidelSpace k Y) :
    z ∈ Set.range (seidelFibreInfinity k Y) ↔
      seidelProjection k Y z = Projectivization.mk' ℂ seidelInfinityVector := by
  constructor
  · rintro ⟨y, rfl⟩
    exact seidelProjection_fibreInfinity k Y y
  · intro hz
    have hex : ∃ (v : SeidelVector) (y : Y), seidelMk k v y = z := by
      let _inst := cocharacterTwistAction k Y
      obtain ⟨p, hp⟩ := Quotient.exists_rep z
      exact ⟨p.1, p.2, hp⟩
    obtain ⟨v, y, rfl⟩ := hex
    rw [seidelProjection_mk] at hz
    obtain ⟨s, hs⟩ :=
      (Projectivization.mk'_eq_mk'_iff (K := ℂ) v seidelInfinityVector).mp hz
    have hs' : s • seidelInfinityVector = v := hs
    refine ⟨(s ^ k)⁻¹ • y, ?_⟩
    rw [seidelFibreInfinity_apply]
    exact ((seidelMk_eq_seidelMk_iff (k := k) (Y := Y) (v := v) (y := y)
      (v' := seidelInfinityVector) (y' := (s ^ k)⁻¹ • y)).mpr
      ⟨s, hs', by rw [smul_inv_smul]⟩).symm

end

end HodgeAtoms
