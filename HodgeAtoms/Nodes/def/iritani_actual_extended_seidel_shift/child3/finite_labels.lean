module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.component_images

public noncomputable section
namespace HodgeAtoms

/-- In a torus-invariant set with finite projection fibres, every label is
fixed and is represented over one of the three base orbits. -/
theorem seidelFiniteFibreLabels (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    (D : Set (SeidelSpace k Y)) (ht : ∀ t : Bool → ℂˣ, ∀ z ∈ D, t • z ∈ D)
    (hf : ∀ v : SeidelVector, {z ∈ D | seidelProjection k Y z = Projectivization.mk' ℂ v}.Finite) :
    let A := {y : Y | ∃ v : SeidelVector, seidelMk k v y ∈ D}
    A.Finite ∧ ∀ y ∈ A, ∀ s : ℂˣ, s • y = y := by
  intro A
  let B := fun v : SeidelVector => {y : Y | seidelMk k v y ∈ D}
  have fin (v : SeidelVector) : (B v).Finite := by
    have hi : Function.Injective (seidelMk k v : Y → SeidelSpace k Y) :=
      fun _ _ => seidelMk_right_injective k Y v.property
    exact ((hf v).preimage hi.injOn).subset fun y hy => ⟨hy,seidelProjection_mk k Y v y⟩
  have fixed (y : Y) (hy : y ∈ A) (s : ℂˣ) : s • y = y := by
    obtain ⟨v,hv⟩ := hy
    let ev : (Unit → ℂˣ) →* ℂˣ := Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()
    letI : MulAction (Unit → ℂˣ) Y := MulAction.compHom Y ev
    have horb : (MulAction.orbit (Unit → ℂˣ) y).Finite := by
      apply (fin v).subset
      rintro _ ⟨t,rfl⟩
      have hm := ht (fun i => if i then t () else 1) _ hv
      change seidelMk k (scaleSecondCoordinate 1 v) (t () • y) ∈ D at hm
      have he : scaleSecondCoordinate 1 v = v := by
        apply Subtype.ext
        funext i
        fin_cases i
        · rfl
        · exact one_mul (v.val 1)
      rw [he] at hm
      exact hm
    exact complexTorus_fixed_of_finite_orbit y horb (fun _ => s)
  refine ⟨?_,fixed⟩
  let a : SeidelVector := ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩
  apply (((fin seidelZeroVector).union (fin seidelInfinityVector)).union (fin a)).subset
  intro y hy
  have hw := fixed y hy
  obtain ⟨v,hv⟩ := hy
  have norm (u : SeidelVector) (s r : ℂˣ) (he : s • u = scaleSecondCoordinate r v) :
      y ∈ B u := by
    have h := ht (fun _ => r) _ hv
    rw [seidelSpaceAction_mk,hw,← he] at h
    change seidelMk k u y ∈ D
    exact (seidelMk_eq_seidelMk_iff (k := k) (Y := Y)
      (v := s • u) (v' := u) (y := y) (y' := y) |>.mpr ⟨s,rfl,hw _⟩) ▸ h
  by_cases h0 : v.val 0 = 0
  · have h1 : v.val 1 ≠ 0 := by
      intro h1
      apply v.property
      funext i
      fin_cases i
      · exact h0
      · exact h1
    left; right
    apply norm seidelInfinityVector (Units.mk0 _ h1) 1
    apply Subtype.ext
    funext i
    fin_cases i
    · change v.val 1 * seidelInfinityVector.val 0 = v.val 0
      rw [seidelInfinityVector_val_zero,mul_zero,h0]
    · change v.val 1 * seidelInfinityVector.val 1 = 1 * v.val 1
      rw [seidelInfinityVector_val_one,mul_one,one_mul]
  by_cases h1 : v.val 1 = 0
  · left; left
    apply norm seidelZeroVector (Units.mk0 _ h0) 1
    apply Subtype.ext
    funext i
    fin_cases i
    · change v.val 0 * seidelZeroVector.val 0 = v.val 0
      rw [seidelZeroVector_val_zero,mul_one]
    · change v.val 0 * seidelZeroVector.val 1 = 1 * v.val 1
      rw [seidelZeroVector_val_one,mul_zero,one_mul,h1]
  right
  apply norm a (Units.mk0 _ h0) (Units.mk0 _ (div_ne_zero h0 h1))
  apply Subtype.ext
  funext i
  fin_cases i
  · exact mul_one (v.val 0)
  · change v.val 0 * 1 = v.val 0 / v.val 1 * v.val 1
    rw [mul_one,div_mul_cancel₀ _ h1]

end HodgeAtoms
