module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.RingTheory.NodalChart.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
import StacksFrontier.AlgebraicGeometry.Quot.StableModelExistence.NodalChartNormal
import StacksFrontier.RingTheory.AdicCompletion.ExtendedIdealOfTorsionGap

public section
namespace HodgeAtoms.SchemeGRR
open Stacks
universe u

theorem nodal_flat_cancel {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Flat) {x y : A} (hc : ∀ c, y * c ∈ Ideal.span {x} → c ∈ Ideal.span {x})
    (z : B) (hz : f y * z ∈ Ideal.span {f x}) : z ∈ Ideal.span {f x} := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  have hl : (Ideal.span {x}).colon (Ideal.span {y} : Set A) ≤ Ideal.span {x} := by
    intro a ha
    apply hc
    rw [mul_comm]
    exact Submodule.mem_colon.mp ha y (Ideal.mem_span_singleton_self y)
  have hx : (Ideal.span {x}).map (algebraMap A B) = Ideal.span {f x} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  rw [← hx] at hz ⊢
  apply Ideal.map_mono hl
  apply Stacks.Ideal.mem_map_colon_of_flat _ _ (Submodule.fg_span_singleton _)
  intro a ha
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [map_mul, mul_assoc]
  exact Ideal.mul_mem_left _ _ hz

theorem nodal_regular_of_flat {R B : Type u} [CommRing R] [CommRing B] [IsDomain B]
    (h : R) (f : nodalChartRing R h →+* B) (hf : f.Flat)
    (hne : Ideal.span {f (nodalGen R h 0), f (nodalGen R h 1)} ≠ ⊤) :
    RingTheory.Sequence.IsRegular B [f (nodalGen R h 0), f (nodalGen R h 1)] := by
  let x := nodalGen R h 0
  let y := nodalGen R h 1
  have hxy : ∀ c, y * c ∈ Ideal.span {x} → c ∈ Ideal.span {x} :=
    fun _ => mem_span_nodalGen_zero_of_mul
  let s := nodalLift (h := h) ![y,x] (by
    change y * x = _
    rw [mul_comm]; exact nodalGen_zero_mul_nodalGen_one h)
  have sx : s x = y := nodalLift_nodalGen _ _ 0
  have sy : s y = x := nodalLift_nodalGen _ _ 1
  have ss : s.comp s = AlgHom.id R _ := by
    apply nodalChartRing_algHom_ext
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change s (s x) = x
      rw [sx, sy]
    · change s (s y) = y
      rw [sy, sx]
  have swap : ∀ c, x * c ∈ Ideal.span {y} → c ∈ Ideal.span {y} := by
    intro c hc
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hc
    have hc' := congrArg s ha
    rw [map_mul, map_mul, sy, sx] at hc'
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hxy (s c) (Ideal.mem_span_singleton'.mpr ⟨_, hc'⟩))
    have h2 := congrArg s hb
    rw [map_mul, sx, ← AlgHom.comp_apply, ss, AlgHom.id_apply] at h2
    exact Ideal.mem_span_singleton'.mpr ⟨_, h2⟩
  have hx : f x ≠ 0 := by
    intro he
    have h1 := nodal_flat_cancel f hf swap 1 (by rw [he, zero_mul]; exact Ideal.zero_mem _)
    apply hne
    refine top_unique fun a _ => ?_
    rw [← mul_one a]
    apply Ideal.mul_mem_left
    exact (Ideal.span_mono (show ({f y} : Set B) ⊆ {f x, f y} by simp)) h1
  change RingTheory.Sequence.IsRegular B [f x, f y]
  refine ⟨?_, fun he => hne ?_⟩
  · refine ⟨fun i hi => ?_⟩
    have hi2 : i < 2 := by simpa using hi
    interval_cases i
    · intro a b hab
      obtain ⟨a₀, rfl⟩ := Submodule.mkQ_surjective _ a
      obtain ⟨b₀, rfl⟩ := Submodule.mkQ_surjective _ b
      dsimp only at hab
      rw [← map_smul, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq] at hab
      have hz : (Ideal.ofList ([] : List B) • ⊤ : Submodule B B) = ⊥ := by simp [Ideal.ofList]
      rw [List.take_zero, hz, Submodule.mem_bot, sub_eq_zero] at hab
      have he : a₀ = b₀ := mul_left_cancel₀ hx hab
      rw [he]
    · intro a b hab
      obtain ⟨a₀, rfl⟩ := Submodule.mkQ_surjective _ a
      obtain ⟨b₀, rfl⟩ := Submodule.mkQ_surjective _ b
      dsimp only at hab
      rw [← map_smul, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq] at hab
      have hof : Ideal.ofList [f x] = Ideal.span {f x} := by simp [Ideal.ofList]
      have ht : List.take 1 [f x, f y] = [f x] := rfl
      rw [ht, hof] at hab
      have hm : f y * (a₀ - b₀) ∈ Ideal.span {f x} := by
        simpa [mul_sub, smul_eq_mul, Ideal.smul_top_eq_map] using hab
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ht, hof]
      simpa [Ideal.smul_top_eq_map] using nodal_flat_cancel f hf hxy _ hm
  · rw [smul_eq_mul, Ideal.mul_top] at he
    have hid : Ideal.ofList [f x, f y] = Ideal.span {f x, f y} := by
      unfold Ideal.ofList
      congr 1
      ext; simp
    rw [hid] at he
    exact he.symm

end HodgeAtoms.SchemeGRR
