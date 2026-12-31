module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# The complementary face in a simplicial cone

For a simplicial salient cone `η` and a face `σ` of `η`, the face `ν` spanned by the rays of
`η` not in `σ` is the unique maximal face of `η` whose span meets the span of `σ` only in `0`
(step of Abramovich-Matsuki-Rashid, Lemma 5.10).
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- Every face of a simplicial salient cone is spanned by the ray generators lying in it. -/
theorem linkMult_face_eq_faceOfRays {V : Type*} [AddCommGroup V] [Module ℝ V]
    {η γ : PointedCone ℝ V} [Fintype (ToricRay η)] (hηs : η.IsSimplicial)
    (hsal : (η : ConvexCone ℝ V).Salient)
    (hγ : γ.IsFaceOf η) {gen : ToricRay η → V}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    γ = faceOfRays η {ρ : ToricRay η | gen ρ ∈ γ} := by
  have h := PointedCone.Face.eq_hull_image ⟨γ, hγ⟩
    (hull_range_rayGen_of_isSimplicial hηs hsal hgen)
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ PointedCone.hull ℝ (gen '' {ρ : ToricRay η | gen ρ ∈ γ}) :=
      (le_of_eq h) hx
    obtain ⟨c, hc0, hcnn, hc⟩ := (PointedCone.mem_hull_image_iff_sum).1 hx'
    exact (mem_faceOfRays_iff_sum _ x hsal hgen).2 ⟨c, hc0, hcnn, hc⟩
  · intro x hx
    obtain ⟨c, hc0, hcnn, hc⟩ := (mem_faceOfRays_iff_sum _ x hsal hgen).1 hx
    have hx' : x ∈ PointedCone.hull ℝ (gen '' {ρ : ToricRay η | gen ρ ∈ γ}) :=
      (PointedCone.mem_hull_image_iff_sum).2 ⟨c, hc0, hcnn, hc⟩
    have hseteq : {ρ : ToricRay η | gen ρ ∈ γ} =
        {j : ToricRay η | gen j ∈ (⟨γ, hγ⟩ : PointedCone.Face η)} := rfl
    rw [hseteq, ← h] at hx'
    exact hx'

/-- A π-dependent face `σ` of a simplicial cone `η` contains some ray generator of `η`. -/
theorem linkMult_exists_rayGen_mem {K : ConeComplex.{u}} {B : K.Cobordism} {c₀ : K.Cell}
    {σ η : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    (hηmem : η ∈ (B.fan c₀).cones) (hηs : η.IsSimplicial)
    (hsal : (η : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient) (hdσ : IsPiDependent σ)
    (hface : σ.IsFaceOf η) {gen : ToricRay η → ((K.rays c₀ → ℝ) × ℝ)}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) : ∃ ρ : ToricRay η, gen ρ ∈ σ := by
  haveI : Finite (ToricRay η) :=
    ToricRay.finite_of_fg ((B.fan c₀).isToricCone hηmem).fg
  haveI : Fintype (ToricRay η) := Fintype.ofFinite _
  by_contra hcon
  push Not at hcon
  have hσeq : σ = faceOfRays η {ρ | gen ρ ∈ σ} :=
    linkMult_face_eq_faceOfRays hηs hsal hface hgen
  have hempty : ({ρ | gen ρ ∈ σ} : Set (ToricRay η)) = ∅ := by
    ext ρ
    simp [hcon ρ]
  rw [hempty] at hσeq
  have hbot : σ = ⊥ := by
    rw [hσeq]
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨c, hc0, -, hc⟩ := (mem_faceOfRays_iff_sum ∅ x hsal hgen).1 hx
    have hc0' : c = 0 := funext fun j => hc0 j (by simp)
    rw [← hc, hc0']
    simp
  rw [isPiDependent_iff] at hdσ
  apply hdσ
  intro x hx y hy _
  rw [hbot] at hx hy
  have hx0 : x = 0 := by simpa using hx
  have hy0 : y = 0 := by simpa using hy
  rw [hx0, hy0]

/-- The complementary face `ν` of a face `σ` of a simplicial cone `η` is the unique maximal
face of `η` whose span meets the span of `σ` only in `0`. -/
theorem linkMult_complement {K : ConeComplex.{u}} {B : K.Cobordism} {c₀ : K.Cell}
    {σ η : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    (hηmem : η ∈ (B.fan c₀).cones) (hηs : η.IsSimplicial)
    (hsal : (η : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient) (hface : σ.IsFaceOf η)
    {gen : ToricRay η → ((K.rays c₀ → ℝ) × ℝ)}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    ∃ ν : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ),
      ν = faceOfRays η {ρ | gen ρ ∈ σ}ᶜ ∧ ν.IsFaceOf η ∧
      (Submodule.span ℝ (ν : Set ((K.rays c₀ → ℝ) × ℝ)) ⊓
        Submodule.span ℝ (σ : Set ((K.rays c₀ → ℝ) × ℝ))) = ⊥ ∧
      Maximal (fun ν' : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ) => ν'.IsFaceOf η ∧
        (Submodule.span ℝ (ν' : Set ((K.rays c₀ → ℝ) × ℝ)) ⊓
          Submodule.span ℝ (σ : Set ((K.rays c₀ → ℝ) × ℝ))) = ⊥) ν ∧
      (∀ ν' : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ),
        Maximal (fun ν'' : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ) => ν''.IsFaceOf η ∧
          (Submodule.span ℝ (ν'' : Set ((K.rays c₀ → ℝ) × ℝ)) ⊓
            Submodule.span ℝ (σ : Set ((K.rays c₀ → ℝ) × ℝ))) = ⊥) ν' → ν' = ν) := by
  classical
  haveI : Finite (ToricRay η) :=
    ToricRay.finite_of_fg ((B.fan c₀).isToricCone hηmem).fg
  haveI : Fintype (ToricRay η) := Fintype.ofFinite _
  set S0 : Set (ToricRay η) := {ρ | gen ρ ∈ σ} with hS0def
  set ν : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ) := faceOfRays η S0ᶜ with hνdef
  have hσeq : σ = faceOfRays η S0 := linkMult_face_eq_faceOfRays hηs hsal hface hgen
  have hmono : ∀ {T S : Set (ToricRay η)}, T ⊆ S → faceOfRays η T ≤ faceOfRays η S := by
    intro T S hTS x hx
    obtain ⟨c, hc0, hcnn, hc⟩ := (mem_faceOfRays_iff_sum T x hsal hgen).1 hx
    exact (mem_faceOfRays_iff_sum S x hsal hgen).2
      ⟨c, fun j hj => hc0 j (fun hjT => hj (hTS hjT)), hcnn, hc⟩
  have hspanface : ∀ T : Set (ToricRay η),
      Submodule.span ℝ ((faceOfRays η T :
        PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)) : Set ((K.rays c₀ → ℝ) × ℝ)) =
        Submodule.span ℝ (gen '' T) := by
    intro T
    apply le_antisymm
    · rw [Submodule.span_le]
      intro y hy
      obtain ⟨c, hc0, -, hc⟩ := (mem_faceOfRays_iff_sum T y hsal hgen).1 hy
      rw [← hc]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      by_cases hj : j ∈ T
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [hc0 j hj, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨ρ, hρT, rfl⟩
      exact Submodule.subset_span (rayGen_mem_faceOfRays hρT hgen)
  have hspanσ : Submodule.span ℝ (σ : Set ((K.rays c₀ → ℝ) × ℝ)) =
      Submodule.span ℝ (gen '' S0) := by
    rw [hσeq]
    exact hspanface _
  have hspanν : Submodule.span ℝ (ν : Set ((K.rays c₀ → ℝ) × ℝ)) =
      Submodule.span ℝ (gen '' S0ᶜ) := hspanface _
  have hdisjsets : Disjoint S0ᶜ S0 := by
    rw [Set.disjoint_left]
    intro ρ hρ1 hρ2
    exact hρ1 hρ2
  have hdisj : Disjoint (Submodule.span ℝ (ν : Set ((K.rays c₀ → ℝ) × ℝ)))
      (Submodule.span ℝ (σ : Set ((K.rays c₀ → ℝ) × ℝ))) := by
    rw [hspanν, hspanσ]
    exact (linearIndependent_rayGen_of_isSimplicial hηs hsal hgen).disjoint_span_image hdisjsets
  have hdisjeq : (Submodule.span ℝ (ν : Set ((K.rays c₀ → ℝ) × ℝ)) ⊓
      Submodule.span ℝ (σ : Set ((K.rays c₀ → ℝ) × ℝ))) = ⊥ :=
    le_antisymm (disjoint_iff_inf_le.1 hdisj) bot_le
  have hfaceν : ν.IsFaceOf η := faceOfRays_isFaceOf hηs hsal _
  have hνle : ∀ ν' : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ), ν'.IsFaceOf η →
      (Submodule.span ℝ (ν' : Set ((K.rays c₀ → ℝ) × ℝ)) ⊓
        Submodule.span ℝ (σ : Set ((K.rays c₀ → ℝ) × ℝ))) = ⊥ → ν' ≤ ν := by
    intro ν' hf' hd'
    have hν'eq : ν' = faceOfRays η {ρ | gen ρ ∈ ν'} :=
      linkMult_face_eq_faceOfRays hηs hsal hf' hgen
    have hTsub : {ρ : ToricRay η | gen ρ ∈ ν'} ⊆ S0ᶜ := by
      intro ρ hρT
      by_contra hρS
      have hρσ : gen ρ ∈ σ := not_not.mp hρS
      have hmem : gen ρ ∈ Submodule.span ℝ (ν' : Set ((K.rays c₀ → ℝ) × ℝ)) ⊓
          Submodule.span ℝ (σ : Set ((K.rays c₀ → ℝ) × ℝ)) :=
        ⟨Submodule.subset_span hρT, Submodule.subset_span hρσ⟩
      rw [hd'] at hmem
      exact (hgen ρ).2 ((Submodule.mem_bot ℝ).1 hmem)
    rw [hν'eq]
    exact hmono hTsub
  refine ⟨ν, rfl, hfaceν, hdisjeq, ⟨⟨hfaceν, hdisjeq⟩, ?_⟩, ?_⟩
  · intro ν' hν' _
    exact hνle ν' hν'.1 hν'.2
  · intro ν' hν'max
    obtain ⟨hf', hd'⟩ := hν'max.1
    exact le_antisymm (hνle ν' hf' hd') (hν'max.2 ⟨hfaceν, hdisjeq⟩ (hνle ν' hf' hd'))

end HodgeAtoms
