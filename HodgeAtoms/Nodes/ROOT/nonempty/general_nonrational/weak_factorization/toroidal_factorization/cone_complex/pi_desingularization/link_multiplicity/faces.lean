module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Faces of a simplicial cone in a product space

A face of a simplicial cone `η` in `E × ℝ` is π-independent exactly when the projections of
its ray generators are linearly independent. For a circuit `σ` of a cobordism, a face of a
cone `η` containing `σ` is π-independent exactly when it does not contain all rays of `σ`;
the maximal such faces are obtained by omitting one ray of `σ` (Abramovich-Matsuki-Rashid,
Lemma 5.10).
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- A sum supported on a set `A` is the sum over the subtype `A`. -/
theorem linkMult_sum_eq_sum_subtype_of_support {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {A : Set ι} [DecidablePred (· ∈ A)] {t : ι → ℝ} {v : ι → E}
    (ht : ∀ ρ ∉ A, t ρ = 0) :
    (∑ ρ, t ρ • v ρ) = ∑ ρ : A, t ρ.1 • v ρ.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun ρ => ρ ∈ A) (fun ρ => t ρ • v ρ)]
  have h2 : (∑ ρ : {ρ // ρ ∉ A}, t ρ.1 • v ρ.1) = 0 :=
    Finset.sum_eq_zero fun ρ _ => by rw [ht ρ.1 ρ.2, zero_smul]
  rw [h2, add_zero]

/-- The face spanned by a subset of rays is monotone in the subset. -/
theorem linkMult_faceOfRays_mono {V : Type*} [AddCommGroup V] [Module ℝ V]
    {η : PointedCone ℝ V} [Fintype (ToricRay η)] {T S : Set (ToricRay η)} (hTS : T ⊆ S) :
    faceOfRays η T ≤ faceOfRays η S :=
  faceOfRays_mono hTS

/-- The face spanned by rays of `η` is the hull of the ray generators. -/
theorem linkMult_faceOfRays_eq_hull {V : Type*} [AddCommGroup V] [Module ℝ V]
    {η : PointedCone ℝ V} [Fintype (ToricRay η)] (A : Set (ToricRay η))
    (hsal : (η : ConvexCone ℝ V).Salient) {gen : ToricRay η → V}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    faceOfRays η A = PointedCone.hull ℝ (gen '' A) :=
  faceOfRays_eq_hull_image hsal hgen A

/-- The span of the face spanned by rays of `η` is the span of those ray generators. -/
theorem linkMult_span_faceOfRays {V : Type*} [AddCommGroup V] [Module ℝ V]
    {η : PointedCone ℝ V} [Fintype (ToricRay η)] (A : Set (ToricRay η))
    (hsal : (η : ConvexCone ℝ V).Salient) {gen : ToricRay η → V}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    Submodule.span ℝ ((faceOfRays η A : PointedCone ℝ V) : Set V) =
      Submodule.span ℝ (gen '' A) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    obtain ⟨c, hc0, -, hc⟩ := (mem_faceOfRays_iff_sum A y hsal hgen).1 hy
    rw [← hc]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    by_cases hj : j ∈ A
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [hc0 j hj, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨ρ, hρA, rfl⟩
    exact Submodule.subset_span (rayGen_mem_faceOfRays hρA hgen)

/-- A face of a simplicial cone in `E × ℝ` is π-independent exactly when the projections of
its ray generators are linearly independent. -/
theorem linkMult_piIndep_faceOfRays_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {η : PointedCone ℝ (E × ℝ)} [Fintype (ToricRay η)] (hηs : η.IsSimplicial)
    (hsal : (η : ConvexCone ℝ (E × ℝ)).Salient) (A : Set (ToricRay η))
    {gen : ToricRay η → (E × ℝ)}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    ¬ IsPiDependent (faceOfRays η A) ↔
      LinearIndependent ℝ (fun ρ : A => (gen ρ.1).1) := by
  classical
  have hlin : LinearIndependent ℝ gen :=
    linearIndependent_rayGen_of_isSimplicial hηs hsal hgen
  constructor
  · intro hindep
    by_contra hnotindep
    rw [Fintype.linearIndependent_iff] at hnotindep
    push Not at hnotindep
    obtain ⟨g, hgsum, k0, hk0⟩ := hnotindep
    have hg0 : g ≠ 0 := fun hg => hk0 (by simp [hg])
    set t : ToricRay η → ℝ := fun ρ => if h : ρ ∈ A then g ⟨ρ, h⟩ else 0 with htdef
    have htne : t ≠ 0 := by
      intro ht
      apply hg0
      funext ρ
      have h1 := congrFun ht ρ.1
      simp only [htdef, dite_eq_left ρ.2, Pi.zero_apply] at h1
      exact h1
    have htsum : (∑ ρ, t ρ • (gen ρ).1) = 0 := by
      rw [linkMult_sum_eq_sum_subtype_of_support (A := A)
        (fun ρ hρ => dite_eq_right hρ)]
      rw [← hgsum]
      exact Finset.sum_congr rfl (fun ρ _ => by simp only [htdef, dite_eq_left ρ.2])
    have hdep := isPiDependent_hull_of_relation hlin (α := fun _ => (1 : ℝ))
      (fun _ => one_pos) (fun _ => (one_smul ℝ _).symm) htne htsum
      (fun ρ hρ => dite_eq_right hρ)
    apply hindep
    rw [linkMult_faceOfRays_eq_hull A hsal hgen]
    exact hdep
  · intro hindep
    by_contra hdep
    rw [linkMult_faceOfRays_eq_hull A hsal hgen] at hdep
    obtain ⟨t, htne, htsupp, htrel⟩ := exists_relation_of_isPiDependent_hull hlin
      (α := fun _ => (1 : ℝ)) (fun _ => one_pos) (fun _ => (one_smul ℝ _).symm) hdep
    rw [linkMult_sum_eq_sum_subtype_of_support htsupp] at htrel
    have hcoeff := (Fintype.linearIndependent_iff.1 hindep) (fun ρ : A => t ρ.1) htrel
    apply htne
    funext ρ
    by_cases hρ : ρ ∈ A
    · have h1 := hcoeff ⟨ρ, hρ⟩
      simpa using h1
    · exact htsupp ρ hρ

/-- A proper face spanned by rays of a circuit `σ` inside `η` is π-independent. -/
theorem linkMult_piIndep_faceOfRays_of_ne {K : ConeComplex.{u}} {B : K.Cobordism}
    {c₀ : K.Cell} {σ η : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    [Fintype (ToricRay η)]
    (hσmem : σ ∈ (B.fan c₀).cones) (hηs : η.IsSimplicial)
    (hsalη : (η : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient)
    (hσ : B.IsCircuit c₀ σ) (hface : σ.IsFaceOf η)
    {gen : ToricRay η → ((K.rays c₀ → ℝ) × ℝ)}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0)
    {A : Set (ToricRay η)} (hAS : A ⊆ {ρ | gen ρ ∈ σ}) (hAne : A ≠ {ρ | gen ρ ∈ σ}) :
    ¬ IsPiDependent (faceOfRays η A) := by
  classical
  intro hdepA
  have hσeq : σ = faceOfRays η {ρ | gen ρ ∈ σ} :=
    linkMult_face_eq_faceOfRays hηs hsalη hface hgen
  have hle : faceOfRays η A ≤ σ := by
    rw [hσeq]
    exact linkMult_faceOfRays_mono hAS
  have hfaceAη : (faceOfRays η A).IsFaceOf η := faceOfRays_isFaceOf hηs hsalη A
  have hfaceAσ : (faceOfRays η A).IsFaceOf σ := by
    have h := PointedCone.IsFaceOf.inf_of_le hfaceAη hface.le
    rwa [inf_eq_right.2 hle] at h
  have hmemA : faceOfRays η A ∈ (B.fan c₀).cones :=
    (B.fan c₀).mem_of_isFaceOf hσmem hfaceAσ
  have hmin : Minimal (fun τ => τ ∈ (B.fan c₀).cones ∧ IsPiDependent τ) σ :=
    ConeComplex.Cobordism.isCircuit_iff.1 hσ
  have hle2 : σ ≤ faceOfRays η A := hmin.2 ⟨hmemA, hdepA⟩ hle
  apply hAne
  apply le_antisymm hAS
  intro ρ hρS
  have hρσ : gen ρ ∈ σ := hρS
  exact (rayGen_mem_faceOfRays_iff hηs hsalη A ρ hgen).1 (hle2 hρσ)

/-- The projections of the ray generators of a simplicial cone `η` containing a circuit `σ`
satisfy exactly one relation, supported on the rays of `σ` with all coefficients nonzero. -/
theorem linkMult_exists_unique_relation {K : ConeComplex.{u}} {B : K.Cobordism}
    {c₀ : K.Cell} {σ η : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    [Fintype (ToricRay η)]
    (hσmem : σ ∈ (B.fan c₀).cones) (hηmem : η ∈ (B.fan c₀).cones)
    (hηs : η.IsSimplicial) (hsalη : (η : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient)
    (hdσ : IsPiDependent σ) (hσ : B.IsCircuit c₀ σ) (hface : σ.IsFaceOf η)
    {gen : ToricRay η → ((K.rays c₀ → ℝ) × ℝ)}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    ∃ t0 : ToricRay η → ℝ,
      (∀ ρ, gen ρ ∉ σ → t0 ρ = 0) ∧ (∀ ρ, gen ρ ∈ σ → t0 ρ ≠ 0) ∧
      (∑ ρ, t0 ρ • (gen ρ).1) = 0 ∧
      ∀ t : ToricRay η → ℝ, (∑ ρ, t ρ • (gen ρ).1) = 0 →
        ∃ μ : ℝ, ∀ ρ, t ρ = μ * t0 ρ := by
  classical
  set S0 : Set (ToricRay η) := {ρ | gen ρ ∈ σ} with hS0def
  have hσeq : σ = faceOfRays η S0 := linkMult_face_eq_faceOfRays hηs hsalη hface hgen
  have hS0dep : ¬ LinearIndependent ℝ (fun ρ : S0 => (gen ρ.1).1) := by
    intro hindep
    have hnotdep : ¬ IsPiDependent (faceOfRays η S0) :=
      (linkMult_piIndep_faceOfRays_iff hηs hsalη S0 hgen).2 hindep
    rw [← hσeq] at hnotdep
    exact hnotdep hdσ
  rw [Fintype.linearIndependent_iff] at hS0dep
  push Not at hS0dep
  obtain ⟨g, hgsum, k0, hk0⟩ := hS0dep
  set t0 : ToricRay η → ℝ := fun ρ => if h : ρ ∈ S0 then g ⟨ρ, h⟩ else 0 with ht0def
  have ht0supp : ∀ ρ, gen ρ ∉ σ → t0 ρ = 0 := fun ρ hρ => dite_eq_right hρ
  have ht0sum : (∑ ρ, t0 ρ • (gen ρ).1) = 0 := by
    rw [linkMult_sum_eq_sum_subtype_of_support (A := S0) (fun ρ hρ => dite_eq_right hρ)]
    rw [← hgsum]
    exact Finset.sum_congr rfl (fun ρ _ => by simp only [ht0def, dite_eq_left ρ.2])
  have ht0ne : ∀ ρ, gen ρ ∈ σ → t0 ρ ≠ 0 := by
    intro ρ hρS ht0ρ0
    have hgρ : g ⟨ρ, hρS⟩ = 0 := by
      have h1 : t0 ρ = g ⟨ρ, hρS⟩ := dite_eq_left hρS
      rw [ht0ρ0] at h1
      exact h1.symm
    have hAne : (S0 \ {ρ}) ≠ S0 := by
      intro heq
      have hmem : ρ ∈ S0 \ {ρ} := heq.symm ▸ hρS
      simp at hmem
    have hindepA : LinearIndependent ℝ
        (fun ρ' : (S0 \ {ρ} : Set (ToricRay η)) => (gen ρ'.1).1) :=
      (linkMult_piIndep_faceOfRays_iff hηs hsalη (S0 \ {ρ}) hgen).1
        (linkMult_piIndep_faceOfRays_of_ne hσmem hηs hsalη hσ hface hgen
          Set.sdiff_subset hAne)
    have hsuppA : ∀ x ∉ (S0 \ {ρ} : Set (ToricRay η)), t0 x = 0 := by
      intro x hxA
      by_cases hxS : x ∈ S0
      · have hxp : x = ρ := by
          by_contra hne
          exact hxA ⟨hxS, fun hmem => hne (Set.mem_singleton_iff.1 hmem)⟩
        subst hxp
        exact ht0ρ0
      · exact ht0supp x hxS
    have hrelA : (∑ x : (S0 \ {ρ} : Set (ToricRay η)), t0 x.1 • (gen x.1).1) = 0 := by
      have h := (linkMult_sum_eq_sum_subtype_of_support (v := fun ρ' => (gen ρ').1)
        hsuppA).symm
      rw [ht0sum] at h
      convert h using 2
      ext ρ
      simp
    have hcoeffA := (Fintype.linearIndependent_iff.1 hindepA)
      (fun x : (S0 \ {ρ} : Set (ToricRay η)) => t0 x.1) hrelA
    have hgall : ∀ x : S0, g x = 0 := by
      intro x
      by_cases hxp : x.1 = ρ
      · have hxeq : x = ⟨ρ, hρS⟩ := Subtype.ext hxp
        rw [hxeq]
        exact hgρ
      · have hxA : x.1 ∈ (S0 \ {ρ} : Set (ToricRay η)) :=
          ⟨x.2, by simp [hxp]⟩
        have h1 := hcoeffA ⟨x.1, hxA⟩
        have h2 : t0 x.1 = g x := dite_eq_left x.2
        rw [h2] at h1
        exact h1
    exact hk0 (hgall k0)
  refine ⟨t0, ht0supp, ht0ne, ht0sum, ?_⟩
  intro t ht
  have hlin : LinearIndependent ℝ gen :=
    linearIndependent_rayGen_of_isSimplicial hηs hsalη hgen
  have hsumfst : ∀ u : ToricRay η → ℝ,
      (∑ ρ, u ρ • gen ρ).1 = ∑ ρ, u ρ • (gen ρ).1 := by
    intro u
    simp [Prod.fst_sum, Prod.smul_fst]
  have hsum0 : (∑ ρ, t0 ρ • gen ρ) = (0, ∑ ρ, t0 ρ • (gen ρ).2) := by
    apply Prod.ext
    · simp only [Prod.fst_zero]
      rw [hsumfst]
      exact ht0sum
    · simp [Prod.snd_sum, Prod.smul_snd]
  have hh0 : (∑ ρ, t0 ρ • (gen ρ).2) ≠ 0 := by
    intro hz
    rw [hz] at hsum0
    have hcoeff := (Fintype.linearIndependent_iff.1 hlin) t0 (by simp [hsum0])
    obtain ⟨ρ0, hρ0⟩ := linkMult_exists_rayGen_mem hηmem hηs hsalη hdσ hface hgen
    exact ht0ne ρ0 hρ0 (hcoeff ρ0)
  set hgt : ℝ := ∑ ρ, t ρ • (gen ρ).2 with hgtdef
  have hsumt : (∑ ρ, t ρ • gen ρ) = (0, hgt) := by
    apply Prod.ext
    · simp only [Prod.fst_zero]
      rw [hsumfst]
      exact ht
    · simp [Prod.snd_sum, Prod.smul_snd, hgtdef]
  refine ⟨hgt / (∑ ρ, t0 ρ • (gen ρ).2), fun ρ => ?_⟩
  have hrel : (∑ ρ, (t ρ - (hgt / (∑ ρ, t0 ρ • (gen ρ).2)) * t0 ρ) • gen ρ) = 0 := by
    have hcalc : (∑ ρ, (t ρ - (hgt / (∑ ρ, t0 ρ • (gen ρ).2)) * t0 ρ) • gen ρ) =
        (∑ ρ, t ρ • gen ρ) -
          (hgt / (∑ ρ, t0 ρ • (gen ρ).2)) • (∑ ρ, t0 ρ • gen ρ) := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun ρ _ => by rw [sub_smul, mul_smul])
    rw [hcalc, hsumt, hsum0]
    have hh0' : (∑ ρ, t0 ρ * (gen ρ).2) ≠ 0 := by
      simpa only [smul_eq_mul] using hh0
    apply Prod.ext <;> simp [div_mul_cancel₀ _ hh0']
  have hcoeff := (Fintype.linearIndependent_iff.1 hlin)
    (fun ρ => t ρ - (hgt / (∑ ρ, t0 ρ • (gen ρ).2)) * t0 ρ) hrel ρ
  exact sub_eq_zero.1 hcoeff

/-- A π-independent face of `η` cannot contain all rays of the circuit `σ`. -/
theorem linkMult_not_subset_of_piIndep {K : ConeComplex.{u}} {B : K.Cobordism}
    {c₀ : K.Cell} {σ η : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    [Fintype (ToricRay η)]
    (hσmem : σ ∈ (B.fan c₀).cones) (hηmem : η ∈ (B.fan c₀).cones)
    (hηs : η.IsSimplicial) (hsalη : (η : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient)
    (hdσ : IsPiDependent σ) (hσ : B.IsCircuit c₀ σ) (hface : σ.IsFaceOf η)
    {A : Set (ToricRay η)} (hA : ¬ IsPiDependent (faceOfRays η A))
    {gen : ToricRay η → ((K.rays c₀ → ℝ) × ℝ)}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    ¬ ({ρ | gen ρ ∈ σ} ⊆ A) := by
  classical
  obtain ⟨t0, ht0supp, ht0ne, ht0sum, -⟩ :=
    linkMult_exists_unique_relation hσmem hηmem hηs hsalη hdσ hσ hface hgen
  intro hsub
  have hindep : LinearIndependent ℝ (fun ρ : A => (gen ρ.1).1) :=
    (linkMult_piIndep_faceOfRays_iff hηs hsalη A hgen).1 hA
  have hsuppA : ∀ ρ ∉ A, t0 ρ = 0 :=
    fun ρ hρ => ht0supp ρ (fun hρσ => hρ (hsub hρσ))
  have hrelA : (∑ ρ : A, t0 ρ.1 • (gen ρ.1).1) = 0 := by
    rw [← linkMult_sum_eq_sum_subtype_of_support (v := fun ρ' => (gen ρ').1) hsuppA]
    exact ht0sum
  have hcoeff := (Fintype.linearIndependent_iff.1 hindep) (fun ρ : A => t0 ρ.1) hrelA
  obtain ⟨ρ0, hρ0⟩ := linkMult_exists_rayGen_mem hηmem hηs hsalη hdσ hface hgen
  have h0 := hcoeff (⟨ρ0, hsub hρ0⟩ : A)
  exact ht0ne ρ0 hρ0 h0

/-- A face of `η` contained in `σ` and a face of `η` is a face of `σ`. -/
theorem linkMult_isFaceOf_sigma_of_le {K : ConeComplex.{u}}
    {c₀ : K.Cell} {σ η γ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    (hface : σ.IsFaceOf η) (hγ : γ.IsFaceOf η) (hle : γ ≤ σ) : γ.IsFaceOf σ := by
  have h := PointedCone.IsFaceOf.inf_of_le hγ hface.le
  rwa [inf_eq_right.2 hle] at h

/-- The maximal π-independent faces of a circuit `σ` are exactly the faces obtained by
omitting one ray of `σ`, viewed as faces of `η`. -/
theorem linkMult_maximal_sigma_iff {K : ConeComplex.{u}} {B : K.Cobordism}
    {c₀ : K.Cell} {σ η : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    [Fintype (ToricRay η)]
    (hσmem : σ ∈ (B.fan c₀).cones) (hηmem : η ∈ (B.fan c₀).cones)
    (hηs : η.IsSimplicial) (hsalη : (η : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient)
    (hdσ : IsPiDependent σ) (hσ : B.IsCircuit c₀ σ) (hface : σ.IsFaceOf η)
    (δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ))
    {gen : ToricRay η → ((K.rays c₀ → ℝ) × ℝ)}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    Maximal (fun γ => γ.IsFaceOf σ ∧ ¬ IsPiDependent γ) δ ↔
      ∃ x : ToricRay η, gen x ∈ σ ∧
        δ = faceOfRays η ({ρ | gen ρ ∈ σ} \ {x}) := by
  classical
  set S0 : Set (ToricRay η) := {ρ | gen ρ ∈ σ} with hS0def
  have hσeq : σ = faceOfRays η S0 := linkMult_face_eq_faceOfRays hηs hsalη hface hgen
  have hτprops : ∀ x : ToricRay η, gen x ∈ σ →
      (faceOfRays η (S0 \ {x})).IsFaceOf σ ∧
        ¬ IsPiDependent (faceOfRays η (S0 \ {x})) := by
    intro x hx
    have hne : (S0 \ {x}) ≠ S0 := by
      intro heq
      have hmem : x ∈ S0 \ {x} := heq.symm ▸ hx
      simp at hmem
    refine ⟨linkMult_isFaceOf_sigma_of_le hface (faceOfRays_isFaceOf hηs hsalη _) ?_,
      linkMult_piIndep_faceOfRays_of_ne hσmem hηs hsalη hσ hface hgen Set.sdiff_subset hne⟩
    rw [hσeq]
    exact linkMult_faceOfRays_mono Set.sdiff_subset
  constructor
  · intro hδmax
    obtain ⟨hδface, hδindep⟩ := hδmax.1
    have hδfaceη : δ.IsFaceOf η := isFaceOf_trans hδface hface
    have hδeq : δ = faceOfRays η {ρ : ToricRay η | gen ρ ∈ δ} :=
      linkMult_face_eq_faceOfRays hηs hsalη hδfaceη hgen
    have hBsub : {ρ : ToricRay η | gen ρ ∈ δ} ⊆ S0 := by
      intro ρ hρ
      exact hδface.le hρ
    have hBne : {ρ : ToricRay η | gen ρ ∈ δ} ≠ S0 := by
      intro heq
      apply hδindep
      rw [hδeq, heq, ← hσeq]
      exact hdσ
    obtain ⟨x, hxS, hxB⟩ := Set.not_subset.1
      (fun hsub => hBne (le_antisymm hBsub hsub))
    refine ⟨x, hxS, ?_⟩
    have hδle : δ ≤ faceOfRays η (S0 \ {x}) := by
      rw [hδeq]
      refine linkMult_faceOfRays_mono (fun ρ hρ => ⟨hBsub hρ, ?_⟩)
      simp only [Set.mem_singleton_iff]
      intro hρx
      exact hxB (hρx ▸ hρ)
    exact le_antisymm hδle (hδmax.2 (hτprops x hxS) hδle)
  · rintro ⟨x, hxS, rfl⟩
    obtain ⟨hτface, hτindep⟩ := hτprops x hxS
    refine ⟨⟨hτface, hτindep⟩, ?_⟩
    intro γ hγ hle
    obtain ⟨hγface, hγindep⟩ := hγ
    have hγfaceη : γ.IsFaceOf η := isFaceOf_trans hγface hface
    have hγeq : γ = faceOfRays η {ρ : ToricRay η | gen ρ ∈ γ} :=
      linkMult_face_eq_faceOfRays hηs hsalη hγfaceη hgen
    have hBsub : {ρ : ToricRay η | gen ρ ∈ γ} ⊆ S0 :=
      fun ρ hρ => hγface.le hρ
    have hBne : {ρ : ToricRay η | gen ρ ∈ γ} ≠ S0 := by
      intro heq
      apply hγindep
      rw [hγeq, heq, ← hσeq]
      exact hdσ
    have hsub : S0 \ {x} ⊆ {ρ : ToricRay η | gen ρ ∈ γ} := by
      intro ρ hρ
      have hρτ : gen ρ ∈ faceOfRays η (S0 \ {x}) :=
        rayGen_mem_faceOfRays hρ hgen
      exact hle hρτ
    have hBeq : {ρ : ToricRay η | gen ρ ∈ γ} = S0 \ {x} := by
      apply le_antisymm _ hsub
      intro ρ hρ
      refine ⟨hBsub hρ, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro hρx
      apply hBne
      apply le_antisymm hBsub
      intro ρ' hρ'S
      by_cases hρ'x : ρ' = x
      · subst hρ'x
        rw [hρx] at hρ
        exact hρ
      · exact hsub ⟨hρ'S, by simp [hρ'x]⟩
    rw [hγeq, hBeq]

/-- The maximal π-independent faces of `η` are exactly the faces obtained by omitting one
ray of the circuit `σ`. -/
theorem linkMult_maximal_eta_iff {K : ConeComplex.{u}} {B : K.Cobordism}
    {c₀ : K.Cell} {σ η : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    [Fintype (ToricRay η)]
    (hσmem : σ ∈ (B.fan c₀).cones) (hηmem : η ∈ (B.fan c₀).cones)
    (hηs : η.IsSimplicial) (hsalη : (η : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient)
    (hdσ : IsPiDependent σ) (hσ : B.IsCircuit c₀ σ) (hface : σ.IsFaceOf η)
    (γ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ))
    {gen : ToricRay η → ((K.rays c₀ → ℝ) × ℝ)}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ) γ ↔
      ∃ x : ToricRay η, gen x ∈ σ ∧ γ = faceOfRays η {ρ | ρ ≠ x} := by
  classical
  obtain ⟨t0, ht0supp, ht0ne, ht0sum, ht0uniq⟩ :=
    linkMult_exists_unique_relation hσmem hηmem hηs hsalη hdσ hσ hface hgen
  set S0 : Set (ToricRay η) := {ρ | gen ρ ∈ σ} with hS0def
  have hindep_omit : ∀ x : ToricRay η, gen x ∈ σ →
      ¬ IsPiDependent (faceOfRays η {ρ | ρ ≠ x}) := by
    intro x hx
    rw [linkMult_piIndep_faceOfRays_iff hηs hsalη _ hgen]
    rw [Fintype.linearIndependent_iff]
    intro g hg ρ
    set t : ToricRay η → ℝ := fun ρ' => if h : ρ' ≠ x then g ⟨ρ', h⟩ else 0 with htdef
    have htsum : (∑ ρ', t ρ' • (gen ρ').1) = 0 := by
      rw [linkMult_sum_eq_sum_subtype_of_support (t := t)
        (v := fun ρ' => (gen ρ').1) (A := {ρ | ρ ≠ x})
        (fun ρ' hρ' => dite_eq_right hρ')]
      rw [← hg]
      exact Finset.sum_congr rfl (fun ρ' _ => by
        simp only [htdef]
        congr 1
        exact dite_eq_left ρ'.2)
    obtain ⟨μ, hμ⟩ := ht0uniq t htsum
    have ht0x : t x = 0 := dite_eq_right (not_not_intro rfl)
    have hμ0 : μ = 0 := by
      have h1 := hμ x
      rw [ht0x] at h1
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h (ht0ne x hx)
    have h2 := hμ ρ.1
    rw [hμ0, zero_mul] at h2
    have h3 : t ρ.1 = g ρ := dite_eq_left ρ.2
    rw [h3] at h2
    exact h2
  constructor
  · intro hγmax
    obtain ⟨hγface, hγindep⟩ := hγmax.1
    have hγeq : γ = faceOfRays η {ρ : ToricRay η | gen ρ ∈ γ} :=
      linkMult_face_eq_faceOfRays hηs hsalη hγface hgen
    have hnotsub : ¬ (S0 ⊆ {ρ : ToricRay η | gen ρ ∈ γ}) := by
      have h := linkMult_not_subset_of_piIndep hσmem hηmem hηs hsalη hdσ hσ hface
        (hγeq.symm ▸ hγindep) hgen
      exact h
    obtain ⟨x, hxS, hxγ⟩ := Set.not_subset.1 hnotsub
    refine ⟨x, hxS, ?_⟩
    have hle : γ ≤ faceOfRays η {ρ | ρ ≠ x} := by
      rw [hγeq]
      refine linkMult_faceOfRays_mono (fun ρ hρ hρx => hxγ (hρx ▸ hρ))
    exact le_antisymm hle
      (hγmax.2 ⟨faceOfRays_isFaceOf hηs hsalη _, hindep_omit x hxS⟩ hle)
  · rintro ⟨x, hxS, rfl⟩
    refine ⟨⟨faceOfRays_isFaceOf hηs hsalη _, hindep_omit x hxS⟩, ?_⟩
    intro γ hγ hle
    obtain ⟨hγface, hγindep⟩ := hγ
    have hγeq : γ = faceOfRays η {ρ : ToricRay η | gen ρ ∈ γ} :=
      linkMult_face_eq_faceOfRays hηs hsalη hγface hgen
    have hnotsub : ¬ (S0 ⊆ {ρ : ToricRay η | gen ρ ∈ γ}) := by
      refine linkMult_not_subset_of_piIndep (A := {ρ : ToricRay η | gen ρ ∈ γ})
        hσmem hηmem hηs hsalη hdσ hσ hface ?_ hgen
      rw [← hγeq]
      exact hγindep
    have hsub : {ρ : ToricRay η | ρ ≠ x} ⊆ {ρ : ToricRay η | gen ρ ∈ γ} :=
      fun ρ hρ => hle (rayGen_mem_faceOfRays hρ hgen)
    have hBeq : {ρ : ToricRay η | gen ρ ∈ γ} = {ρ : ToricRay η | ρ ≠ x} := by
      apply le_antisymm _ hsub
      intro ρ hρ
      by_contra hρx
      have hxγ : gen x ∈ γ := by
        have hxx : ρ = x := not_not.mp hρx
        rw [← hxx]
        exact hρ
      exact hnotsub (fun ρ' hρ'S => by
        by_cases hρ'x : ρ' = x
        · subst hρ'x
          exact hxγ
        · exact hsub hρ'x)
    rw [hγeq, hBeq]

end HodgeAtoms
