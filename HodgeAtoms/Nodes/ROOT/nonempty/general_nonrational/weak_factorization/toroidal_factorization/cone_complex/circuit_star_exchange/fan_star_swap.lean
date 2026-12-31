module

public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.star_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization.ordering_step_refinement.star_side
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Two regular fans with the same star subdivision

Let `Φ`, `Φ'` be fans, `x j` finitely many vectors, and `A`, `A'` disjoint sets of indices. Suppose
that the cones of `Φ` not containing the cone of `A` are the cones of `Φ'` not containing the cone
of `A'`, and that every cone of `Φ` containing the cone of `A` is spanned by some `x j` and a cone
`a` such that all `x k`, `k ≠ j`, and `a` span a cone of `Φ'` for each `j` in `A`, and conversely.
Then the star subdivisions of `Φ` along the cone of `A` and of `Φ'` along the cone of `A'` agree
when their centers do. Star subdivision along a ray changes nothing.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] [Fintype ι]
  {i : N →+ V} {Φ Φ' : Fan i} {x : ι → V} {A A' : Set ι}

/-- A face of a cone of `Φ` containing the cone of `A`, which does not contain that cone, is a face
of a cone of `Φ'` containing the cone of `A'`. -/
theorem exists_isFaceOf_swap (hdisj : Disjoint A A')
    (hsplit : ∀ δ ∈ Φ.cones, PointedCone.hull ℝ (x '' A) ≤ δ →
      ∃ (I : Set ι) (a : PointedCone ℝ V), δ = PointedCone.hull ℝ (x '' I) ⊔ a ∧
        ∀ j ∈ A, PointedCone.hull ℝ (x '' {k | k ≠ j}) ⊔ a ∈ Φ'.cones)
    (hcompl : ∀ δ ∈ Φ.cones, ¬ PointedCone.hull ℝ (x '' A) ≤ δ → δ ∈ Φ'.cones)
    {δ F : PointedCone ℝ V} (hδ : δ ∈ Φ.cones) (hAδ : PointedCone.hull ℝ (x '' A) ≤ δ)
    (hF : F.IsFaceOf δ) (hAF : ¬ PointedCone.hull ℝ (x '' A) ≤ F) :
    ∃ δ' ∈ Φ'.cones, PointedCone.hull ℝ (x '' A') ≤ δ' ∧ F.IsFaceOf δ' := by
  classical
  obtain ⟨I, a, rfl, ha⟩ := hsplit δ hδ hAδ
  obtain ⟨j, hjA, hjF⟩ : ∃ j ∈ A, x j ∉ F := by
    by_contra h
    push Not at h
    refine hAF (Submodule.span_le.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj
  refine ⟨_, ha j hjA, ?_, ?_⟩
  · refine le_trans (Submodule.span_mono (Set.image_mono fun k hk => ?_)) le_sup_left
    rintro rfl
    exact Set.disjoint_left.1 hdisj hjA hk
  · refine Φ'.isFaceOf_of_le (ha j hjA) (hcompl F (Φ.mem_of_isFaceOf hδ hF) hAF) fun y hy => ?_
    obtain ⟨z, hz, p, hp, rfl⟩ := Submodule.mem_sup.1 (hF.le hy)
    obtain ⟨c, hcI, hc0, rfl⟩ := PointedCone.mem_hull_image_iff_sum.1 hz
    have hcj : c j = 0 := by
      by_contra hne
      have hjI : j ∈ I := by
        by_contra hjI
        exact hne (hcI j hjI)
      refine hjF (hF.mem_of_smul_add_mem
        (Submodule.mem_sup_left (Submodule.subset_span ⟨j, hjI, rfl⟩))
        (y := (∑ k ∈ Finset.univ.erase j, c k • x k) + p) ?_ ((hc0 j).lt_of_ne' hne) ?_)
      · refine add_mem (Submodule.mem_sup_left (Submodule.sum_mem _ fun k _ => ?_))
          (Submodule.mem_sup_right hp)
        by_cases hk : k ∈ I
        · exact PointedCone.smul_mem _ (hc0 k) (Submodule.subset_span ⟨k, hk, rfl⟩)
        · rw [hcI k hk, zero_smul]
          exact zero_mem _
      · rwa [← add_assoc, Finset.add_sum_erase _ (fun k => c k • x k) (Finset.mem_univ j)]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right hp)
    refine PointedCone.mem_hull_image_iff_sum.2 ⟨c, fun k hk => ?_, hc0, rfl⟩
    have hkj : k = j := by
      by_contra h
      exact hk h
    rw [hkj, hcj]

/-- One inclusion between the two star subdivisions. -/
private theorem star_cone_swap (hdisj : Disjoint A A') {p : V}
    (hsplit : ∀ δ ∈ Φ.cones, PointedCone.hull ℝ (x '' A) ≤ δ →
      ∃ (I : Set ι) (a : PointedCone ℝ V), δ = PointedCone.hull ℝ (x '' I) ⊔ a ∧
        ∀ j ∈ A, PointedCone.hull ℝ (x '' {k | k ≠ j}) ⊔ a ∈ Φ'.cones)
    (hcompl : ∀ δ ∈ Φ.cones, ¬ PointedCone.hull ℝ (x '' A) ≤ δ →
      δ ∈ Φ'.cones ∧ ¬ PointedCone.hull ℝ (x '' A') ≤ δ) {C : PointedCone ℝ V}
    (hC : (C ∈ Φ.cones ∧ ¬ PointedCone.hull ℝ (x '' A) ≤ C) ∨
      ∃ τ ∈ Φ.cones, PointedCone.hull ℝ (x '' A) ≤ τ ∧ ∃ γ : PointedCone ℝ V, γ.IsFaceOf τ ∧
        ¬ PointedCone.hull ℝ (x '' A) ≤ γ ∧ C = γ ⊔ PointedCone.hull ℝ {p}) :
    (C ∈ Φ'.cones ∧ ¬ PointedCone.hull ℝ (x '' A') ≤ C) ∨
      ∃ τ ∈ Φ'.cones, PointedCone.hull ℝ (x '' A') ≤ τ ∧ ∃ γ : PointedCone ℝ V, γ.IsFaceOf τ ∧
        ¬ PointedCone.hull ℝ (x '' A') ≤ γ ∧ C = γ ⊔ PointedCone.hull ℝ {p} := by
  rcases hC with ⟨h, h'⟩ | ⟨τ, hτ, hAτ, γ, hγ, hAγ, rfl⟩
  · exact .inl (hcompl C h h')
  · obtain ⟨τ', hτ', hA', hγ'⟩ := exists_isFaceOf_swap hdisj hsplit
      (fun δ h h' => (hcompl δ h h').1) hτ hAτ hγ hAγ
    exact .inr ⟨τ', hτ', hA', γ, hγ', (hcompl γ (Φ.mem_of_isFaceOf hτ hγ) hAγ).2, rfl⟩

/-- Two regular fans related by an exchange of the cones containing the cone of `A` by the cones
containing the cone of `A'` have the same star subdivision along these cones, provided the sums of
the primitive generators of the two cones agree. -/
theorem starSubdivisionAlong_eq_of_swap (hΦ : Φ.IsRegular) (hΦ' : Φ'.IsRegular)
    (hdisj : Disjoint A A')
    (hsplit : ∀ δ ∈ Φ.cones, PointedCone.hull ℝ (x '' A) ≤ δ →
      ∃ (I : Set ι) (a : PointedCone ℝ V), δ = PointedCone.hull ℝ (x '' I) ⊔ a ∧
        ∀ j ∈ A, PointedCone.hull ℝ (x '' {k | k ≠ j}) ⊔ a ∈ Φ'.cones)
    (hsplit' : ∀ δ ∈ Φ'.cones, PointedCone.hull ℝ (x '' A') ≤ δ →
      ∃ (I : Set ι) (a : PointedCone ℝ V), δ = PointedCone.hull ℝ (x '' I) ⊔ a ∧
        ∀ j ∈ A', PointedCone.hull ℝ (x '' {k | k ≠ j}) ⊔ a ∈ Φ.cones)
    (hcompl : ∀ δ, (δ ∈ Φ.cones ∧ ¬ PointedCone.hull ℝ (x '' A) ≤ δ) ↔
      (δ ∈ Φ'.cones ∧ ¬ PointedCone.hull ℝ (x '' A') ≤ δ))
    {σ σ' : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ' : σ' ∈ Φ'.cones)
    (hσA : σ = PointedCone.hull ℝ (x '' A)) (hσA' : σ' = PointedCone.hull ℝ (x '' A'))
    {w w' : N}
    (hw : w = ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ).fg,
      primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ)
    (hw' : w' = ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ') (Φ'.isToricCone hσ').fg,
      primitiveGenerator Φ'.lattice (Φ'.isToricCone hσ') ρ) (hww' : i w = i w') :
    Φ.starSubdivisionAlong hΦ hσ = Φ'.starSubdivisionAlong hΦ' hσ' := by
  subst hσA hσA'
  refine Fan.ext (Set.ext fun C => ?_)
  rw [mem_starSubdivisionAlong_iff hΦ hσ hw, mem_starSubdivisionAlong_iff hΦ' hσ' hw', hww']
  exact ⟨star_cone_swap hdisj hsplit fun δ h h' => (hcompl δ).1 ⟨h, h'⟩,
    star_cone_swap hdisj.symm hsplit' fun δ h h' => (hcompl δ).2 ⟨h, h'⟩⟩

omit [Fintype ι] in
/-- Star subdivision of a regular fan along a ray does not change the fan. -/
theorem starSubdivisionAlong_ray (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    {w : N}
    (hw : w = ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ).fg,
      primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ)
    (hσw : σ = PointedCone.hull ℝ {i w}) (hw0 : i w ≠ 0) :
    Φ.starSubdivisionAlong hΦ hσ = Φ := by
  classical
  have hsimp : ∀ κ ∈ Φ.cones, κ.IsSimplicial := fun κ hκ =>
    (Fan.isRegular_iff.1 hΦ κ hκ).isSimplicial Φ.lattice
  refine Fan.ext (Set.ext fun C => ?_)
  rw [mem_starSubdivisionAlong_iff hΦ hσ hw, ← hσw]
  constructor
  · rintro (⟨h, -⟩ | ⟨τ, hτ, hστ, γ, hγ, -, rfl⟩)
    · exact h
    · refine Φ.mem_of_isFaceOf hτ ?_
      have hfσ : σ.IsFaceOf τ := Φ.isFaceOf_of_le hτ hσ hστ
      obtain ⟨S, hS, hSli, hSτ⟩ := hsimp τ hτ
      have := hS.fintype
      have hli : LinearIndependent ℝ ((↑) : S → V) := hSli.linearIndependent
      have hτS : τ = PointedCone.hull ℝ (Set.range ((↑) : S → V)) := by
        rw [Subtype.range_coe, hSτ]
      have h1 := PointedCone.Face.eq_hull_image (⟨γ, hγ⟩ : τ.Face) hτS
      have h2 := PointedCone.Face.eq_hull_image (⟨σ, hfσ⟩ : τ.Face) hτS
      change γ = _ at h1
      change σ = _ at h2
      have h3 : γ ⊔ σ = PointedCone.hull ℝ (((↑) : S → V) ''
          ({j | (j : V) ∈ γ} ∪ {j | (j : V) ∈ σ})) := by
        rw [Set.image_union]
        refine Eq.trans ?_ (Submodule.span_union _ _).symm
        exact congrArg₂ (· ⊔ ·) h1 h2
      rw [h3]
      exact PointedCone.isFaceOf_hull_image hli hτS _
  · intro hC
    by_cases hσC : σ ≤ C
    · right
      have hli : LinearIndependent ℝ (fun _ : Unit => i w) := by
        rw [linearIndependent_unique_iff]
        exact hw0
      obtain ⟨a, ha, haσ, -, hCa⟩ := exists_link_decomposition (Φ := Φ) (Γ := C) (κ := C) (s := σ)
        (gen := fun _ : Unit => i w) hC (hsimp C hC) hli (by rw [Set.range_const]; exact hσw)
        (Φ.isFaceOf_of_le hC hσ hσC) (PointedCone.IsFaceOf.refl C)
      have haC : a ≤ C := by
        rw [hCa]
        exact le_sup_right
      refine ⟨C, hC, hσC, a, Φ.isFaceOf_of_le hC ha haC, fun h => hw0 ?_, ?_⟩
      · have h4 : i w ∈ a ⊓ σ := by
          refine ⟨h ?_, ?_⟩ <;>
          · rw [hσw]
            exact Submodule.subset_span rfl
        rw [haσ] at h4
        exact (Submodule.mem_bot _).1 h4
      · rw [inf_eq_right.2 hσC] at hCa
        rw [sup_comm]
        exact hCa
    · exact .inl ⟨hC, hσC⟩

end HodgeAtoms
