module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cell_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.omitted_face_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.profile_of_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.pi_multiplicity_eq_one_iff
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# The relation of a circuit of a π-nonsingular cobordism

The rays of a circuit of a π-nonsingular cobordism are spanned by vectors over primitive lattice
vectors `v 0, …, v (k - 1)` with `v 0 + ⋯ + v (l - 1) = v l + ⋯ + v (k - 1)`, where `0 < l < k`: the
faces omitting one ray have multiplicity one, and these multiplicities are proportional to the
absolute values of the coefficients of the relation.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- A finite type can be numbered so that the elements with a given property come first. -/
theorem exists_fin_equiv_lt_iff {ι : Type*} [Fintype ι] (p : ι → Prop) (h : ∃ a, p a)
    (h' : ∃ a, ¬ p a) :
    ∃ (k l : ℕ) (e : Fin k ≃ ι), 0 < l ∧ l < k ∧ ∀ j, j.val < l ↔ p (e j) := by
  classical
  let e₁ := (Fintype.equivFin {a // p a}).symm
  let e₂ := (Fintype.equivFin {a // ¬ p a}).symm
  refine ⟨Fintype.card {a // p a} + Fintype.card {a // ¬ p a}, Fintype.card {a // p a},
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p)), ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h
    exact Fintype.card_pos_iff.2 ⟨⟨a, ha⟩⟩
  · obtain ⟨a, ha⟩ := h'
    exact Nat.lt_add_of_pos_right (Fintype.card_pos_iff.2 ⟨⟨a, ha⟩⟩)
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.val_castAdd, j.isLt, true_iff, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
      exact (e₁ j).2
    · simp only [Fin.val_natAdd, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.sumCompl_apply_inr]
      exact iff_of_false (by omega) (e₂ j).2

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism} {c : K.Cell}
  {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}

/-- The rays of a circuit are spanned by independent vectors over primitive lattice vectors, which
satisfy a relation with coefficients `1` and `-1` and positive height. -/
theorem exists_sign_relation (hB : B.IsPiNonsingular) (hσ : B.IsCircuit c σ)
    [Fintype (ToricRay σ)] :
    ∃ (v : ToricRay σ → (K.rays c → ℤ)) (w r : ToricRay σ → ℝ),
      (∀ ρ, TauCeti.IsPrimitive (v ρ) ∧ (K.cellLattice c (v ρ), w ρ) ∈ ρ.toPointedCone) ∧
      LinearIndependent ℝ (fun ρ => (K.cellLattice c (v ρ), w ρ)) ∧
      σ = PointedCone.hull ℝ (Set.range fun ρ => (K.cellLattice c (v ρ), w ρ)) ∧
      (∀ ρ, r ρ = 1 ∨ r ρ = -1) ∧ ∑ ρ, r ρ • K.cellLattice c (v ρ) = 0 ∧ 0 < ∑ ρ, r ρ * w ρ := by
  classical
  obtain ⟨⟨hmem, hdep⟩, hmin⟩ := isCircuit_iff.1 hσ
  have hs := B.isSimplicial c σ hmem
  have ht := (B.fan c).isToricCone hmem
  have hi : IsIntegralLattice (K.cellLattice c) := by
    have : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
    exact isIntegralLattice_of_basis (Pi.basisFun ℤ (K.rays c)) (Pi.basisFun ℝ (K.rays c))
      (fun j => by ext r; simp [Pi.single_apply, apply_ite])
  choose gen hgen using fun ρ : ToricRay σ => exists_mem_toricRay_ne_zero ρ
  obtain ⟨n, β, hn, hβ, hnβ⟩ := exists_primitive_of_generators hmem
    (linearIndependent_rayGen_of_isSimplicial hs ht.salient hgen)
    (hull_range_rayGen_of_isSimplicial hs ht.salient hgen)
  set g : ToricRay σ → (K.rays c → ℝ) × ℝ := fun ρ => (K.cellLattice c (n ρ), β ρ * (gen ρ).2)
    with hg_def
  have hgβ : ∀ ρ, g ρ = β ρ • gen ρ := fun ρ => Prod.ext (hnβ ρ) rfl
  have hg : ∀ ρ, g ρ ∈ ρ.toPointedCone ∧ g ρ ≠ 0 := fun ρ => by
    rw [hgβ]
    exact ⟨PointedCone.smul_mem _ (hβ ρ).le (hgen ρ).1, smul_ne_zero (hβ ρ).ne' (hgen ρ).2⟩
  have hli := linearIndependent_rayGen_of_isSimplicial hs ht.salient hg
  have hσg := hull_range_rayGen_of_isSimplicial hs ht.salient hg
  have hone : ∀ ρ : ToricRay σ, (0 : ℝ) < 1 := fun _ => one_pos
  have hgn : ∀ ρ, K.cellLattice c (n ρ) = (1 : ℝ) • (g ρ).1 := fun ρ => (one_smul ℝ _).symm
  obtain ⟨t, ht0, -, htsum⟩ := exists_relation_of_isPiDependent_hull hli (y := g) (α := fun _ => 1)
    hone (fun ρ => (one_smul ℝ _).symm) (S := Set.univ)
    (by rw [Set.image_univ, ← hσg]; exact hdep)
  have hr : ∑ ρ, t ρ • K.cellLattice c (n ρ) = 0 := htsum
  -- every coefficient is nonzero, by minimality of the circuit
  have hface : ∀ S : Set (ToricRay σ), (PointedCone.hull ℝ (g '' S)).IsFaceOf σ := fun S =>
    PointedCone.isFaceOf_hull_image hli hσg S
  have htne : ∀ ρ, t ρ ≠ 0 := by
    intro j hj
    have hd := isPiDependent_omit_of_relation hli hone hgn hr ht0 (S := {ρ | ρ ≠ j})
      (fun ρ hρ h => hρ (h ▸ hj))
    have hle := hmin ⟨(B.fan c).mem_of_isFaceOf hmem (hface _), hd⟩ (hface _).le
    have hgj : g j ∈ PointedCone.hull ℝ (g '' {ρ | ρ ≠ j}) := hle (j.val.isFaceOf.le (hg j).1)
    have h0 := coord_eq_zero_of_mem_hull_image hli _ hgj (ξ := Pi.single j 1)
      (by simp [Pi.single_apply]) j (fun h => h rfl)
    simp at h0
  -- all absolute values of coefficients agree
  obtain ⟨C, hC, hCt⟩ := exists_piMultiplicity_omit_eq hi hli hn hone hgn hr ht0
  have habs : ∀ ρ, C * |t ρ| = 1 := by
    intro ρ
    have hd := not_isPiDependent_omit_of_relation hli hone hgn hr (htne ρ)
    have hm := (B.fan c).mem_of_isFaceOf hmem (hface {k | k ≠ ρ})
    rw [← hCt ρ, (piMultiplicity_eq_one_iff B c hm hd).2 (isPiNonsingular_iff.1 hB c _ hm hd)]
    norm_num
  have hheight : ∑ ρ, t ρ * (g ρ).2 ≠ 0 := by
    simpa using height_ne_zero_of_relation hli hone hgn hr ht0
  obtain ⟨s, hs1, hspos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * ∑ ρ, t ρ * (g ρ).2 := by
    rcases hheight.lt_or_gt with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  refine ⟨n, fun ρ => β ρ * (gen ρ).2, fun ρ => s * C * t ρ, fun ρ => ⟨hn ρ, (hg ρ).1⟩, hli, hσg,
    fun ρ => ?_, ?_, ?_⟩
  · have h1 : |s * C * t ρ| = 1 := by
      have hs2 : |s| = 1 := by rcases hs1 with rfl | rfl <;> simp
      rw [abs_mul, abs_mul, hs2, abs_of_pos hC, one_mul, habs]
    rcases abs_choice (s * C * t ρ) with h | h
    · exact .inl (h.symm.trans h1)
    · exact .inr (neg_eq_iff_eq_neg.1 (h.symm.trans h1))
  · have : ∑ ρ, (s * C * t ρ) • K.cellLattice c (n ρ) =
        (s * C) • ∑ ρ, t ρ • K.cellLattice c (n ρ) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun ρ _ => mul_smul _ _ _
    rw [this, hr, smul_zero]
  · have : ∑ ρ, s * C * t ρ * (β ρ * (gen ρ).2) = C * (s * ∑ ρ, t ρ * (g ρ).2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => by rw [hg_def]; ring
    rw [this]
    exact mul_pos hC hspos

/-- The relation of a circuit of a π-nonsingular cobordism, with the positive terms first. -/
theorem exists_unit_relation (hB : B.IsPiNonsingular) (hσ : B.IsCircuit c σ) :
    ∃ (k l : ℕ) (ρ : Fin k ≃ ToricRay σ) (v : Fin k → (K.rays c → ℤ)) (w : Fin k → ℝ),
      0 < l ∧ l < k ∧
      (∀ i, TauCeti.IsPrimitive (v i) ∧ (K.cellLattice c (v i), w i) ∈ (ρ i).toPointedCone) ∧
      LinearIndependent ℝ (fun i => (K.cellLattice c (v i), w i)) ∧
      σ = PointedCone.hull ℝ (Set.range fun i => (K.cellLattice c (v i), w i)) ∧
      (∑ i : Fin k, (if i.val < l then (1 : ℝ) else -1) • K.cellLattice c (v i)) = 0 ∧
      0 < ∑ i : Fin k, (if i.val < l then (1 : ℝ) else -1) * w i := by
  classical
  have hmem := (isCircuit_iff.1 hσ).1.1
  have := ToricRay.finite_of_fg ((B.fan c).isToricCone hmem).fg
  let := Fintype.ofFinite (ToricRay σ)
  obtain ⟨v, w, r, hv, hli, hσg, hr1, hr, hh⟩ := exists_sign_relation hB hσ
  -- a relation with nonnegative vectors has coefficients of both signs
  have hpos : ∀ ρ, 0 ≤ K.cellLattice c (v ρ) := fun ρ =>
    gen_nonneg_aux B c _ hmem _ (ρ.val.isFaceOf.le (hv ρ).2)
  have hne : ∀ ε : ℝ, (∀ ρ, r ρ = ε) → ε = 0 ∨ IsEmpty (ToricRay σ) := by
    intro ε hε
    by_cases h0 : ε = 0
    · exact .inl h0
    refine .inr ⟨fun ρ => (hv ρ).1.ne_zero ?_⟩
    have h1 : ∑ ρ, K.cellLattice c (v ρ) = 0 := by
      have h2 : ε • ∑ ρ, K.cellLattice c (v ρ) = 0 := by
        rw [Finset.smul_sum, ← hr]
        exact Finset.sum_congr rfl fun ρ _ => by rw [hε ρ]
      exact (smul_eq_zero.1 h2).resolve_left h0
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun ρ _ => hpos ρ).1 h1 ρ (Finset.mem_univ ρ)
    funext q
    have h4 := congrFun h3 q
    exact Int.cast_eq_zero.1 h4
  have hnonempty : Nonempty (ToricRay σ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hh
  have hex : ∃ ρ, r ρ = 1 := by
    by_contra h
    push Not at h
    rcases hne (-1) (fun ρ => (hr1 ρ).resolve_left (h ρ)) with h | h
    · norm_num at h
    · exact not_isEmpty_of_nonempty _ h
  have hex' : ∃ ρ, ¬ r ρ = 1 := by
    by_contra h
    push Not at h
    rcases hne 1 h with h | h
    · norm_num at h
    · exact not_isEmpty_of_nonempty _ h
  obtain ⟨k, l, e, hl, hlk, he⟩ := exists_fin_equiv_lt_iff (fun ρ => r ρ = 1) hex hex'
  have hre : ∀ i, (if i.val < l then (1 : ℝ) else -1) = r (e i) := by
    intro i
    by_cases hi : i.val < l
    · rw [ite_eq_left hi, (he i).1 hi]
    · rw [ite_eq_right hi, (hr1 (e i)).resolve_left fun h => hi ((he i).2 h)]
  refine ⟨k, l, e, fun i => v (e i), fun i => w (e i), hl, hlk, fun i => hv (e i),
    hli.comp e e.injective, ?_, ?_, ?_⟩
  · refine hσg.trans (congrArg _ ?_)
    exact (e.surjective.range_comp fun ρ => (K.cellLattice c (v ρ), w ρ)).symm
  · simp only [hre]
    exact (e.sum_comp fun ρ => r ρ • K.cellLattice c (v ρ)).trans hr
  · simp only [hre]
    exact hh.trans_eq (e.sum_comp fun ρ => r ρ * w ρ).symm

end ConeComplex.Cobordism

end HodgeAtoms
