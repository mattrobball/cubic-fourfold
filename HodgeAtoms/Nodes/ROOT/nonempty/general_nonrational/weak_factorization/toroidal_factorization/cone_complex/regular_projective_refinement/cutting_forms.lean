module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import TauCeti.Geometry.Toric.Algebraic.Cone.RationalDuality

/-!
# Linear forms cutting out a subdivision

The cones of a subdivision of a regular cone complex are cut out by finitely many integral linear
forms, each defined on all cells compatibly with the faces. A finitely generated cone on which all
these forms have constant sign lies in a cone of the subdivision.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- There are finitely many integral linear forms, compatible with the faces, such that every
finitely generated cone in an orthant on which each of them has constant sign lies in a cone of the
given subdivision. -/
theorem ConeComplex.Subdivision.exists_cutting_forms {K : ConeComplex.{u}} (Δ : K.Subdivision) :
    ∃ S : Set (∀ c : K.Cell, (K.rays c → ℤ) →+ ℤ), S.Finite ∧
      (∀ L ∈ S, ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c → ∀ a,
        L c (ConeComplex.faceExtendInt h a) = L d a) ∧
      ∀ c (C : PointedCone ℝ (K.rays c → ℝ)), C.FG →
        C ≤ PointedCone.positive ℝ (K.rays c → ℝ) →
        (∀ L ∈ S, (∀ v ∈ C, 0 ≤ (Δ.fan c).lattice.realCharacter (L c) v) ∨
          ∀ v ∈ C, (Δ.fan c).lattice.realCharacter (L c) v ≤ 0) →
        ∃ σ ∈ (Δ.fan c).cones, C ≤ σ := by
  classical
  have hcell : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  -- restriction and extension by zero between arbitrary cells
  let R : ∀ e c : K.Cell, (K.rays c → ℤ) →+ (K.rays e → ℤ) := fun e c =>
    { toFun := fun x r => if hr : r.1 ∈ K.rays c then x ⟨r.1, hr⟩ else 0
      map_zero' := by
        funext r
        by_cases hr : r.1 ∈ K.rays c <;> simp [hr]
      map_add' := fun x y => by
        funext r
        by_cases hr : r.1 ∈ K.rays c <;> simp [hr] }
  have hR : ∀ e c x r, R e c x r = if hr : r.1 ∈ K.rays c then x ⟨r.1, hr⟩ else 0 :=
    fun _ _ _ _ => rfl
  have hRR : ∀ (e c d : K.Cell) (h : K.rays d ⊆ K.rays c) (a : K.rays d → ℤ),
      R e c (ConeComplex.faceExtendInt h a) = R e d a := by
    intro e c d h a
    funext r
    rw [hR, hR]
    by_cases hd : r.1 ∈ K.rays d
    · rw [dite_eq_left (h hd), dite_eq_left hd, ConeComplex.faceExtendInt_apply]
      exact dite_eq_left hd
    · rw [dite_eq_right hd]
      by_cases hc : r.1 ∈ K.rays c
      · rw [dite_eq_left hc, ConeComplex.faceExtendInt_apply]
        exact dite_eq_right hd
      · exact dite_eq_right hc
  have hRc : ∀ c x, R c c x = x := fun c x => by
    funext r
    rw [hR]
    exact dite_eq_left r.2
  have hcut : ∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)),
      ∃ s : Finset ((K.rays c → ℤ) →+ ℤ), σ ∈ (Δ.fan c).cones →
        ∀ v, v ∈ σ ↔ ∀ m ∈ s, 0 ≤ (Δ.fan c).lattice.realCharacter m v := by
    intro c σ
    by_cases hσ : σ ∈ (Δ.fan c).cones
    · obtain ⟨s, hs⟩ := (Δ.fan c).lattice.isLatticeRational_iff_exists_dual_image.1
        ((Δ.fan c).isToricCone hσ).rational
      refine ⟨s, fun _ v => ?_⟩
      rw [hs, PointedCone.mem_dual]
      constructor
      · intro h m hm
        exact h (Set.mem_image_of_mem _ hm)
      · rintro h _ ⟨m, hm, rfl⟩
        exact h m hm
    · exact ⟨∅, fun h => absurd h hσ⟩
  choose s hs using hcut
  refine ⟨⋃ e : K.Cell, ⋃ σ ∈ (Δ.fan e).cones,
      (fun (m : (K.rays e → ℤ) →+ ℤ) c => m.comp (R e c)) '' (s e σ : Set _),
    Set.finite_iUnion fun e => (Δ.fan e).finite_cones.biUnion fun σ _ =>
      (s e σ).finite_toSet.image _, ?_, ?_⟩
  · intro L hL c d h _ a
    obtain ⟨e, hL⟩ := Set.mem_iUnion.1 hL
    obtain ⟨σ, -, m, -, rfl⟩ := Set.mem_iUnion₂.1 hL
    exact congrArg m (hRR e c d h a)
  · rintro c C ⟨t, rfl⟩ hCpos hsign
    have hgen : ∀ x ∈ t, x ∈ Submodule.span {r : ℝ // 0 ≤ r} (t : Set (K.rays c → ℝ)) :=
      fun x hx => Submodule.subset_span hx
    have hx : ∑ x ∈ t, x ∈ Submodule.span {r : ℝ // 0 ≤ r} (t : Set (K.rays c → ℝ)) :=
      Submodule.sum_mem _ hgen
    have hx' : ∑ x ∈ t, x ∈ (Δ.fan c).support := by
      rw [Δ.support_eq c]
      exact hCpos hx
    obtain ⟨σ, hσ, hxσ⟩ := (Δ.fan c).mem_support.1 hx'
    refine ⟨σ, hσ, Submodule.span_le.2 fun y hy => (hs c σ hσ y).2 fun m hm => ?_⟩
    have h1 := (hs c σ hσ _).1 hxσ m hm
    have hmem : (fun c' => m.comp (R c c')) ∈ ⋃ e : K.Cell, ⋃ σ ∈ (Δ.fan e).cones,
        (fun (m : (K.rays e → ℤ) →+ ℤ) c => m.comp (R e c)) '' (s e σ : Set _) :=
      Set.mem_iUnion.2 ⟨c, Set.mem_iUnion₂.2 ⟨σ, hσ, m, hm, rfl⟩⟩
    have h2 : m.comp (R c c) = m := AddMonoidHom.ext fun x => congrArg m (hRc c x)
    rcases hsign _ hmem with h3 | h3
    · have h4 := h3 y (hgen y hy)
      rwa [h2] at h4
    · have h4 : ∀ x ∈ t, (Δ.fan c).lattice.realCharacter m x ≤ 0 := fun x hx => by
        have h5 := h3 x (hgen x hx)
        rwa [h2] at h5
      rw [map_sum] at h1
      have h6 := (Finset.sum_eq_zero_iff_of_nonpos h4).1
        (le_antisymm (Finset.sum_nonpos h4) h1) y hy
      exact h6.ge

end HodgeAtoms
