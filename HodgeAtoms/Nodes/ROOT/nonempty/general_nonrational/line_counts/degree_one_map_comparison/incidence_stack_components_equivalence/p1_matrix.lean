module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))

/-- A linear automorphism of the projective line over a field induced by an invertible
`2 × 2` matrix. -/
theorem p1MatrixIso {K : Type} [Field K]
    (m00 m01 m10 m11 : K) (hdet : m00 * m11 - m01 * m10 ≠ 0) :
    ∃ e : P1 K ≅ P1 K,
      e.hom ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) =
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) ∧
      ∀ (B : Type) [CommRing B] [Algebra K B] (v : Fin 2 → B)
        (hv : Ideal.span (Set.range v) = ⊤)
        (hw : Ideal.span (Set.range fun k =>
          if k = 0 then algebraMap K B m00 * v 0 + algebraMap K B m01 * v 1
          else algebraMap K B m10 * v 0 + algebraMap K B m11 * v 1) = ⊤),
        projectiveCoordinatePoint (R := K) v hv ≫ e.hom =
          projectiveCoordinatePoint (R := K)
            (fun k => if k = 0 then
              algebraMap K B m00 * v 0 + algebraMap K B m01 * v 1
              else algebraMap K B m10 * v 0 + algebraMap K B m11 * v 1) hw := by
  classical
  let d : K := m00 * m11 - m01 * m10
  have hd : d ≠ 0 := hdet
  let n00 : K := m11 / d
  let n01 : K := -(m01 / d)
  let n10 : K := -(m10 / d)
  let n11 : K := m00 / d
  have hdetN : n00 * n11 - n01 * n10 ≠ 0 := by
    have hmul : d * (n00 * n11 - n01 * n10) = 1 := by
      dsimp only [n00, n01, n10, n11, d]
      field_simp [hdet] <;> ring_nf
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  have hnm00 : m00 * n00 + m10 * n01 = 1 := by
    dsimp only [n00, n01, n10, n11, d]
    field_simp [hdet] <;> ring_nf
  have hnm01 : m01 * n00 + m11 * n01 = 0 := by
    dsimp only [n00, n01, n10, n11, d]
    field_simp [hdet] <;> ring_nf
  have hnm10 : m00 * n10 + m10 * n11 = 0 := by
    dsimp only [n00, n01, n10, n11, d]
    field_simp [hdet] <;> ring_nf
  have hnm11 : m01 * n10 + m11 * n11 = 1 := by
    dsimp only [n00, n01, n10, n11, d]
    field_simp [hdet] <;> ring_nf
  have hmn00 : n00 * m00 + n10 * m01 = 1 := by
    have hdet' : m11 * m00 - m01 * m10 ≠ 0 := by
      simpa [mul_comm m00 m11] using hdet
    dsimp only [n00, n10, d]
    field_simp [hdet, hdet'] <;> ring_nf
  have hmn01 : n01 * m00 + n11 * m01 = 0 := by
    dsimp only [n00, n01, n10, n11, d]
    field_simp [hdet] <;> ring_nf
  have hmn10 : n00 * m10 + n10 * m11 = 0 := by
    dsimp only [n00, n01, n10, n11, d]
    field_simp [hdet] <;> ring_nf
  have hmn11 : n01 * m10 + n11 * m11 = 1 := by
    dsimp only [n00, n01, n10, n11, d]
    field_simp [hdet] <;> ring_nf
  let a : Fin 2 → K := ![m00, m10]
  let b : Fin 2 → K := ![m01, m11]
  let aN : Fin 2 → K := ![n00, n10]
  let bN : Fin 2 → K := ![n01, n11]
  have span_cols : ∀ (p00 p01 p10 p11 : K),
      p00 * p11 - p01 * p10 ≠ 0 →
      Ideal.span (Set.range fun k : Fin 2 =>
        algebraMap K (Polynomial K) (if k = 0 then p00 else p10) +
        Polynomial.X * algebraMap K (Polynomial K) (if k = 0 then p01 else p11)) = ⊤ ∧
      Ideal.span (Set.range fun k : Fin 2 =>
        algebraMap K (Polynomial K) (if k = 0 then p01 else p11) +
        Polynomial.X * algebraMap K (Polynomial K) (if k = 0 then p00 else p10)) = ⊤ := by
    intro p00 p01 p10 p11 hp
    constructor
    · let I : Ideal (Polynomial K) := Ideal.span (Set.range fun k : Fin 2 =>
        algebraMap K (Polynomial K) (if k = 0 then p00 else p10) +
        Polynomial.X * algebraMap K (Polynomial K) (if k = 0 then p01 else p11))
      have hcomb : algebraMap K (Polynomial K) (p00 * p11 - p01 * p10) =
          algebraMap K (Polynomial K) p11 *
              (algebraMap K (Polynomial K) p00 +
                Polynomial.X * algebraMap K (Polynomial K) p01) -
            algebraMap K (Polynomial K) p01 *
              (algebraMap K (Polynomial K) p10 +
                Polynomial.X * algebraMap K (Polynomial K) p11) := by
        simp only [map_sub, map_mul]
        ring
      have hmem : algebraMap K (Polynomial K) (p00 * p11 - p01 * p10) ∈ I := by
        rw [hcomb]
        apply Ideal.sub_mem
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, by simp [I]⟩)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, by simp [I]⟩)
      have hunit : IsUnit (algebraMap K (Polynomial K) (p00 * p11 - p01 * p10)) :=
        (isUnit_iff_ne_zero.mpr hp).map (algebraMap K (Polynomial K)).toMonoidHom
      exact Ideal.eq_top_of_isUnit_mem I hmem hunit
    · let I : Ideal (Polynomial K) := Ideal.span (Set.range fun k : Fin 2 =>
        algebraMap K (Polynomial K) (if k = 0 then p01 else p11) +
        Polynomial.X * algebraMap K (Polynomial K) (if k = 0 then p00 else p10))
      have hcomb : algebraMap K (Polynomial K) (p00 * p11 - p01 * p10) =
          algebraMap K (Polynomial K) p00 *
              (algebraMap K (Polynomial K) p11 +
                Polynomial.X * algebraMap K (Polynomial K) p10) -
            algebraMap K (Polynomial K) p10 *
              (algebraMap K (Polynomial K) p01 +
                Polynomial.X * algebraMap K (Polynomial K) p00) := by
        simp only [map_sub, map_mul]
        ring
      have hmem : algebraMap K (Polynomial K) (p00 * p11 - p01 * p10) ∈ I := by
        rw [hcomb]
        apply Ideal.sub_mem
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, by simp [I]⟩)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, by simp [I]⟩)
      have hunit : IsUnit (algebraMap K (Polynomial K) (p00 * p11 - p01 * p10)) :=
        (isUnit_iff_ne_zero.mpr hp).map (algebraMap K (Polynomial K)).toMonoidHom
      exact Ideal.eq_top_of_isUnit_mem I hmem hunit
  have hspanM := span_cols m00 m01 m10 m11 hdet
  have hspanN := span_cols n00 n01 n10 n11 hdetN
  have hrangeM0 : (Set.range fun k : Fin 2 =>
      algebraMap K (Polynomial K) (a k) +
        Polynomial.X * algebraMap K (Polynomial K) (b k)) =
      (Set.range fun k : Fin 2 =>
        algebraMap K (Polynomial K) (if k = 0 then m00 else m10) +
        Polynomial.X * algebraMap K (Polynomial K) (if k = 0 then m01 else m11)) := by
    congr 1
    funext k
    fin_cases k <;> simp [a, b]
  have hrangeM1 : (Set.range fun k : Fin 2 =>
      algebraMap K (Polynomial K) (b k) +
        Polynomial.X * algebraMap K (Polynomial K) (a k)) =
      (Set.range fun k : Fin 2 =>
        algebraMap K (Polynomial K) (if k = 0 then m01 else m11) +
        Polynomial.X * algebraMap K (Polynomial K) (if k = 0 then m00 else m10)) := by
    congr 1
    funext k
    fin_cases k <;> simp [a, b]
  have hrangeN0 : (Set.range fun k : Fin 2 =>
      algebraMap K (Polynomial K) (aN k) +
        Polynomial.X * algebraMap K (Polynomial K) (bN k)) =
      (Set.range fun k : Fin 2 =>
        algebraMap K (Polynomial K) (if k = 0 then n00 else n10) +
        Polynomial.X * algebraMap K (Polynomial K) (if k = 0 then n01 else n11)) := by
    congr 1
    funext k
    fin_cases k <;> simp [aN, bN]
  have hrangeN1 : (Set.range fun k : Fin 2 =>
      algebraMap K (Polynomial K) (bN k) +
        Polynomial.X * algebraMap K (Polynomial K) (aN k)) =
      (Set.range fun k : Fin 2 =>
        algebraMap K (Polynomial K) (if k = 0 then n01 else n11) +
        Polynomial.X * algebraMap K (Polynomial K) (if k = 0 then n00 else n10)) := by
    congr 1
    funext k
    fin_cases k <;> simp [aN, bN]
  have hspanM0 : Ideal.span (Set.range fun k =>
      algebraMap K (Polynomial K) (a k) +
        Polynomial.X * algebraMap K (Polynomial K) (b k)) = ⊤ := by
    rw [hrangeM0]
    exact hspanM.1
  have hspanM1 : Ideal.span (Set.range fun k =>
      algebraMap K (Polynomial K) (b k) +
        Polynomial.X * algebraMap K (Polynomial K) (a k)) = ⊤ := by
    rw [hrangeM1]
    exact hspanM.2
  have hspanN0 : Ideal.span (Set.range fun k =>
      algebraMap K (Polynomial K) (aN k) +
        Polynomial.X * algebraMap K (Polynomial K) (bN k)) = ⊤ := by
    rw [hrangeN0]
    exact hspanN.1
  have hspanN1 : Ideal.span (Set.range fun k =>
      algebraMap K (Polynomial K) (bN k) +
        Polynomial.X * algebraMap K (Polynomial K) (aN k)) = ⊤ := by
    rw [hrangeN1]
    exact hspanN.2
  obtain ⟨fM, hfM⟩ :=
    lineMap_exists (R := K) (A := K) (ι := Fin 2) a b hspanM0 hspanM1
  obtain ⟨fN, hfN⟩ :=
    lineMap_exists (R := K) (A := K) (ι := Fin 2) aN bN hspanN0 hspanN1
  let mOn : (Fin 2 → Polynomial K) → (Fin 2 → Polynomial K) := fun v k =>
    v 0 * algebraMap K (Polynomial K) (a k) +
      v 1 * algebraMap K (Polynomial K) (b k)
  let nOn : (Fin 2 → Polynomial K) → (Fin 2 → Polynomial K) := fun v k =>
    v 0 * algebraMap K (Polynomial K) (aN k) +
      v 1 * algebraMap K (Polynomial K) (bN k)
  have map_coeff : ∀ (u v : K),
      algebraMap K (Polynomial K) u * algebraMap K (Polynomial K) v =
        algebraMap K (Polynomial K) (u * v) := fun u v => by rw [map_mul]
  have hmap_nm00 : algebraMap K (Polynomial K) m00 * algebraMap K (Polynomial K) n00 +
      algebraMap K (Polynomial K) m10 * algebraMap K (Polynomial K) n01 = 1 := by
    rw [map_coeff, map_coeff, ← map_add, hnm00, map_one]
  have hmap_nm01 : algebraMap K (Polynomial K) m01 * algebraMap K (Polynomial K) n00 +
      algebraMap K (Polynomial K) m11 * algebraMap K (Polynomial K) n01 = 0 := by
    rw [map_coeff, map_coeff, ← map_add, hnm01, map_zero]
  have hmap_nm10 : algebraMap K (Polynomial K) m00 * algebraMap K (Polynomial K) n10 +
      algebraMap K (Polynomial K) m10 * algebraMap K (Polynomial K) n11 = 0 := by
    rw [map_coeff, map_coeff, ← map_add, hnm10, map_zero]
  have hmap_nm11 : algebraMap K (Polynomial K) m01 * algebraMap K (Polynomial K) n10 +
      algebraMap K (Polynomial K) m11 * algebraMap K (Polynomial K) n11 = 1 := by
    rw [map_coeff, map_coeff, ← map_add, hnm11, map_one]
  have hmap_mn00 : algebraMap K (Polynomial K) n00 * algebraMap K (Polynomial K) m00 +
      algebraMap K (Polynomial K) n10 * algebraMap K (Polynomial K) m01 = 1 := by
    rw [map_coeff, map_coeff, ← map_add, hmn00, map_one]
  have hmap_mn01 : algebraMap K (Polynomial K) n01 * algebraMap K (Polynomial K) m00 +
      algebraMap K (Polynomial K) n11 * algebraMap K (Polynomial K) m01 = 0 := by
    rw [map_coeff, map_coeff, ← map_add, hmn01, map_zero]
  have hmap_mn10 : algebraMap K (Polynomial K) n00 * algebraMap K (Polynomial K) m10 +
      algebraMap K (Polynomial K) n10 * algebraMap K (Polynomial K) m11 = 0 := by
    rw [map_coeff, map_coeff, ← map_add, hmn10, map_zero]
  have hmap_mn11 : algebraMap K (Polynomial K) n01 * algebraMap K (Polynomial K) m10 +
      algebraMap K (Polynomial K) n11 * algebraMap K (Polynomial K) m11 = 1 := by
    rw [map_coeff, map_coeff, ← map_add, hmn11, map_one]
  have nOn_mOn : ∀ v : Fin 2 → Polynomial K, nOn (mOn v) = v := by
    intro v
    funext k
    fin_cases k
    · change
        (v 0 * algebraMap K (Polynomial K) m00 +
              v 1 * algebraMap K (Polynomial K) m01) *
              algebraMap K (Polynomial K) n00 +
            (v 0 * algebraMap K (Polynomial K) m10 +
              v 1 * algebraMap K (Polynomial K) m11) *
              algebraMap K (Polynomial K) n01 = v 0
      calc
        (v 0 * algebraMap K (Polynomial K) m00 +
              v 1 * algebraMap K (Polynomial K) m01) *
              algebraMap K (Polynomial K) n00 +
            (v 0 * algebraMap K (Polynomial K) m10 +
              v 1 * algebraMap K (Polynomial K) m11) *
              algebraMap K (Polynomial K) n01
            = (algebraMap K (Polynomial K) m00 * algebraMap K (Polynomial K) n00 +
                algebraMap K (Polynomial K) m10 * algebraMap K (Polynomial K) n01) * v 0 +
              (algebraMap K (Polynomial K) m01 * algebraMap K (Polynomial K) n00 +
                algebraMap K (Polynomial K) m11 * algebraMap K (Polynomial K) n01) * v 1 := by
              ring
        _ = v 0 := by rw [hmap_nm00, hmap_nm01]; ring
    · change
        (v 0 * algebraMap K (Polynomial K) m00 +
              v 1 * algebraMap K (Polynomial K) m01) *
              algebraMap K (Polynomial K) n10 +
            (v 0 * algebraMap K (Polynomial K) m10 +
              v 1 * algebraMap K (Polynomial K) m11) *
              algebraMap K (Polynomial K) n11 = v 1
      calc
        (v 0 * algebraMap K (Polynomial K) m00 +
              v 1 * algebraMap K (Polynomial K) m01) *
              algebraMap K (Polynomial K) n10 +
            (v 0 * algebraMap K (Polynomial K) m10 +
              v 1 * algebraMap K (Polynomial K) m11) *
              algebraMap K (Polynomial K) n11
            = (algebraMap K (Polynomial K) m00 * algebraMap K (Polynomial K) n10 +
                algebraMap K (Polynomial K) m10 * algebraMap K (Polynomial K) n11) * v 0 +
              (algebraMap K (Polynomial K) m01 * algebraMap K (Polynomial K) n10 +
                algebraMap K (Polynomial K) m11 * algebraMap K (Polynomial K) n11) * v 1 := by
              ring
        _ = v 1 := by rw [hmap_nm10, hmap_nm11]; ring
  have mOn_nOn : ∀ v : Fin 2 → Polynomial K, mOn (nOn v) = v := by
    intro v
    funext k
    fin_cases k
    · change
        (v 0 * algebraMap K (Polynomial K) n00 +
              v 1 * algebraMap K (Polynomial K) n01) *
              algebraMap K (Polynomial K) m00 +
            (v 0 * algebraMap K (Polynomial K) n10 +
              v 1 * algebraMap K (Polynomial K) n11) *
              algebraMap K (Polynomial K) m01 = v 0
      calc
        (v 0 * algebraMap K (Polynomial K) n00 +
              v 1 * algebraMap K (Polynomial K) n01) *
              algebraMap K (Polynomial K) m00 +
            (v 0 * algebraMap K (Polynomial K) n10 +
              v 1 * algebraMap K (Polynomial K) n11) *
              algebraMap K (Polynomial K) m01
            = (algebraMap K (Polynomial K) n00 * algebraMap K (Polynomial K) m00 +
                algebraMap K (Polynomial K) n10 * algebraMap K (Polynomial K) m01) * v 0 +
              (algebraMap K (Polynomial K) n01 * algebraMap K (Polynomial K) m00 +
                algebraMap K (Polynomial K) n11 * algebraMap K (Polynomial K) m01) * v 1 := by
              ring
        _ = v 0 := by rw [hmap_mn00, hmap_mn01]; ring
    · change
        (v 0 * algebraMap K (Polynomial K) n00 +
              v 1 * algebraMap K (Polynomial K) n01) *
              algebraMap K (Polynomial K) m10 +
            (v 0 * algebraMap K (Polynomial K) n10 +
              v 1 * algebraMap K (Polynomial K) n11) *
              algebraMap K (Polynomial K) m11 = v 1
      calc
        (v 0 * algebraMap K (Polynomial K) n00 +
              v 1 * algebraMap K (Polynomial K) n01) *
              algebraMap K (Polynomial K) m10 +
            (v 0 * algebraMap K (Polynomial K) n10 +
              v 1 * algebraMap K (Polynomial K) n11) *
              algebraMap K (Polynomial K) m11
            = (algebraMap K (Polynomial K) n00 * algebraMap K (Polynomial K) m10 +
                algebraMap K (Polynomial K) n10 * algebraMap K (Polynomial K) m11) * v 0 +
              (algebraMap K (Polynomial K) n01 * algebraMap K (Polynomial K) m10 +
                algebraMap K (Polynomial K) n11 * algebraMap K (Polynomial K) m11) * v 1 := by
              ring
        _ = v 1 := by rw [hmap_mn10, hmap_mn11]; ring
  let v0 : Fin 2 → Polynomial K := ![1, Polynomial.X]
  have hv0 : Ideal.span (Set.range v0) = ⊤ := by
    have h1 : (1 : Polynomial K) ∈ Ideal.span (Set.range v0) :=
      Ideal.subset_span ⟨0, by simp [v0]⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  let v1 : Fin 2 → Polynomial K := ![Polynomial.X, 1]
  have hv1 : Ideal.span (Set.range v1) = ⊤ := by
    have h1 : (1 : Polynomial K) ∈ Ideal.span (Set.range v1) :=
      Ideal.subset_span ⟨1, by simp [v1]⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hm0 : Ideal.span (Set.range (mOn v0)) = ⊤ := by
    have hfun : mOn v0 = fun k => algebraMap K (Polynomial K) (a k) +
        Polynomial.X * algebraMap K (Polynomial K) (b k) := by
      funext k
      fin_cases k <;> simp [mOn, v0, a, b]
    rw [hfun]
    exact hspanM0
  have hm1 : Ideal.span (Set.range (mOn v1)) = ⊤ := by
    have hfun : mOn v1 = fun k => algebraMap K (Polynomial K) (b k) +
        Polynomial.X * algebraMap K (Polynomial K) (a k) := by
      funext k
      fin_cases k <;> simp [mOn, v1, a, b, add_comm]
    rw [hfun]
    exact hspanM1
  have hn0 : Ideal.span (Set.range (nOn (mOn v0))) = ⊤ := by
    rw [nOn_mOn v0]
    exact hv0
  have hn1 : Ideal.span (Set.range (nOn (mOn v1))) = ⊤ := by
    rw [nOn_mOn v1]
    exact hv1
  have hc0 : p1Chart0 K = projectiveCoordinatePoint (R := K) v0 hv0 := by
    rw [p1Chart0_eq]
  have hc1 : p1Chart1 K = projectiveCoordinatePoint (R := K) v1 hv1 := by
    rw [p1Chart1_eq]
  have point_congr : ∀ {ι : Type} {B : Type} [CommRing B] [Algebra K B]
      (x y : ι → B) (hx : Ideal.span (Set.range x) = ⊤)
      (hy : Ideal.span (Set.range y) = ⊤),
      x = y →
      projectiveCoordinatePoint (R := K) x hx =
        projectiveCoordinatePoint (R := K) y hy := by
    intro ι B _ _ x y hx hy h
    cases h
    rfl
  have hfg : fM ≫ fN = 𝟙 (P1 K) := by
    refine p1_hom_ext (fM ≫ fN) (𝟙 (P1 K)) ?_ ?_
    · simp only [Category.comp_id]
      rw [hc0]
      have hstep1 := hfM (Polynomial K) v0 hv0 hm0
      have hstep2 := hfN (Polynomial K) (mOn v0) hm0 hn0
      calc
        projectiveCoordinatePoint (R := K) v0 hv0 ≫ (fM ≫ fN)
            = (projectiveCoordinatePoint (R := K) v0 hv0 ≫ fM) ≫ fN := by
              rw [Category.assoc]
        _ = (projectiveCoordinatePoint (R := K) (mOn v0) hm0) ≫ fN := by rw [hstep1]
        _ = projectiveCoordinatePoint (R := K) (nOn (mOn v0)) hn0 := hstep2
        _ = projectiveCoordinatePoint (R := K) v0 hv0 := by
              exact point_congr _ _ hn0 hv0 (nOn_mOn v0)
    · simp only [Category.comp_id]
      rw [hc1]
      have hstep1 := hfM (Polynomial K) v1 hv1 hm1
      have hstep2 := hfN (Polynomial K) (mOn v1) hm1 hn1
      calc
        projectiveCoordinatePoint (R := K) v1 hv1 ≫ (fM ≫ fN)
            = (projectiveCoordinatePoint (R := K) v1 hv1 ≫ fM) ≫ fN := by
              rw [Category.assoc]
        _ = (projectiveCoordinatePoint (R := K) (mOn v1) hm1) ≫ fN := by rw [hstep1]
        _ = projectiveCoordinatePoint (R := K) (nOn (mOn v1)) hn1 := hstep2
        _ = projectiveCoordinatePoint (R := K) v1 hv1 := by
              exact point_congr _ _ hn1 hv1 (nOn_mOn v1)
  have hgf : fN ≫ fM = 𝟙 (P1 K) := by
    refine p1_hom_ext (fN ≫ fM) (𝟙 (P1 K)) ?_ ?_
    · simp only [Category.comp_id]
      rw [hc0]
      have hn_v0 : Ideal.span (Set.range (nOn v0)) = ⊤ := by
        have hfun : nOn v0 = fun k => algebraMap K (Polynomial K) (aN k) +
            Polynomial.X * algebraMap K (Polynomial K) (bN k) := by
          funext k
          fin_cases k <;> simp [nOn, v0, aN, bN]
        rw [hfun]
        exact hspanN0
      have hm_n0 : Ideal.span (Set.range (mOn (nOn v0))) = ⊤ := by
        rw [mOn_nOn v0]
        exact hv0
      have hstep1 := hfN (Polynomial K) v0 hv0 hn_v0
      have hstep2 := hfM (Polynomial K) (nOn v0) hn_v0 hm_n0
      calc
        projectiveCoordinatePoint (R := K) v0 hv0 ≫ (fN ≫ fM)
            = (projectiveCoordinatePoint (R := K) v0 hv0 ≫ fN) ≫ fM := by
              rw [Category.assoc]
        _ = (projectiveCoordinatePoint (R := K) (nOn v0) hn_v0) ≫ fM := by rw [hstep1]
        _ = projectiveCoordinatePoint (R := K) (mOn (nOn v0)) hm_n0 := hstep2
        _ = projectiveCoordinatePoint (R := K) v0 hv0 := by
              exact point_congr _ _ hm_n0 hv0 (mOn_nOn v0)
    · simp only [Category.comp_id]
      rw [hc1]
      have hn_v1 : Ideal.span (Set.range (nOn v1)) = ⊤ := by
        have hfun : nOn v1 = fun k => algebraMap K (Polynomial K) (bN k) +
            Polynomial.X * algebraMap K (Polynomial K) (aN k) := by
          funext k
          fin_cases k <;> simp [nOn, v1, aN, bN, add_comm]
        rw [hfun]
        exact hspanN1
      have hm_n1 : Ideal.span (Set.range (mOn (nOn v1))) = ⊤ := by
        rw [mOn_nOn v1]
        exact hv1
      have hstep1 := hfN (Polynomial K) v1 hv1 hn_v1
      have hstep2 := hfM (Polynomial K) (nOn v1) hn_v1 hm_n1
      calc
        projectiveCoordinatePoint (R := K) v1 hv1 ≫ (fN ≫ fM)
            = (projectiveCoordinatePoint (R := K) v1 hv1 ≫ fN) ≫ fM := by
              rw [Category.assoc]
        _ = (projectiveCoordinatePoint (R := K) (nOn v1) hn_v1) ≫ fM := by rw [hstep1]
        _ = projectiveCoordinatePoint (R := K) (mOn (nOn v1)) hm_n1 := hstep2
        _ = projectiveCoordinatePoint (R := K) v1 hv1 := by
              exact point_congr _ _ hm_n1 hv1 (mOn_nOn v1)
  have hfM_base :
      fM ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) =
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) := by
    refine p1_hom_ext
      (fM ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))
      (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K))) ?_ ?_
    · rw [← Category.assoc, hc0]
      have hstep := hfM (Polynomial K) v0 hv0 hm0
      calc
        (projectiveCoordinatePoint (R := K) v0 hv0 ≫ fM) ≫
            ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K))
            = (projectiveCoordinatePoint (R := K) (mOn v0) hm0) ≫
                ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) := by rw [hstep]
        _ = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) :=
              projectiveCoordinatePoint_toBase (R := K) (mOn v0) hm0
        _ = projectiveCoordinatePoint (R := K) v0 hv0 ≫
              ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) :=
              (projectiveCoordinatePoint_toBase (R := K) v0 hv0).symm
    · rw [← Category.assoc, hc1]
      have hstep := hfM (Polynomial K) v1 hv1 hm1
      calc
        (projectiveCoordinatePoint (R := K) v1 hv1 ≫ fM) ≫
            ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K))
            = (projectiveCoordinatePoint (R := K) (mOn v1) hm1) ≫
                ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) := by rw [hstep]
        _ = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) :=
              projectiveCoordinatePoint_toBase (R := K) (mOn v1) hm1
        _ = projectiveCoordinatePoint (R := K) v1 hv1 ≫
              ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) :=
              (projectiveCoordinatePoint_toBase (R := K) v1 hv1).symm
  have hfM_statement :
      ∀ (B : Type) [CommRing B] [Algebra K B] (v : Fin 2 → B)
        (hv : Ideal.span (Set.range v) = ⊤)
        (hw : Ideal.span (Set.range fun k =>
          if k = 0 then algebraMap K B m00 * v 0 + algebraMap K B m01 * v 1
          else algebraMap K B m10 * v 0 + algebraMap K B m11 * v 1) = ⊤),
        projectiveCoordinatePoint (R := K) v hv ≫ fM =
          projectiveCoordinatePoint (R := K)
            (fun k => if k = 0 then
              algebraMap K B m00 * v 0 + algebraMap K B m01 * v 1
              else algebraMap K B m10 * v 0 + algebraMap K B m11 * v 1) hw := by
    intro B _ _ v hv hw
    have hfun : (fun k : Fin 2 =>
        v 0 * algebraMap K B (a k) + v 1 * algebraMap K B (b k)) =
        (fun k => if k = 0 then
          algebraMap K B m00 * v 0 + algebraMap K B m01 * v 1
          else algebraMap K B m10 * v 0 + algebraMap K B m11 * v 1) := by
      funext k
      fin_cases k <;> simp [a, b, mul_comm]
    have hw_old : Ideal.span (Set.range fun k =>
        v 0 * algebraMap K B (a k) + v 1 * algebraMap K B (b k)) = ⊤ := by
      rw [hfun]
      exact hw
    have h := hfM B v hv hw_old
    exact h.trans (point_congr _ _ hw_old hw hfun)
  refine ⟨⟨fM, fN, hfg, hgf⟩, hfM_base, ?_⟩
  intro B _ _ v hv hw
  exact hfM_statement B v hv hw

end HodgeAtoms
