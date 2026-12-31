module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.cubic_point_equation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.binary_homogeneous_aeval_one_X_eq_zero_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- A line in the cubic hypersurface of `F` gives the four incidence equations:
the substitution of the joining-line coordinates into `F` vanishes coefficientwise. -/
theorem cubic_line_incidence_equations
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (x y : Fin 6 → A) (i j : Fin 6) (hxi : x i = 1)
    (d : Aˣ) (hd : (d : A) = y j - x j * y i)
    (l : P1 A ⟶ P5)
    (hl : let b : Fin 6 → A := fun k => (↑d⁻¹ : A) * (y k - y i * x k)
      let a : Fin 6 → A := fun k => x k - x j * b k
      ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
        (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
        (hw : Ideal.span (Set.range fun k =>
          v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
        projectiveCoordinatePoint (R := A) v hv ≫ l =
          projectiveCoordinatePoint (R := ℂ)
            (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw)
    (hfac : ∃ lV : P1 A ⟶ («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left,
      lV ≫ cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom = l) :
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0 := by
  classical
  -- the direction of the line and its normalized coordinates
  set b : Fin 6 → A := fun k => (↑d⁻¹ : A) * (y k - y i * x k) with hb
  set a : Fin 6 → A := fun k => x k - x j * b k with ha
  have hDE : (↑d : A) * ↑d⁻¹ = 1 := Units.mul_inv d
  have hj : y j = ↑d + x j * y i := by rw [hd]; ring
  have hbi : b i = 0 := by
    have : b i = (↑d⁻¹ : A) * (y i - y i * x i) := rfl
    rw [this, hxi, mul_one]; simp
  have hai : a i = 1 := by
    have : a i = x i - x j * b i := rfl
    rw [this, hbi, mul_zero, sub_zero, hxi]
  have hy_eq : ∀ k, y i * a k + y j * b k = y k := by
    intro k
    have hta : a k = x k - x j * b k := rfl
    have htb : b k = (↑d⁻¹ : A) * (y k - y i * x k) := rfl
    rw [hta, htb, hj]
    calc y i * (x k - x j * ((↑d⁻¹ : A) * (y k - y i * x k))) +
            (↑d + x j * y i) * ((↑d⁻¹ : A) * (y k - y i * x k))
        = y i * x k + ↑d * ↑d⁻¹ * (y k - y i * x k) := by ring
      _ = y i * x k + (y k - y i * x k) := by rw [hDE]; ring
      _ = y k := by ring
  -- the chart point of the line at `[1 : X]`
  let z : Fin 6 → Polynomial A := fun k =>
    algebraMap A (Polynomial A) (a k) + Polynomial.X * algebraMap A (Polynomial A) (b k)
  have hzi : z i = 1 := by
    show algebraMap A (Polynomial A) (a i) + Polynomial.X * algebraMap A (Polynomial A) (b i) = 1
    rw [hai, hbi]
    simp
  have hz0 : Ideal.span (Set.range z) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈ Ideal.span (Set.range z) := by
      rw [← hzi]; exact Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hv0 : Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈
        Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) :=
      Ideal.subset_span ⟨0, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hw0 : Ideal.span (Set.range fun k =>
      ![1, Polynomial.X] 0 * algebraMap A (Polynomial A) (a k) +
        ![1, Polynomial.X] 1 * algebraMap A (Polynomial A) (b k)) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈ Ideal.span (Set.range fun k =>
        ![1, Polynomial.X] 0 * algebraMap A (Polynomial A) (a k) +
          ![1, Polynomial.X] 1 * algebraMap A (Polynomial A) (b k)) := by
      refine Ideal.subset_span ⟨i, ?_⟩
      show ![1, Polynomial.X] 0 * algebraMap A (Polynomial A) (a i) +
          ![1, Polynomial.X] 1 * algebraMap A (Polynomial A) (b i) = 1
      rw [hai, hbi]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  -- the line passes through the cubic: `aeval z F = 0`
  obtain ⟨lV, hlV⟩ := hfac
  have hlA : projectiveCoordinatePoint (R := A) (![1, Polynomial.X] : Fin 2 → Polynomial A) hv0 ≫
        l = projectiveCoordinatePoint (R := ℂ) z hz0 := by
    have h := hl (Polynomial A) (![1, Polynomial.X] : Fin 2 → Polynomial A) hv0 hw0
    dsimp only [] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h
    exact h
  have hl' : p1Chart0 A ≫ l = projectiveCoordinatePoint (R := ℂ) z hz0 := by
    simp only [HodgeAtoms.p1Chart0_eq, hlA]
  have hfac' : ∃ f : Spec (CommRingCat.of (Polynomial A)) ⟶
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left,
      f ≫ cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom =
        projectiveCoordinatePoint (R := ℂ) z hz0 :=
    ⟨p1Chart0 A ≫ lV, by
      simp only [Category.assoc]
      rw [hlV, hl']⟩
  have hFhom : F.IsHomogeneous 3 := hhom
  have hz_aeval : MvPolynomial.aeval z F = 0 :=
    HodgeAtoms.cubicPoint_aeval_eq_zero_of_factors_cubic F hF hhom z hz0 i hzi hfac'
  -- the binary form `H` whose value at `(1, X)` is `aeval z F`
  let gfun : Fin 6 → MvPolynomial (Fin 2) A := fun k =>
    MvPolynomial.C (a k) * MvPolynomial.X 0 + MvPolynomial.C (b k) * MvPolynomial.X 1
  let H : MvPolynomial (Fin 2) A :=
    MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap ℂ A)) gfun F
  have hHhom : H.IsHomogeneous 3 := by
    have h1 : H.IsHomogeneous (1 * 3) := by
      apply MvPolynomial.IsHomogeneous.eval₂ hFhom
      · intro r
        show (MvPolynomial.C (algebraMap ℂ A r)).IsHomogeneous 0
        exact MvPolynomial.isHomogeneous_C (Fin 2) (algebraMap ℂ A r)
      · intro k
        exact (MvPolynomial.isHomogeneous_X (R := A) (0 : Fin 2)).C_mul (a k)
          |>.add ((MvPolynomial.isHomogeneous_X (R := A) (1 : Fin 2)).C_mul (b k))
    rw [one_mul] at h1
    exact h1
  have e2 : (MvPolynomial.aeval (![(1 : Polynomial A), Polynomial.X] : Fin 2 →
        Polynomial A)).toRingHom.comp (MvPolynomial.C.comp (algebraMap ℂ A)) =
      Polynomial.C.comp (algebraMap ℂ A) := by
    refine RingHom.ext fun c => ?_
    show (MvPolynomial.aeval (![(1 : Polynomial A), Polynomial.X] : Fin 2 →
        Polynomial A)) (MvPolynomial.C (algebraMap ℂ A c)) = Polynomial.C (algebraMap ℂ A c)
    rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  have e2' : (MvPolynomial.aeval (![Polynomial.C 1 + Polynomial.C (y i) * Polynomial.X,
        Polynomial.C (x j) + Polynomial.C (y j) * Polynomial.X] : Fin 2 →
        Polynomial A)).toRingHom.comp (MvPolynomial.C.comp (algebraMap ℂ A)) =
      Polynomial.C.comp (algebraMap ℂ A) := by
    refine RingHom.ext fun c => ?_
    show (MvPolynomial.aeval (![Polynomial.C 1 + Polynomial.C (y i) * Polynomial.X,
        Polynomial.C (x j) + Polynomial.C (y j) * Polynomial.X] : Fin 2 →
        Polynomial A)) (MvPolynomial.C (algebraMap ℂ A c)) = Polynomial.C (algebraMap ℂ A c)
    rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  have e3 : Polynomial.C.comp (algebraMap ℂ A) = algebraMap ℂ (Polynomial A) := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply ℂ A (Polynomial A),
      Polynomial.algebraMap_eq]
  -- evaluate `H` at `(1, X)`
  have key1 : MvPolynomial.aeval (![(1 : Polynomial A), Polynomial.X] : Fin 2 →
        Polynomial A) H = MvPolynomial.aeval z F := by
    have e1 : MvPolynomial.aeval (![(1 : Polynomial A), Polynomial.X] : Fin 2 →
          Polynomial A) H =
        F.eval₂ ((MvPolynomial.aeval (![(1 : Polynomial A), Polynomial.X] : Fin 2 →
            Polynomial A)).toRingHom.comp (MvPolynomial.C.comp (algebraMap ℂ A)))
          (fun k => (MvPolynomial.aeval (![(1 : Polynomial A), Polynomial.X] : Fin 2 →
            Polynomial A)).toRingHom (gfun k)) :=
      MvPolynomial.hom_eval₂ F _ _ _
    rw [e1, e2, e3]
    have e5 : (fun k => (MvPolynomial.aeval (![(1 : Polynomial A), Polynomial.X] : Fin 2 →
          Polynomial A)).toRingHom (gfun k)) = z := by
      funext k
      show (MvPolynomial.aeval (![(1 : Polynomial A), Polynomial.X] : Fin 2 →
          Polynomial A)) (MvPolynomial.C (a k) * MvPolynomial.X 0 +
            MvPolynomial.C (b k) * MvPolynomial.X 1) =
        algebraMap A (Polynomial A) (a k) + Polynomial.X * algebraMap A (Polynomial A) (b k)
      rw [map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      ring
    rw [e5]
    rfl
  have key1z : MvPolynomial.aeval (![(1 : Polynomial A), Polynomial.X] : Fin 2 →
        Polynomial A) H = 0 := key1.trans hz_aeval
  have H_zero : H = 0 :=
    (HodgeAtoms.binaryHomogeneous_aeval_one_X_eq_zero_iff hHhom).mp key1z
  -- evaluate `H` at the two distinguished direction points
  have key2 : MvPolynomial.aeval (![Polynomial.C 1 + Polynomial.C (y i) * Polynomial.X,
        Polynomial.C (x j) + Polynomial.C (y j) * Polynomial.X] : Fin 2 →
        Polynomial A) H = 0 := by
    rw [H_zero]
    exact map_zero _
  have key2_eq : MvPolynomial.aeval (![Polynomial.C 1 + Polynomial.C (y i) * Polynomial.X,
        Polynomial.C (x j) + Polynomial.C (y j) * Polynomial.X] : Fin 2 →
        Polynomial A) H =
      F.eval₂ (algebraMap ℂ (Polynomial A))
        (fun r => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X) := by
    set v : Fin 2 → Polynomial A :=
      ![Polynomial.C 1 + Polynomial.C (y i) * Polynomial.X,
        Polynomial.C (x j) + Polynomial.C (y j) * Polynomial.X] with hv
    have e1 : MvPolynomial.aeval v H =
        F.eval₂ ((MvPolynomial.aeval v).toRingHom.comp
            (MvPolynomial.C.comp (algebraMap ℂ A)))
          (fun k => (MvPolynomial.aeval v).toRingHom (gfun k)) :=
      MvPolynomial.hom_eval₂ F _ _ _
    have e4 : ∀ k, (MvPolynomial.aeval v) (gfun k) =
        Polynomial.C (x k) + Polynomial.C (y k) * Polynomial.X := by
      intro k
      have hx' : Polynomial.C (x k) =
          Polynomial.C (a k) + Polynomial.C (x j) * Polynomial.C (b k) := by
        have : a k + x j * b k = x k := by
          have : a k = x k - x j * b k := rfl
          rw [this]; ring
        rw [← this, Polynomial.C_add, Polynomial.C_mul]
      have hy' : Polynomial.C (y k) =
          Polynomial.C (y i) * Polynomial.C (a k) + Polynomial.C (y j) * Polynomial.C (b k) := by
        rw [← hy_eq k, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_mul]
      show (MvPolynomial.aeval v) (MvPolynomial.C (a k) * MvPolynomial.X 0 +
          MvPolynomial.C (b k) * MvPolynomial.X 1) = _
      rw [map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
      rw [hx', hy', hv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.C_1]
      ring
    have e5 : (fun k => (MvPolynomial.aeval v).toRingHom (gfun k)) =
        (fun r => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X) :=
      funext e4
    rw [e1, e2', e3, e5]
  have h5 : F.eval₂ (algebraMap ℂ (Polynomial A))
      (fun r => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X) = 0 :=
    key2_eq.symm.trans key2
  rw [← e3] at h5
  show ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y)
      ((MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X) F).coeff (k : ℕ)) = 0
  intro k
  set coeffPoly : Polynomial (MvPolynomial (Fin 6 ⊕ Fin 6) ℂ) :=
    MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
      (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
        Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X) F with hcp
  have e6a : (Polynomial.mapRingHom (MvPolynomial.aeval (Sum.elim x y)).toRingHom).comp
        (Polynomial.C.comp MvPolynomial.C) = Polynomial.C.comp (algebraMap ℂ A) := by
    refine RingHom.ext fun c => ?_
    show (Polynomial.C (MvPolynomial.C c)).map
        (MvPolynomial.aeval (Sum.elim x y)).toRingHom = Polynomial.C (algebraMap ℂ A c)
    rw [Polynomial.map_C]
    congr 1
    show MvPolynomial.aeval (Sum.elim x y) (MvPolynomial.C c) = algebraMap ℂ A c
    exact MvPolynomial.aeval_C _ c
  have e6c : (fun r : Fin 6 => Polynomial.mapRingHom
        (MvPolynomial.aeval (Sum.elim x y)).toRingHom
        (Polynomial.C (MvPolynomial.X (R := ℂ) (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (R := ℂ) (Sum.inr r)) * Polynomial.X)) =
      (fun r : Fin 6 => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X) := by
    funext r
    show (Polynomial.C (MvPolynomial.X (Sum.inl r)) +
        Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X).map
        (MvPolynomial.aeval (Sum.elim x y)).toRingHom =
      Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X
    have hX : ∀ s : Fin 6 ⊕ Fin 6,
        (MvPolynomial.aeval (Sum.elim x y)).toRingHom (MvPolynomial.X (R := ℂ) s) =
          Sum.elim x y s :=
      fun s => MvPolynomial.aeval_X _ s
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X, hX, hX]
    rfl
  have hmap : coeffPoly.map (MvPolynomial.aeval (Sum.elim x y)).toRingHom = 0 := by
    calc coeffPoly.map (MvPolynomial.aeval (Sum.elim x y)).toRingHom
        = (Polynomial.mapRingHom
            (MvPolynomial.aeval (Sum.elim x y)).toRingHom) coeffPoly := rfl
      _ = F.eval₂ ((Polynomial.mapRingHom
            (MvPolynomial.aeval (Sum.elim x y)).toRingHom).comp
            (Polynomial.C.comp MvPolynomial.C))
          (fun r => Polynomial.mapRingHom
            (MvPolynomial.aeval (Sum.elim x y)).toRingHom
            (Polynomial.C (MvPolynomial.X (Sum.inl r)) +
              Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)) := by
          rw [hcp]; exact MvPolynomial.hom_eval₂ F _ _ _
      _ = F.eval₂ (Polynomial.C.comp (algebraMap ℂ A))
          (fun r => Polynomial.mapRingHom
            (MvPolynomial.aeval (Sum.elim x y)).toRingHom
            (Polynomial.C (MvPolynomial.X (Sum.inl r)) +
              Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)) := by rw [e6a]
      _ = F.eval₂ (Polynomial.C.comp (algebraMap ℂ A))
          (fun r => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X) := by rw [e6c]
      _ = 0 := h5
  have hfinal : ∀ n : ℕ,
      (coeffPoly.map (MvPolynomial.aeval (Sum.elim x y)).toRingHom).coeff n =
        MvPolynomial.aeval (Sum.elim x y) (coeffPoly.coeff n) :=
    fun n => Polynomial.coeff_map _ n
  rw [← hfinal, hmap, Polynomial.coeff_zero]

end HodgeAtoms
