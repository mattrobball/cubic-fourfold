module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.cubic_line_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.field_linear_forms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.GradedNaturality

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Over `ℂ`, a line map `l : ℙ¹_ℂ ⟶ ℙ⁵_ℂ` with normalization `a, b` is induced by the
graded ring map sending the coordinates of `ℙ⁵` to the linear forms `a_k X_0 + b_k X_1`. -/
theorem line_over_C_eq_projMap
    (a b : Fin 6 → ℂ) (i j : Fin 6)
    (hai : a i = 1) (haj : a j = 0) (hbi : b i = 0) (hbj : b j = 1)
    (l : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ⟶
      ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ)))
    (hl : ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) = ⊤),
      projectiveCoordinatePoint (R := ℂ) v hv ≫ l =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) hw) :
    ∃ (ψ : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
      (hIrrel : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≤
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).map ψ),
      (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).hom ≫ l ≫
          (HodgeAtoms.standardProjectiveComparison 5).inv =
        Proj.map ψ hIrrel := by
  classical
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 2) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 2) ℂ
  let g : Fin 6 → MvPolynomial (Fin 2) ℂ := fun k =>
    MvPolynomial.C (a k) * MvPolynomial.X 0 + MvPolynomial.C (b k) * MvPolynomial.X 1
  let ψAlg : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval g
  have hg : ∀ k : Fin 6, (g k).IsHomogeneous 1 := fun k =>
    (MvPolynomial.isHomogeneous_C_mul_X (a k) 0).add
      (MvPolynomial.isHomogeneous_C_mul_X (b k) 1)
  have hψHom : ∀ {n : ℕ} {p : MvPolynomial (Fin 6) ℂ}, p ∈ 𝒜 n → ψAlg p ∈ ℬ n := by
    intro n p hp
    have hp' : p.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n p).mp hp
    have h := MvPolynomial.IsHomogeneous.aeval hp' g hg
    exact (MvPolynomial.mem_homogeneousSubmodule n (ψAlg p)).mpr
      (by simpa [ψAlg, one_mul] using h)
  let ψ : 𝒜 →+*ᵍ ℬ :=
    { toRingHom := ψAlg.toRingHom
      map_mem := fun {n p} hp => hψHom hp }
  have hψX_i : ψAlg (MvPolynomial.X i) = MvPolynomial.X 0 := by
    simp [ψAlg, g, hai, hbi]
  have hψX_j : ψAlg (MvPolynomial.X j) = MvPolynomial.X 1 := by
    simp [ψAlg, g, haj, hbj]
  have hψAlg_surj : Function.Surjective ψAlg := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨MvPolynomial.C c, by simp [ψAlg]⟩
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨r₁, hr₁⟩ := h₁
      obtain ⟨r₂, hr₂⟩ := h₂
      exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂]⟩
    | mul_X p m hp =>
      obtain ⟨r, hr⟩ := hp
      fin_cases m
      · refine ⟨r * MvPolynomial.X i, ?_⟩
        simp [map_mul, hr, hψX_i]
      · refine ⟨r * MvPolynomial.X j, ?_⟩
        simp [map_mul, hr, hψX_j]
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨p, hp⟩ := hψAlg_surj q
    exact ⟨p, by simpa [ψ] using hp⟩
  have hIrrel : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective ψ hψ_surj
  let l' : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ⟶
      ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ)) :=
    (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).inv ≫ Proj.map ψ hIrrel ≫
      (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).hom
  have hl' : ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) = ⊤),
      projectiveCoordinatePoint (R := ℂ) v hv ≫ l' =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) hw := by
    intro B _ _ v hv hw
    let w : Fin 6 → B := fun k => v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)
    change projectiveCoordinatePoint (R := ℂ) v hv ≫ l' =
      projectiveCoordinatePoint (R := ℂ) w hw
    let eB := Scheme.ΓSpecIso (CommRingCat.of B)
    let fv : MvPolynomial (Fin 2) ℂ →+* Γ(Spec (CommRingCat.of B), ⊤) :=
      eB.inv.hom.comp (MvPolynomial.eval₂Hom (algebraMap ℂ B) v)
    let fw : MvPolynomial (Fin 6) ℂ →+* Γ(Spec (CommRingCat.of B), ⊤) :=
      eB.inv.hom.comp (MvPolynomial.eval₂Hom (algebraMap ℂ B) w)
    have hfv : (HomogeneousIdeal.irrelevant ℬ).toIdeal.map fv = ⊤ := by
      simpa [fv, eB, ℬ] using
        irrelevant_ideal_map_eval₂Hom_eq_top (R := ℂ) (A := B) v hv
    have hfw : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map fw = ⊤ := by
      simpa [fw, eB, 𝒜] using
        irrelevant_ideal_map_eval₂Hom_eq_top (R := ℂ) (A := B) w hw
    have hp1 : projectiveCoordinatePoint (R := ℂ) v hv ≫
        (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).inv =
        Proj.fromOfGlobalSections ℬ fv hfv := by
      simpa [fv, eB, ℬ] using
        projectiveCoordinatePoint_comp_projectiveSpaceProjIso_inv (R := ℂ) (A := B) v hv
    have hp5 : projectiveCoordinatePoint (R := ℂ) w hw ≫
        (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).inv =
        Proj.fromOfGlobalSections 𝒜 fw hfw := by
      simpa [fw, eB, 𝒜] using
        projectiveCoordinatePoint_comp_projectiveSpaceProjIso_inv (R := ℂ) (A := B) w hw
    have hfw_eq : fv.comp ψ.toRingHom = fw := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [fv, fw, ψ, ψAlg, eB]
      · intro k
        simp [fv, fw, ψ, ψAlg, g, w, eB]
        ring
    have hfwψ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map
        (fv.comp ψ.toRingHom) = ⊤ := by
      rw [hfw_eq]
      exact hfw
    have hstep1 : Proj.fromOfGlobalSections ℬ fv hfv ≫ Proj.map ψ hIrrel =
        Proj.fromOfGlobalSections 𝒜 (fv.comp ψ.toRingHom) hfwψ :=
      Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_comp_map ψ hIrrel fv hfv hfwψ
    have hstep2 : Proj.fromOfGlobalSections 𝒜 (fv.comp ψ.toRingHom) hfwψ =
        Proj.fromOfGlobalSections 𝒜 fw hfw :=
      Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_congr hfw_eq hfwψ hfw
    have hstep : projectiveCoordinatePoint (R := ℂ) v hv ≫
        (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).inv ≫ Proj.map ψ hIrrel =
        Proj.fromOfGlobalSections 𝒜 fw hfw := by
      calc
        projectiveCoordinatePoint (R := ℂ) v hv ≫
            (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).inv ≫ Proj.map ψ hIrrel
            = (projectiveCoordinatePoint (R := ℂ) v hv ≫
                (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).inv) ≫
                Proj.map ψ hIrrel := by rw [Category.assoc]
        _ = Proj.fromOfGlobalSections ℬ fv hfv ≫ Proj.map ψ hIrrel := by rw [hp1]
        _ = Proj.fromOfGlobalSections 𝒜 (fv.comp ψ.toRingHom) hfwψ := hstep1
        _ = Proj.fromOfGlobalSections 𝒜 fw hfw := hstep2
    calc
      projectiveCoordinatePoint (R := ℂ) v hv ≫ l'
          = projectiveCoordinatePoint (R := ℂ) v hv ≫
              ((HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).inv ≫
                Proj.map ψ hIrrel ≫
                (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).hom) := rfl
      _ = (projectiveCoordinatePoint (R := ℂ) v hv ≫
            (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).inv ≫
              Proj.map ψ hIrrel) ≫
            (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).hom := by
              simp only [Category.assoc]
      _ = Proj.fromOfGlobalSections 𝒜 fw hfw ≫
            (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).hom := by rw [hstep]
      _ = projectiveCoordinatePoint (R := ℂ) w hw := by
              calc
                Proj.fromOfGlobalSections 𝒜 fw hfw ≫
                    (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).hom
                    = (projectiveCoordinatePoint (R := ℂ) w hw ≫
                        (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).inv) ≫
                        (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).hom := by rw [hp5]
                _ = projectiveCoordinatePoint (R := ℂ) w hw := by
                      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hv0 : Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial ℂ)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, by simp⟩) isUnit_one
  have hv1 : Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial ℂ)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, by simp⟩) isUnit_one
  have hw0 : Ideal.span (Set.range fun k =>
      1 * algebraMap ℂ (Polynomial ℂ) (a k) +
        Polynomial.X * algebraMap ℂ (Polynomial ℂ) (b k)) = ⊤ := by
    have hi : (fun k => (1 : Polynomial ℂ) * algebraMap ℂ (Polynomial ℂ) (a k) +
        Polynomial.X * algebraMap ℂ (Polynomial ℂ) (b k)) i = 1 := by
      simp [Polynomial.algebraMap_eq, hai, hbi]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, hi⟩) isUnit_one
  have hw1 : Ideal.span (Set.range fun k =>
      Polynomial.X * algebraMap ℂ (Polynomial ℂ) (a k) +
        1 * algebraMap ℂ (Polynomial ℂ) (b k)) = ⊤ := by
    have hj : (fun k => Polynomial.X * algebraMap ℂ (Polynomial ℂ) (a k) +
        1 * algebraMap ℂ (Polynomial ℂ) (b k)) j = 1 := by
      simp [Polynomial.algebraMap_eq, haj, hbj]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, hj⟩) isUnit_one
  have hl_eq : l = l' := by
    apply p1_hom_ext
    · rw [p1Chart0_eq ℂ]
      exact (hl (Polynomial ℂ) ![1, Polynomial.X] hv0 hw0).trans
        (hl' (Polynomial ℂ) ![1, Polynomial.X] hv0 hw0).symm
    · rw [p1Chart1_eq ℂ]
      exact (hl (Polynomial ℂ) ![Polynomial.X, 1] hv1 hw1).trans
        (hl' (Polynomial ℂ) ![Polynomial.X, 1] hv1 hw1).symm
  have hcmp_inv : (HodgeAtoms.standardProjectiveComparison 5).inv =
      (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).inv := by
    symm
    apply Iso.inv_ext' (f := HodgeAtoms.standardProjectiveComparison 5)
      (g := (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).inv)
    rw [standardProjectiveComparison_eq_projectiveSpaceProjIso]
    exact Iso.hom_inv_id _
  refine ⟨ψ, hIrrel, ?_⟩
  rw [hcmp_inv]
  calc
    (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).hom ≫ l ≫
        (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).inv
        = (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).hom ≫
            ((HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).inv ≫
              Proj.map ψ hIrrel ≫
              (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).hom) ≫
            (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).inv := by rw [hl_eq]
    _ = ((HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).hom ≫
            (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).inv) ≫
          (Proj.map ψ hIrrel ≫
            (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).hom ≫
            (HodgeAtoms.projectiveSpaceProjIso (Fin 6) ℂ).inv) := by
            simp only [Category.assoc]
    _ = Proj.map ψ hIrrel := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]

end HodgeAtoms
