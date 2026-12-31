module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.coeff_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_chart_preimage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_projection_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.projective_chart_normalized_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The normal form of the family: the projection to `P^1 A` exists, is an isomorphism,
and the two sections are the two standard coordinate points. -/
theorem normalForm
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A))
    [IsProper π] [Flat π] [LocallyOfFinitePresentation π]
    (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (hfib : ∀ (K : Type) [Field K]
      (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)),
      ∃ e : pullback π t ≅
          Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
        e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
          pullback.snd π t ∧
        Nonempty
          ((Scheme.Modules.pullback
              (e.inv ≫ pullback.fst π t ≫ f ≫
                (standardProjectiveComparison 5).inv)).obj
            (standardProjectiveO1 5).2.obj ≅
            Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1))
    (σ₀ σ₁ : Spec (CommRingCat.of A) ⟶ C)
    (h₀ : σ₀ ≫ π = 𝟙 (Spec (CommRingCat.of A)))
    (h₁ : σ₁ ≫ π = 𝟙 (Spec (CommRingCat.of A)))
    (x y : Fin 6 → A) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤)
    (hσx : σ₀ ≫ f = projectiveCoordinatePoint (R := ℂ) x hx)
    (hσy : σ₁ ≫ f = projectiveCoordinatePoint (R := ℂ) y hy)
    (i j : Fin 6) (hxi : x i = 1)
    (d : Aˣ) (hd : (d : A) = y j - x j * y i)
    (l : P1 A ⟶ P5)
    (hl : let b : Fin 6 → A := fun k => (↑d⁻¹ : A) * (y k - y i * x k);
      let a : Fin 6 → A := fun k => x k - x j * b k;
      ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
        (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
        (hw : Ideal.span (Set.range fun k =>
          v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
        projectiveCoordinatePoint (R := A) v hv ≫ l =
          projectiveCoordinatePoint (R := ℂ)
            (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw) :
    ∃ g : C ≅ P1 A,
      g.hom ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) = π ∧
      f = g.hom ≫ l ∧
      ∃ (hv : Ideal.span (Set.range (![1, x j] : Fin 2 → A)) = ⊤)
        (hw : Ideal.span (Set.range (![y i, y j] : Fin 2 → A)) = ⊤),
        σ₀ ≫ g.hom = projectiveCoordinatePoint (R := A) ![1, x j] hv ∧
        σ₁ ≫ g.hom = projectiveCoordinatePoint (R := A) ![y i, y j] hw := by
  classical
  -- Steps 1-3: the glued projection `g : C ⟶ P1 A` is an isomorphism over `π`.
  have hcover : curveChartOpen f i ⊔ curveChartOpen f j = ⊤ :=
    curveChartOpen_sup_eq_top π f hf hfib σ₀ σ₁ h₀ h₁ x y hx hy hσx hσy i j hxi d hd
  obtain ⟨g, hg_base, hg_restrict⟩ := projectionMap_exists π f hf i j hcover
  haveI : IsIso g := normalFormProjectionIsIso π f hf hfib σ₀ σ₁ h₀ h₁ x y hx hy hσx hσy
    i j hxi d hd g hg_base hcover hg_restrict
  obtain ⟨hpre0, hpre1⟩ := normalForm_chart_preimage_eq_top π f hf hfib σ₀ σ₁ h₀ h₁ x y hx
    hy hσx hσy i j hxi d hd g hg_base hcover hg_restrict
  -- Step 4: normalized points in the two charts of P5.
  have h2 : inv g ≫ π = ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
    rw [← hg_base, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hCg : inv g ≫ f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    rw [hf, ← Category.assoc, h2]
  have hcb0 : p1Chart0 A ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) := by
    rw [p1Chart0_eq A]
    exact projectiveCoordinatePoint_toBase ![1, Polynomial.X] _
  have hcb1 : p1Chart1 A ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) := by
    rw [p1Chart1_eq A]
    exact projectiveCoordinatePoint_toBase ![Polynomial.X, 1] _
  have he1 : algebraMap ℂ (Polynomial A) =
      (algebraMap A (Polynomial A)).comp (algebraMap ℂ A) := rfl
  have hstr0 : (p1Chart0 A ≫ inv g ≫ f) ≫
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial A))) := by
    have e : (p1Chart0 A ≫ inv g ≫ f) ≫
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
          p1Chart0 A ≫ (inv g ≫ f ≫
            ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) := by
      simp only [Category.assoc]
    rw [e, hCg, ← Category.assoc, hcb0, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← he1]
  have hstr1 : (p1Chart1 A ≫ inv g ≫ f) ≫
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial A))) := by
    have e : (p1Chart1 A ≫ inv g ≫ f) ≫
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
          p1Chart1 A ≫ (inv g ≫ f ≫
            ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) := by
      simp only [Category.assoc]
    rw [e, hCg, ← Category.assoc, hcb1, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← he1]
  have hD0 : ((p1Chart0 A ≫ inv g ≫ f) ≫
      pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6)
          (ULift.{0, 0} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
        (MvPolynomial.X i) = ⊤ := by
    rw [p5ChartOpen_def] at hpre0
    erw [Scheme.Hom.comp_preimage] at hpre0
    exact hpre0
  have hD1 : ((p1Chart1 A ≫ inv g ≫ f) ≫
      pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6)
          (ULift.{0, 0} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
        (MvPolynomial.X j) = ⊤ := by
    rw [p5ChartOpen_def] at hpre1
    erw [Scheme.Hom.comp_preimage] at hpre1
    exact hpre1
  obtain ⟨z, hzt, ⟨hz, hpt0⟩, -⟩ :=
    @projective_chart_normalized_point ℂ (Polynomial A) inferInstance inferInstance inferInstance
      (Fin 6) inferInstance i (p1Chart0 A ≫ inv g ≫ f) hstr0 hD0
  obtain ⟨z', hz't, ⟨hz', hpt1⟩, -⟩ :=
    @projective_chart_normalized_point ℂ (Polynomial A) inferInstance inferInstance inferInstance
      (Fin 6) inferInstance j (p1Chart1 A ≫ inv g ≫ f) hstr1 hD1
  -- Step 5: `z j = Polynomial.X` and `z' i = Polynomial.X`.
  haveI towerPA : IsScalarTower ℂ A (Polynomial A) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hspanpair0 : Ideal.span (Set.range fun l : Fin 2 => if l = 0 then z i else z j) = ⊤ := by
    have h1 : (fun l : Fin 2 => if l = 0 then z i else z j) 0 = 1 := hzt
    have hmem : (1 : Polynomial A) ∈
        Ideal.span (Set.range fun l : Fin 2 => if l = 0 then z i else z j) := by
      rw [← h1]
      exact Ideal.subset_span ⟨0, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  have hspanpair1 : Ideal.span (Set.range fun l : Fin 2 => if l = 0 then z' i else z' j) = ⊤ := by
    have h1 : (fun l : Fin 2 => if l = 0 then z' i else z' j) 1 = 1 := hz't
    have hmem : (1 : Polynomial A) ∈
        Ideal.span (Set.range fun l : Fin 2 => if l = 0 then z' i else z' j) := by
      rw [← h1]
      exact Ideal.subset_span ⟨1, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  have hptpair0 : (p1Chart0 A ≫ inv g) ≫ f = projectiveCoordinatePoint (R := ℂ) z hz := by
    rw [Category.assoc]
    exact hpt0
  have hptpair1 : (p1Chart1 A ≫ inv g) ≫ f = projectiveCoordinatePoint (R := ℂ) z' hz' := by
    rw [Category.assoc]
    exact hpt1
  have hh0 : (p1Chart0 A ≫ inv g) ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) := by
    rw [Category.assoc, h2, hcb0]
  have hh1 : (p1Chart1 A ≫ inv g) ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) := by
    rw [Category.assoc, h2, hcb1]
  have hpairrule0 : (p1Chart0 A ≫ inv g) ≫ g =
      projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then z i else z j) hspanpair0 :=
    @projectionMap_rule A inferInstance inferInstance C π f hf i j hcover g hg_restrict
      (Polynomial A) inferInstance inferInstance inferInstance towerPA
      (p1Chart0 A ≫ inv g) hh0 z hz hptpair0 hspanpair0
  have hpairrule1 : (p1Chart1 A ≫ inv g) ≫ g =
      projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then z' i else z' j) hspanpair1 :=
    @projectionMap_rule A inferInstance inferInstance C π f hf i j hcover g hg_restrict
      (Polynomial A) inferInstance inferInstance inferInstance towerPA
      (p1Chart1 A ≫ inv g) hh1 z' hz' hptpair1 hspanpair1
  have hchic0 : p1Chart0 A =
      projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then z i else z j) hspanpair0 := by
    have e : (p1Chart0 A ≫ inv g) ≫ g = p1Chart0 A := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← e]
    exact hpairrule0
  have hchic1 : p1Chart1 A =
      projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then z' i else z' j) hspanpair1 := by
    have e : (p1Chart1 A ≫ inv g) ≫ g = p1Chart1 A := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← e]
    exact hpairrule1
  have hv0 : Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈
        Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) :=
      Ideal.subset_span ⟨0, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hv1 : Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial A)) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈
        Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial A)) :=
      Ideal.subset_span ⟨1, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hpt00 : projectiveCoordinatePoint (R := A) (![1, Polynomial.X] : Fin 2 → Polynomial A) hv0 =
      projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then z i else z j) hspanpair0 := by
    rw [← p1Chart0_eq A]
    exact hchic0
  have hpt11 : projectiveCoordinatePoint (R := A)
      (![Polynomial.X, 1] : Fin 2 → Polynomial A) hv1 =
        projectiveCoordinatePoint (R := A)
          (fun l : Fin 2 => if l = 0 then z' i else z' j) hspanpair1 := by
    rw [← p1Chart1_eq A]
    exact hchic1
  have hfun0 : (![1, Polynomial.X] : Fin 2 → Polynomial A) =
      (fun l : Fin 2 => if l = 0 then z i else z j) :=
    projectiveCoordinatePoint_eq_of_eq_at ![1, Polynomial.X]
      (fun l : Fin 2 => if l = 0 then z i else z j) hv0 hspanpair0 0
      (by simp) hzt hpt00
  have hfun1 : (![Polynomial.X, 1] : Fin 2 → Polynomial A) =
      (fun l : Fin 2 => if l = 0 then z' i else z' j) :=
    projectiveCoordinatePoint_eq_of_eq_at ![Polynomial.X, 1]
      (fun l : Fin 2 => if l = 0 then z' i else z' j) hv1 hspanpair1 1
      (by simp) hz't hpt11
  have hzjX : z j = Polynomial.X := by
    have h := congrFun hfun0 1
    change Polynomial.X = z j at h
    exact h.symm
  have hz'iX : z' i = Polynomial.X := by
    have h := congrFun hfun1 0
    change Polynomial.X = z' i at h
    exact h.symm
  -- Step 6: comparison over Laurent polynomials.
  have towerLA : IsScalarTower ℂ A (LaurentPolynomial A) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hj0 : Ideal.span
      (Set.range (![1, LaurentPolynomial.T 1] : Fin 2 → LaurentPolynomial A)) = ⊤ := by
    have h1 : (1 : LaurentPolynomial A) ∈ Ideal.span
        (Set.range (![1, LaurentPolynomial.T 1] : Fin 2 → LaurentPolynomial A)) :=
      Ideal.subset_span ⟨0, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hj1 : Ideal.span
      (Set.range (![LaurentPolynomial.T (-1), 1] : Fin 2 → LaurentPolynomial A)) = ⊤ := by
    have h1 : (1 : LaurentPolynomial A) ∈ Ideal.span
        (Set.range (![LaurentPolynomial.T (-1), 1] : Fin 2 → LaurentPolynomial A)) :=
      Ideal.subset_span ⟨1, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hφ₀ : ∀ p : Polynomial A,
      (Polynomial.aeval (LaurentPolynomial.T 1) :
        Polynomial A →ₐ[A] LaurentPolynomial A) p = Polynomial.toLaurent p := by
    have hring :
        AlgHom.toRingHom (Polynomial.aeval (LaurentPolynomial.T 1) :
          Polynomial A →ₐ[A] LaurentPolynomial A) = Polynomial.toLaurent := by
      refine Polynomial.ringHom_ext ?_ ?_
      · intro r
        show (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A) (Polynomial.C r) =
          Polynomial.toLaurent (Polynomial.C r)
        rw [Polynomial.aeval_C, Polynomial.toLaurent_C]
        rfl
      · show (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A) Polynomial.X =
          Polynomial.toLaurent Polynomial.X
        rw [Polynomial.aeval_X, Polynomial.toLaurent_X]
    intro p
    exact congrArg (fun f : Polynomial A →+* LaurentPolynomial A => f p) hring
  have hφ₀span : Ideal.span (Set.range fun k =>
      (Polynomial.aeval (LaurentPolynomial.T 1) :
        Polynomial A →ₐ[A] LaurentPolynomial A) (![1, Polynomial.X] k)) = ⊤ :=
    ideal_span_range_algHom_eq_top _ hv0
  have hφ₁span : Ideal.span (Set.range fun k =>
      (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
          Polynomial A →ₐ[A] LaurentPolynomial A)) (![Polynomial.X, 1] k)) = ⊤ :=
    ideal_span_range_algHom_eq_top _ hv1
  have hfam0 : (fun k => (Polynomial.aeval (LaurentPolynomial.T 1) :
        Polynomial A →ₐ[A] LaurentPolynomial A) (![1, Polynomial.X] k)) =
      ![1, LaurentPolynomial.T 1] := by
    funext k
    fin_cases k
    · simp
    · simp [Polynomial.aeval_X]
  have hfam1 : (fun k => (LaurentPolynomial.invert.toAlgHom.comp
        (Polynomial.aeval (LaurentPolynomial.T 1) :
          Polynomial A →ₐ[A] LaurentPolynomial A)) (![Polynomial.X, 1] k)) =
      ![LaurentPolynomial.T (-1), 1] := by
    funext k
    fin_cases k
    · simp [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Polynomial.aeval_X,
        LaurentPolynomial.invert_T]
    · simp [AlgHom.comp_apply]
  have hpoint0 : Spec.map (CommRingCat.ofHom
        ((Polynomial.aeval (LaurentPolynomial.T 1) :
          Polynomial A →ₐ[A] LaurentPolynomial A) : Polynomial A →+* LaurentPolynomial A)) ≫
        p1Chart0 A =
      projectiveCoordinatePoint (R := A) ![1, LaurentPolynomial.T 1] hj0 := by
    rw [p1Chart0_eq A]
    have h := projectiveCoordinatePoint_map (R := A)
      (Polynomial.aeval (LaurentPolynomial.T 1)) ![1, Polynomial.X] hv0 hφ₀span
    refine h.trans ?_
    exact projectiveCoordinatePoint_congr _ _ hφ₀span hj0 hfam0
  have hpoint1 : Spec.map (CommRingCat.ofHom
        ((LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A)) :
          Polynomial A →+* LaurentPolynomial A)) ≫
        p1Chart1 A =
      projectiveCoordinatePoint (R := A) ![LaurentPolynomial.T (-1), 1] hj1 := by
    rw [p1Chart1_eq A]
    have h := projectiveCoordinatePoint_map (R := A)
      (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
        Polynomial A →ₐ[A] LaurentPolynomial A)) ![Polynomial.X, 1] hv1 hφ₁span
    refine h.trans ?_
    exact projectiveCoordinatePoint_congr _ _ hφ₁span hj1 hfam1
  have hTunit : IsUnit (LaurentPolynomial.T 1 : LaurentPolynomial A) :=
    LaurentPolynomial.isUnit_T 1
  have hmap : Spec.map (CommRingCat.ofHom
        ((Polynomial.aeval (LaurentPolynomial.T 1) :
          Polynomial A →ₐ[A] LaurentPolynomial A) : Polynomial A →+* LaurentPolynomial A)) ≫
        p1Chart0 A =
      Spec.map (CommRingCat.ofHom
        ((LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A)) :
          Polynomial A →+* LaurentPolynomial A)) ≫
        p1Chart1 A := by
    rw [hpoint0, hpoint1]
    refine projectiveCoordinatePoint_eq_of_unit_rescaling _ _ hj0 hj1 hTunit.unit ?_
    have hu : (↑hTunit.unit : LaurentPolynomial A) = LaurentPolynomial.T 1 :=
      IsUnit.unit_spec hTunit
    intro k
    fin_cases k
    · show (![1, LaurentPolynomial.T 1] : Fin 2 → LaurentPolynomial A) 0 =
        (↑hTunit.unit : LaurentPolynomial A) *
          (![LaurentPolynomial.T (-1), 1] : Fin 2 → LaurentPolynomial A) 0
      rw [hu]
      show (1 : LaurentPolynomial A) = LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)
      rw [← LaurentPolynomial.T_add, show ((1 : ℤ) + -1) = 0 from rfl, LaurentPolynomial.T_zero]
    · show LaurentPolynomial.T 1 =
        (↑hTunit.unit : LaurentPolynomial A) *
          (![LaurentPolynomial.T (-1), 1] : Fin 2 → LaurentPolynomial A) 1
      rw [hu]
      show LaurentPolynomial.T 1 = LaurentPolynomial.T 1 * 1
      rw [mul_one]
  -- Step 6 (continued): postcompose and compare coordinates over Laurent polynomials.
  have hmapC : Spec.map (CommRingCat.ofHom
        ((Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A).restrictScalars ℂ :
          Polynomial A →+* LaurentPolynomial A)) ≫ (p1Chart0 A ≫ inv g ≫ f) =
      Spec.map (CommRingCat.ofHom
        ((LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A)).restrictScalars ℂ :
          Polynomial A →+* LaurentPolynomial A)) ≫ (p1Chart1 A ≫ inv g ≫ f) := by
    have e0 : CommRingCat.ofHom
        ((Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A).restrictScalars ℂ :
          Polynomial A →+* LaurentPolynomial A) =
      CommRingCat.ofHom
        ((Polynomial.aeval (LaurentPolynomial.T 1) :
          Polynomial A →ₐ[A] LaurentPolynomial A) : Polynomial A →+* LaurentPolynomial A) :=
      congrArg CommRingCat.ofHom rfl
    have e1 : CommRingCat.ofHom
        ((LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A)).restrictScalars ℂ :
          Polynomial A →+* LaurentPolynomial A) =
      CommRingCat.ofHom
        ((LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A)) :
          Polynomial A →+* LaurentPolynomial A) :=
      congrArg CommRingCat.ofHom rfl
    rw [e0, e1, ← Category.assoc, ← Category.assoc, hmap, Category.assoc, Category.assoc]
  have hφzspan : Ideal.span (Set.range fun k =>
      (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A).restrictScalars ℂ (z k)) = ⊤ :=
    ideal_span_range_algHom_eq_top
      ((Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A).restrictScalars ℂ) hz
  have hφz'span : Ideal.span (Set.range fun k =>
      (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
          Polynomial A →ₐ[A] LaurentPolynomial A)).restrictScalars ℂ (z' k)) = ⊤ :=
    ideal_span_range_algHom_eq_top
      ((LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
          Polynomial A →ₐ[A] LaurentPolynomial A)).restrictScalars ℂ) hz'
  have hchart0image : Spec.map (CommRingCat.ofHom
        ((Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A).restrictScalars ℂ :
          Polynomial A →+* LaurentPolynomial A)) ≫ (p1Chart0 A ≫ inv g ≫ f) =
      projectiveCoordinatePoint (R := ℂ)
        (fun k => (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A).restrictScalars ℂ (z k))
        hφzspan := by
    rw [hpt0]
    exact projectiveCoordinatePoint_map
      ((Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A).restrictScalars ℂ) z hz hφzspan
  have hchart1image : Spec.map (CommRingCat.ofHom
        ((LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A)).restrictScalars ℂ :
          Polynomial A →+* LaurentPolynomial A)) ≫ (p1Chart1 A ≫ inv g ≫ f) =
      projectiveCoordinatePoint (R := ℂ)
        (fun k => (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval
            (LaurentPolynomial.T 1) : Polynomial A →ₐ[A] LaurentPolynomial A)).restrictScalars ℂ
          (z' k)) hφz'span := by
    rw [hpt1]
    exact projectiveCoordinatePoint_map
      ((LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval (LaurentPolynomial.T 1) :
          Polynomial A →ₐ[A] LaurentPolynomial A)).restrictScalars ℂ) z' hz' hφz'span
  have heq : projectiveCoordinatePoint (R := ℂ)
        (fun k => (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A).restrictScalars ℂ (z k)) hφzspan =
      projectiveCoordinatePoint (R := ℂ)
        (fun k => (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval
            (LaurentPolynomial.T 1) : Polynomial A →ₐ[A] LaurentPolynomial A)).restrictScalars ℂ
          (z' k)) hφz'span := by
    rw [← hchart0image, ← hchart1image, hmapC]
  obtain ⟨w, hw⟩ := projective_coordinate_proportional (R := ℂ)
    (fun k => (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.aeval
        (LaurentPolynomial.T 1) : Polynomial A →ₐ[A] LaurentPolynomial A)).restrictScalars ℂ
      (z' k))
    (fun k => (Polynomial.aeval (LaurentPolynomial.T 1) :
            Polynomial A →ₐ[A] LaurentPolynomial A).restrictScalars ℂ (z k))
    hφz'span hφzspan heq.symm
  have hwj : (↑w : LaurentPolynomial A) = LaurentPolynomial.T 1 := by
    have h1 := hw j
    rw [hzjX, hz't, AlgHom.coe_restrictScalars', AlgHom.coe_restrictScalars',
      Polynomial.aeval_X, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      map_one, map_one, mul_one] at h1
    exact h1.symm
  have hcoeff : ∀ k : Fin 6,
      z k = Polynomial.C ((z k).coeff 0) + Polynomial.C ((z k).coeff 1) * Polynomial.X ∧
      z' k = Polynomial.C ((z' k).coeff 0) + Polynomial.C ((z' k).coeff 1) * Polynomial.X ∧
      (z k).coeff 0 = (z' k).coeff 1 ∧ (z k).coeff 1 = (z' k).coeff 0 := by
    intro k
    refine coeff_linear (z k) (z' k) ?_
    have h1 := hw k
    rw [AlgHom.coe_restrictScalars', AlgHom.coe_restrictScalars',
      AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, hφ₀, hφ₀, hwj] at h1
    exact h1
  -- Step 6 (end): the coefficients of z and z' at i and j.
  let a' : Fin 6 → A := fun k => (z k).coeff 0
  let b' : Fin 6 → A := fun k => (z k).coeff 1
  have hzk : ∀ k, z k = Polynomial.C (a' k) + Polynomial.C (b' k) * Polynomial.X :=
    fun k => (hcoeff k).1
  have hz'k : ∀ k, z' k = Polynomial.C (b' k) + Polynomial.C (a' k) * Polynomial.X := by
    intro k
    have h := (hcoeff k).2.1
    rw [← (hcoeff k).2.2.2, ← (hcoeff k).2.2.1] at h
    exact h
  have ha'i : a' i = 1 := by
    have h := hzk i
    rw [hzt] at h
    have h0 := congrArg (fun p : Polynomial A => p.coeff 0) h
    rw [Polynomial.coeff_one, if_pos (rfl : (0:ℕ) = 0)] at h0
    simp at h0
    exact h0.symm
  have hb'i : b' i = 0 := by
    have h := hzk i
    rw [hzt] at h
    have h1 := congrArg (fun p : Polynomial A => p.coeff 1) h
    rw [Polynomial.coeff_one, if_neg (by decide : ¬((1:ℕ) = 0))] at h1
    simp at h1
    exact h1.symm
  have ha'j : a' j = 0 := by
    have h := hzk j
    rw [hzjX] at h
    have h0 := congrArg (fun p : Polynomial A => p.coeff 0) h
    rw [Polynomial.coeff_X, if_neg (by decide : ¬((1:ℕ) = 0))] at h0
    simp at h0
    exact h0.symm
  have hb'j : b' j = 1 := by
    have h := hzk j
    rw [hzjX] at h
    have h1 := congrArg (fun p : Polynomial A => p.coeff 1) h
    rw [Polynomial.coeff_X, if_pos (rfl : (1:ℕ) = 1)] at h1
    simp at h1
    exact h1.symm
  -- Step 7: identify `inv g ≫ f` with the line map and conclude `f = g ≫ l'`.
  obtain ⟨l', hl'⟩ := line_exists a' b' i j ha'i ha'j hb'i hb'j
  have hw0 : Ideal.span (Set.range fun k =>
      (![1, Polynomial.X] : Fin 2 → Polynomial A) 0 * algebraMap A (Polynomial A) (a' k) +
        (![1, Polynomial.X] : Fin 2 → Polynomial A) 1 *
          algebraMap A (Polynomial A) (b' k)) = ⊤ := by
    have hval : (fun k => (![1, Polynomial.X] : Fin 2 → Polynomial A) 0 *
          algebraMap A (Polynomial A) (a' k) +
        (![1, Polynomial.X] : Fin 2 → Polynomial A) 1 *
          algebraMap A (Polynomial A) (b' k)) i = 1 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        one_mul, Polynomial.algebraMap_eq, ha'i, hb'i, map_zero, mul_zero, add_zero,
        map_one]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, hval⟩) isUnit_one
  have hw1 : Ideal.span (Set.range fun k =>
      (![Polynomial.X, 1] : Fin 2 → Polynomial A) 0 * algebraMap A (Polynomial A) (a' k) +
        (![Polynomial.X, 1] : Fin 2 → Polynomial A) 1 *
          algebraMap A (Polynomial A) (b' k)) = ⊤ := by
    have hval : (fun k => (![Polynomial.X, 1] : Fin 2 → Polynomial A) 0 *
          algebraMap A (Polynomial A) (a' k) +
        (![Polynomial.X, 1] : Fin 2 → Polynomial A) 1 *
          algebraMap A (Polynomial A) (b' k)) j = 1 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        one_mul, Polynomial.algebraMap_eq, ha'j, hb'j, map_zero, mul_zero, zero_add,
        map_one]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, hval⟩) isUnit_one
  have h0 : p1Chart0 A ≫ inv g ≫ f = p1Chart0 A ≫ l' := by
    rw [hpt0, p1Chart0_eq A]
    have hzfam : z = fun k =>
        (![1, Polynomial.X] : Fin 2 → Polynomial A) 0 *
            algebraMap A (Polynomial A) (a' k) +
          (![1, Polynomial.X] : Fin 2 → Polynomial A) 1 *
            algebraMap A (Polynomial A) (b' k) := by
      funext k
      rw [hzk k, Polynomial.algebraMap_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        one_mul, Polynomial.X_mul_C]
    exact (projectiveCoordinatePoint_congr z _ hz hw0 hzfam).trans
      (hl' (Polynomial A) ![1, Polynomial.X] hv0 hw0).symm
  have h1 : p1Chart1 A ≫ inv g ≫ f = p1Chart1 A ≫ l' := by
    rw [hpt1, p1Chart1_eq A]
    have hz'fam : z' = fun k =>
        (![Polynomial.X, 1] : Fin 2 → Polynomial A) 0 *
            algebraMap A (Polynomial A) (a' k) +
          (![Polynomial.X, 1] : Fin 2 → Polynomial A) 1 *
            algebraMap A (Polynomial A) (b' k) := by
      funext k
      rw [hz'k k, Polynomial.algebraMap_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        one_mul, Polynomial.X_mul_C]
      ring
    exact (projectiveCoordinatePoint_congr z' _ hz' hw1 hz'fam).trans
      (hl' (Polynomial A) ![Polynomial.X, 1] hv1 hw1).symm
  have hinvfg : inv g ≫ f = l' := p1_hom_ext (inv g ≫ f) l' h0 h1
  have hf' : f = g ≫ l' := by
    rw [← hinvfg, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  -- Step 8: the two sections land on the two standard coordinate points.
  haveI towerAA : IsScalarTower ℂ A A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have eAA : CommRingCat.ofHom (algebraMap A A) = 𝟙 (CommRingCat.of A) := by
    apply CommRingCat.hom_ext
    ext a
    exact Algebra.algebraMap_self_apply a
  have hhxx : σ₀ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A A)) := by
    rw [h₀, eAA, Spec.map_id]
  have hhyy : σ₁ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A A)) := by
    rw [h₁, eAA, Spec.map_id]
  have hv : Ideal.span (Set.range (![1, x j] : Fin 2 → A)) = ⊤ := by
    have h1 : (1 : A) ∈ Ideal.span (Set.range (![1, x j] : Fin 2 → A)) :=
      Ideal.subset_span ⟨0, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hspanx : Ideal.span (Set.range fun l : Fin 2 => if l = 0 then x i else x j) = ⊤ := by
    have hmem : (1 : A) ∈
        Ideal.span (Set.range fun l : Fin 2 => if l = 0 then x i else x j) := by
      have h1 : (fun l : Fin 2 => if l = 0 then x i else x j) 0 = 1 := hxi
      rw [← h1]
      exact Ideal.subset_span ⟨0, rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  have hσ₀g : σ₀ ≫ g = projectiveCoordinatePoint (R := A)
      (fun l : Fin 2 => if l = 0 then x i else x j) hspanx :=
    @projectionMap_rule A inferInstance inferInstance C π f hf i j hcover g hg_restrict
      A inferInstance inferInstance inferInstance towerAA
      σ₀ hhxx x hx hσx hspanx
  have hfunx : (fun l : Fin 2 => if l = 0 then x i else x j) = ![1, x j] := by
    funext l
    fin_cases l
    · show x i = 1
      exact hxi
    · rfl
  have hσ₀g' : σ₀ ≫ g = projectiveCoordinatePoint (R := A) ![1, x j] hv :=
    hσ₀g.trans (projectiveCoordinatePoint_congr _ _ hspanx hv hfunx)
  have key₁ : (↑d⁻¹ : A) * y j + (-(↑d⁻¹ : A) * x j) * y i = 1 := by
    have hd' : (↑d⁻¹ : A) * (y j - x j * y i) = 1 := by
      rw [← hd]
      exact Units.inv_mul d
    calc (↑d⁻¹ : A) * y j + (-(↑d⁻¹ : A) * x j) * y i
        = (↑d⁻¹ : A) * (y j - x j * y i) := by ring
      _ = 1 := hd'
  have hw : Ideal.span (Set.range (![y i, y j] : Fin 2 → A)) = ⊤ := by
    have hmem : (1 : A) ∈ Ideal.span (Set.range (![y i, y j] : Fin 2 → A)) := by
      have e : (1 : A) =
          (↑d⁻¹ : A) * (![y i, y j] 1) + (-(↑d⁻¹ : A) * x j) * (![y i, y j] 0) := by
        show (1 : A) = (↑d⁻¹ : A) * y j + (-(↑d⁻¹ : A) * x j) * y i
        exact key₁.symm
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  have hspan1 : Ideal.span (Set.range fun l : Fin 2 => if l = 0 then y i else y j) = ⊤ := by
    have h00 : (fun l : Fin 2 => if l = 0 then y i else y j) 0 = y i := if_pos rfl
    have h01 : (fun l : Fin 2 => if l = 0 then y i else y j) 1 = y j := if_neg (by decide)
    have hmem : (1 : A) ∈
        Ideal.span (Set.range fun l : Fin 2 => if l = 0 then y i else y j) := by
      rw [← key₁]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, h01⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, h00⟩))
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  have hσ₁g : σ₁ ≫ g = projectiveCoordinatePoint (R := A)
      (fun l : Fin 2 => if l = 0 then y i else y j) hspan1 :=
    @projectionMap_rule A inferInstance inferInstance C π f hf i j hcover g hg_restrict
      A inferInstance inferInstance inferInstance towerAA
      σ₁ hhyy y hy hσy hspan1
  have hfuny : (fun l : Fin 2 => if l = 0 then y i else y j) = ![y i, y j] := by
    funext l
    fin_cases l
    · rfl
    · rfl
  have hσ₁g' : σ₁ ≫ g = projectiveCoordinatePoint (R := A) ![y i, y j] hw :=
    hσ₁g.trans (projectiveCoordinatePoint_congr _ _ hspan1 hw hfuny)
  -- Step 9: the coefficients are those of the given line map.
  have hfamA : (fun k => (![1, x j] : Fin 2 → A) 0 * algebraMap A A (a' k) +
        (![1, x j] : Fin 2 → A) 1 * algebraMap A A (b' k)) =
      fun k => a' k + x j * b' k := by
    funext k
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self_apply, one_mul]
  have hfamB : (fun k => (![y i, y j] : Fin 2 → A) 0 * algebraMap A A (a' k) +
        (![y i, y j] : Fin 2 → A) 1 * algebraMap A A (b' k)) =
      fun k => y i * a' k + y j * b' k := by
    funext k
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self_apply]
  have hwA0 : Ideal.span (Set.range fun k => (![1, x j] : Fin 2 → A) 0 * algebraMap A A (a' k) +
        (![1, x j] : Fin 2 → A) 1 * algebraMap A A (b' k)) = ⊤ := by
    have hval : (fun k => (![1, x j] : Fin 2 → A) 0 * algebraMap A A (a' k) +
        (![1, x j] : Fin 2 → A) 1 * algebraMap A A (b' k)) i = 1 := by
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self_apply, ha'i, hb'i]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, hval⟩) isUnit_one
  have hwB0 : Ideal.span (Set.range fun k => (![y i, y j] : Fin 2 → A) 0 * algebraMap A A (a' k) +
        (![y i, y j] : Fin 2 → A) 1 * algebraMap A A (b' k)) = ⊤ := by
    have hi : (fun k => (![y i, y j] : Fin 2 → A) 0 * algebraMap A A (a' k) +
        (![y i, y j] : Fin 2 → A) 1 * algebraMap A A (b' k)) i = y i := by
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self_apply, ha'i, hb'i]
    have hj : (fun k => (![y i, y j] : Fin 2 → A) 0 * algebraMap A A (a' k) +
        (![y i, y j] : Fin 2 → A) 1 * algebraMap A A (b' k)) j = y j := by
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self_apply, ha'j, hb'j]
    apply top_unique
    rw [← hw]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · show y i ∈ Ideal.span (Set.range fun k => (![y i, y j] : Fin 2 → A) 0 *
          algebraMap A A (a' k) + (![y i, y j] : Fin 2 → A) 1 * algebraMap A A (b' k))
      exact Ideal.subset_span ⟨i, hi⟩
    · show y j ∈ Ideal.span (Set.range fun k => (![y i, y j] : Fin 2 → A) 0 *
          algebraMap A A (a' k) + (![y i, y j] : Fin 2 → A) 1 * algebraMap A A (b' k))
      exact Ideal.subset_span ⟨j, hj⟩
  have hwA'' : Ideal.span (Set.range fun k => a' k + x j * b' k) = ⊤ := by
    have hval : (fun k => a' k + x j * b' k) i = 1 := by
      show a' i + x j * b' i = 1
      rw [ha'i, hb'i, mul_zero, add_zero]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, hval⟩) isUnit_one
  have hwB'' : Ideal.span (Set.range fun k => y i * a' k + y j * b' k) = ⊤ := by
    have hi : (fun k => y i * a' k + y j * b' k) i = y i := by
      show y i * a' i + y j * b' i = y i
      rw [ha'i, hb'i, mul_one, mul_zero, add_zero]
    have hj : (fun k => y i * a' k + y j * b' k) j = y j := by
      show y i * a' j + y j * b' j = y j
      rw [ha'j, hb'j, mul_zero, zero_add, mul_one]
    apply top_unique
    rw [← hw]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · show y i ∈ Ideal.span (Set.range fun k => y i * a' k + y j * b' k)
      exact Ideal.subset_span ⟨i, hi⟩
    · show y j ∈ Ideal.span (Set.range fun k => y i * a' k + y j * b' k)
      exact Ideal.subset_span ⟨j, hj⟩
  have hσ₀f : σ₀ ≫ f = (σ₀ ≫ g) ≫ l' := by rw [hf', Category.assoc]
  rw [hσ₀g'] at hσ₀f
  have hpx : σ₀ ≫ f =
      projectiveCoordinatePoint (R := ℂ) (fun k => a' k + x j * b' k) hwA'' := by
    rw [hσ₀f, hl' A ![1, x j] hv hwA0]
    exact projectiveCoordinatePoint_congr _ _ hwA0 hwA'' hfamA
  have hxpoint : projectiveCoordinatePoint (R := ℂ) x hx =
      projectiveCoordinatePoint (R := ℂ) (fun k => a' k + x j * b' k) hwA'' :=
    hσx.symm.trans hpx
  have hx_eq : x = fun k => a' k + x j * b' k :=
    projectiveCoordinatePoint_eq_of_eq_at x _ hx hwA'' i hxi
      (by show a' i + x j * b' i = 1; rw [ha'i, hb'i, mul_zero, add_zero])
      hxpoint
  have hσ₁f : σ₁ ≫ f = (σ₁ ≫ g) ≫ l' := by rw [hf', Category.assoc]
  rw [hσ₁g'] at hσ₁f
  have hpy : σ₁ ≫ f =
      projectiveCoordinatePoint (R := ℂ) (fun k => y i * a' k + y j * b' k) hwB'' := by
    rw [hσ₁f, hl' A ![y i, y j] hw hwB0]
    exact projectiveCoordinatePoint_congr _ _ hwB0 hwB'' hfamB
  have hypoint : projectiveCoordinatePoint (R := ℂ) y hy =
      projectiveCoordinatePoint (R := ℂ) (fun k => y i * a' k + y j * b' k) hwB'' :=
    hσy.symm.trans hpy
  obtain ⟨u, hu⟩ := projective_coordinate_proportional y
    (fun k => y i * a' k + y j * b' k) hy hwB'' hypoint
  have hui : y i = (u : A) * y i := by
    have h := hu i
    rw [ha'i, hb'i] at h
    simpa using h
  have huj : y j = (u : A) * y j := by
    have h := hu j
    rw [ha'j, hb'j] at h
    simpa using h
  have hud : (u : A) = 1 := by
    have hd' : (↑d⁻¹ : A) * (y j - x j * y i) = 1 := by
      rw [← hd]
      exact Units.inv_mul d
    have h4 : (u : A) * ((↑d⁻¹ : A) * (y j - x j * y i)) =
        (↑d⁻¹ : A) * (y j - x j * y i) := by
      linear_combination -(↑d⁻¹ : A) * huj + (↑d⁻¹ : A) * x j * hui
    rwa [hd', mul_one] at h4
  have hy' : ∀ k, y k = y i * a' k + y j * b' k := by
    intro k
    have h := hu k
    rw [hud, one_mul] at h
    exact h.symm
  have hb' : ∀ k, b' k = (↑d⁻¹ : A) * (y k - y i * x k) := by
    intro k
    have hx_eq : x k = a' k + x j * b' k := congrFun hx_eq k
    have h1 : y k - y i * x k = (y j - x j * y i) * b' k := by
      rw [hy' k, hx_eq]
      ring
    have hd' : (↑d⁻¹ : A) * (y j - x j * y i) = 1 := by
      rw [← hd]
      exact Units.inv_mul d
    calc b' k = (↑d⁻¹ : A) * (y j - x j * y i) * b' k := by rw [hd', one_mul]
      _ = (↑d⁻¹ : A) * ((y j - x j * y i) * b' k) := by rw [mul_assoc]
      _ = (↑d⁻¹ : A) * (y k - y i * x k) := by rw [← h1]
  have ha' : ∀ k, a' k = x k - x j * ((↑d⁻¹ : A) * (y k - y i * x k)) := by
    intro k
    have hx_eq : x k = a' k + x j * b' k := congrFun hx_eq k
    rw [hb' k] at hx_eq
    linear_combination -hx_eq
  -- Step 10: the given joining line equals the line map from the coefficients.
  have ha_eq : a' = fun k => x k - x j * ((↑d⁻¹ : A) * (y k - y i * x k)) := funext ha'
  have hb_eq : b' = fun k => (↑d⁻¹ : A) * (y k - y i * x k) := funext hb'
  have hai : (fun k => x k - x j * ((↑d⁻¹ : A) * (y k - y i * x k))) i = 1 :=
    (ha' i).symm.trans ha'i
  have haj : (fun k => x k - x j * ((↑d⁻¹ : A) * (y k - y i * x k))) j = 0 :=
    (ha' j).symm.trans ha'j
  have hbi : (fun k => (↑d⁻¹ : A) * (y k - y i * x k)) i = 0 :=
    (hb' i).symm.trans hb'i
  have hbj : (fun k => (↑d⁻¹ : A) * (y k - y i * x k)) j = 1 :=
    (hb' j).symm.trans hb'j
  rw [ha_eq, hb_eq] at hl'
  have hlic : l = l' :=
    line_unique _ _ i j hai haj hbi hbj hl hl'
  have hf'' : f = g ≫ l := by rw [hf', hlic]
  refine ⟨asIso g, ?_, ?_, hv, hw, ?_, ?_⟩
  · rw [asIso_hom]
    exact hg_base
  · rw [hf'', asIso_hom]
  · rw [asIso_hom]
    exact hσ₀g'
  · rw [asIso_hom]
    exact hσ₁g'

end HodgeAtoms
