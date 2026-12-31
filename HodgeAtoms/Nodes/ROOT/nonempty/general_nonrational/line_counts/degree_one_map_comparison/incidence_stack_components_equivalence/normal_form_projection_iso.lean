module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.iso_of_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.ProjCharts
import StacksFrontier.RingTheory.HomogeneousLocalization.AwayDirectLimit

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The projection map to the projective line constructed from the chart data of the normal form
is an isomorphism whenever the family has the fibre property. -/
theorem normalFormProjectionIsIso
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
    (g : C ⟶ P1 A)
    (hg_base : g ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) = π)
    (hcover : curveChartOpen f i ⊔ curveChartOpen f j = ⊤)
    (hg_restrict : ∀ (V : C.affineOpens) (r : Fin 2)
      (hV : V.1 ≤ curveChartOpen f (normalFormChartCoord i j r)),
      V.1.ι ≫ g = affineChartMap π f hf V i j r hV) :
    IsIso g := by
  classical
  let q : P1 A ⟶ Spec (CommRingCat.of A) :=
    ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))
  have hgq : g ≫ q = π := hg_base
  haveI : LocallyOfFinitePresentation (g ≫ q) := by
    rw [hgq]
    infer_instance
  haveI : Flat (g ≫ q) := by
    rw [hgq]
    infer_instance
  haveI : LocallyOfFiniteType q := by
    haveI : IsProper q := inferInstance
    exact IsProper.toLocallyOfFiniteType
  refine isIso_of_isIso_fiberHom g q ?_
  intro s
  let K := (Spec (CommRingCat.of A)).residueField s
  let φA : A →+* K :=
    (Spec.preimage ((Spec (CommRingCat.of A)).fromSpecResidueField s)).hom
  letI : Algebra A K := φA.toAlgebra
  letI : Algebra ℂ K := ((algebraMap A K).comp (algebraMap ℂ A)).toAlgebra
  haveI : IsScalarTower ℂ A K := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  let t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A K))
  have hk : (Spec (CommRingCat.of A)).fromSpecResidueField s = t := by
    change (Spec (CommRingCat.of A)).fromSpecResidueField s =
      Spec.map (CommRingCat.ofHom (algebraMap A K))
    have hpre : CommRingCat.ofHom (algebraMap A K) =
        Spec.preimage ((Spec (CommRingCat.of A)).fromSpecResidueField s) := by
      refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
      rfl
    rw [hpre, Spec.map_preimage]
  obtain ⟨e, he, htw⟩ := hfib K t
  let h' : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ P5 :=
    e.inv ≫ pullback.fst π t ≫ f
  have hh' : e.hom ≫ h' = pullback.fst π t ≫ f := by
    dsimp only [h']
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  obtain ⟨α, β, hαβ⟩ := linear_forms_of_fibreIso π f hf K e he htw
  have hlinK : ∀ (v : Fin 2 → K) (hv : Ideal.span (Set.range v) = ⊤),
      Ideal.span (Set.range fun k => v 0 * α k + v 1 * β k) = ⊤ ∧
        ∀ (hw : Ideal.span (Set.range fun k => v 0 * α k + v 1 * β k) = ⊤),
          projectiveCoordinatePoint (R := K) v hv ≫
              (projectiveSpaceProjIso (Fin 2) K).inv ≫ h' =
            projectiveCoordinatePoint (R := ℂ)
              (fun k => v 0 * α k + v 1 * β k) hw := by
    intro v hv
    have h := hαβ K v hv
    simpa [h'] using h
  have hdet : α i * β j - α j * β i ≠ 0 :=
    field_fibre_minor_ne_zero π f K e he h' hh' α β hlinK σ₀ σ₁ h₀ h₁
      x y hx hy hσx hσy i j hxi d hd
  let sourceIso : (g ≫ q).fiber s ≅ pullback π t :=
    pullback.congrHom hgq hk
  let targetEqIso : q.fiber s ≅ pullback q t :=
    pullback.congrHom (rfl : q = q) hk
  let BC : pullback q t ≅ P1 K := projectiveLineBaseChangeIso (A := A) (K := K)
  let targetIso : q.fiber s ≅ P1 K := targetEqIso.trans BC
  let T : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≅ P1 K :=
    projectiveSpaceProjIso (Fin 2) K
  let F_s := Stacks.Flatness.fiberHom g q s
  let φ : pullback π t ⟶ P1 K := sourceIso.inv ≫ F_s ≫ targetIso.hom
  let m : P1 K ⟶ P1 K := T.inv ≫ e.inv ≫ φ
  let toBaseK : P1 K ⟶ Spec (CommRingCat.of K) :=
    ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K))
  have hT_toBase : T.inv ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
      toBaseK := by
    have hbase : T.hom ≫ toBaseK = Proj.projToSpec (Fin 2) K :=
      projectiveSpaceProjIso_hom_toBase (Fin 2) K
    have hbase' : T.hom ≫ toBaseK =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) := by
      rw [hbase]
      simp [Proj.projToSpec, Proj.toSpecCoeff_def]
    calc
      T.inv ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K)
          = T.inv ≫ (T.hom ≫ toBaseK) := by rw [hbase']
      _ = (T.inv ≫ T.hom) ≫ toBaseK := by rw [Category.assoc]
      _ = toBaseK := by rw [Iso.inv_hom_id, Category.id_comp]
  have he_inv_snd : e.inv ≫ pullback.snd π t =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) := by
    calc
      e.inv ≫ pullback.snd π t =
          e.inv ≫ (e.hom ≫
            Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K)) := by rw [he]
      _ = (e.inv ≫ e.hom) ≫
            Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) := by
            rw [Category.assoc]
      _ = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) := by
            rw [Iso.inv_hom_id, Category.id_comp]
  have hBC_toBase : BC.hom ≫ toBaseK = pullback.snd q t := by
    exact projectiveLineBaseChangeIso_hom_toBase (A := A) (K := K)
  have hBC_inv_snd : BC.inv ≫ pullback.snd q t = toBaseK := by
    calc
      BC.inv ≫ pullback.snd q t = BC.inv ≫ (BC.hom ≫ toBaseK) := by rw [hBC_toBase]
      _ = (BC.inv ≫ BC.hom) ≫ toBaseK := by rw [Category.assoc]
      _ = toBaseK := by rw [Iso.inv_hom_id, Category.id_comp]
  have htargetEq_fst : targetEqIso.hom ≫ pullback.fst q t = q.fiberι s := by
    dsimp only [targetEqIso, pullback.congrHom, CategoryTheory.Limits.pullback.map]
    erw [pullback.lift_fst]
    simp [Scheme.Hom.fiberι]
    rfl
  have htargetEq_snd : targetEqIso.hom ≫ pullback.snd q t =
      q.fiberToSpecResidueField s := by
    dsimp only [targetEqIso, pullback.congrHom, CategoryTheory.Limits.pullback.map]
    erw [pullback.lift_snd]
    simp [Scheme.Hom.fiberToSpecResidueField]
    rfl
  have hsource_fst : sourceIso.hom ≫ pullback.fst π t = (g ≫ q).fiberι s := by
    dsimp only [sourceIso, pullback.congrHom, CategoryTheory.Limits.pullback.map]
    erw [pullback.lift_fst]
    simp [Scheme.Hom.fiberι]
    rfl
  have hsource_snd : sourceIso.hom ≫ pullback.snd π t =
      (g ≫ q).fiberToSpecResidueField s := by
    dsimp only [sourceIso, pullback.congrHom, CategoryTheory.Limits.pullback.map]
    erw [pullback.lift_snd]
    simp [Scheme.Hom.fiberToSpecResidueField]
    rfl
  have hsource_inv_fst : sourceIso.inv ≫ (g ≫ q).fiberι s =
      pullback.fst π t := by
    calc
      sourceIso.inv ≫ (g ≫ q).fiberι s =
          sourceIso.inv ≫ (sourceIso.hom ≫ pullback.fst π t) := by rw [hsource_fst]
      _ = (sourceIso.inv ≫ sourceIso.hom) ≫ pullback.fst π t := by rw [Category.assoc]
      _ = pullback.fst π t := by rw [Iso.inv_hom_id, Category.id_comp]
  have hsource_inv_snd : sourceIso.inv ≫ (g ≫ q).fiberToSpecResidueField s =
      pullback.snd π t := by
    calc
      sourceIso.inv ≫ (g ≫ q).fiberToSpecResidueField s =
          sourceIso.inv ≫ (sourceIso.hom ≫ pullback.snd π t) := by rw [hsource_snd]
      _ = (sourceIso.inv ≫ sourceIso.hom) ≫ pullback.snd π t := by rw [Category.assoc]
      _ = pullback.snd π t := by rw [Iso.inv_hom_id, Category.id_comp]
  have htarget_toBase : targetIso.hom ≫ toBaseK =
      q.fiberToSpecResidueField s := by
    dsimp only [targetIso]
    calc
      (targetEqIso.hom ≫ BC.hom) ≫ toBaseK
          = targetEqIso.hom ≫ (BC.hom ≫ toBaseK) := by rw [Category.assoc]
      _ = targetEqIso.hom ≫ pullback.snd q t := by rw [hBC_toBase]
      _ = q.fiberToSpecResidueField s := htargetEq_snd
  have htarget_inv_fst : targetIso.hom ≫ BC.inv ≫ pullback.fst q t =
      q.fiberι s := by
    dsimp only [targetIso]
    calc
      (targetEqIso.hom ≫ BC.hom) ≫ BC.inv ≫ pullback.fst q t
          = targetEqIso.hom ≫ ((BC.hom ≫ BC.inv) ≫ pullback.fst q t) := by
              simp only [Category.assoc]
      _ = targetEqIso.hom ≫ pullback.fst q t := by
            rw [Iso.hom_inv_id, Category.id_comp]
      _ = q.fiberι s := htargetEq_fst
  have m_toBase : m ≫ toBaseK = toBaseK := by
    calc
      m ≫ toBaseK = T.inv ≫ e.inv ≫ sourceIso.inv ≫ F_s ≫
          (targetIso.hom ≫ toBaseK) := by
            dsimp only [m, φ]
            simp only [Category.assoc]
      _ = T.inv ≫ e.inv ≫ sourceIso.inv ≫ F_s ≫ q.fiberToSpecResidueField s := by
            rw [htarget_toBase]
      _ = T.inv ≫ e.inv ≫ sourceIso.inv ≫
          (F_s ≫ q.fiberToSpecResidueField s) := by simp only [Category.assoc]
      _ = T.inv ≫ e.inv ≫ sourceIso.inv ≫
          (g ≫ q).fiberToSpecResidueField s := by
            rw [Stacks.Flatness.fiberHom_fiberToSpecResidueField]
      _ = T.inv ≫ e.inv ≫ pullback.snd π t := by
            rw [hsource_inv_snd]
      _ = T.inv ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) := by
            rw [he_inv_snd]
      _ = toBaseK := hT_toBase
  have span_linear_forms_top : ∀ {K' : Type} [Field K'] (a b c e : K'),
      a * e - b * c ≠ 0 →
      Ideal.span (Set.range fun l : Fin 2 =>
        if l = 0 then algebraMap K' (Polynomial K') a +
            Polynomial.X * algebraMap K' (Polynomial K') b
        else algebraMap K' (Polynomial K') c +
            Polynomial.X * algebraMap K' (Polynomial K') e) = ⊤ := by
    intro K' _ a b c e h
    set det : K' := a * e - b * c with hdetdef
    have hdet' : det ≠ 0 := h
    refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
    have hmem0 : (algebraMap K' (Polynomial K') a +
        Polynomial.X * algebraMap K' (Polynomial K') b) ∈
        Ideal.span (Set.range fun l : Fin 2 =>
          if l = 0 then algebraMap K' (Polynomial K') a +
              Polynomial.X * algebraMap K' (Polynomial K') b
          else algebraMap K' (Polynomial K') c +
              Polynomial.X * algebraMap K' (Polynomial K') e) :=
      Ideal.subset_span ⟨0, by simp⟩
    have hmem1 : (algebraMap K' (Polynomial K') c +
        Polynomial.X * algebraMap K' (Polynomial K') e) ∈
        Ideal.span (Set.range fun l : Fin 2 =>
          if l = 0 then algebraMap K' (Polynomial K') a +
              Polynomial.X * algebraMap K' (Polynomial K') b
          else algebraMap K' (Polynomial K') c +
              Polynomial.X * algebraMap K' (Polynomial K') e) :=
      Ideal.subset_span ⟨1, by simp⟩
    let u : K' := e * det⁻¹
    let v : K' := -(b * det⁻¹)
    have huvα : u * a + v * c = 1 := by
      dsimp only [u, v]
      field_simp [hdet']
      ring
    have huvβ : u * b + v * e = 0 := by
      dsimp only [u, v]
      field_simp [hdet']
      ring
    have hmem : algebraMap K' (Polynomial K') u *
          (algebraMap K' (Polynomial K') a +
            Polynomial.X * algebraMap K' (Polynomial K') b) +
        algebraMap K' (Polynomial K') v *
          (algebraMap K' (Polynomial K') c +
            Polynomial.X * algebraMap K' (Polynomial K') e) = 1 := by
      have hcalc : algebraMap K' (Polynomial K') u *
            (algebraMap K' (Polynomial K') a +
              Polynomial.X * algebraMap K' (Polynomial K') b) +
          algebraMap K' (Polynomial K') v *
            (algebraMap K' (Polynomial K') c +
              Polynomial.X * algebraMap K' (Polynomial K') e) =
          algebraMap K' (Polynomial K') (u * a + v * c) +
            Polynomial.X * algebraMap K' (Polynomial K') (u * b + v * e) := by
        simp only [map_add, map_mul]
        ring
      rw [hcalc, huvα, huvβ, map_one, map_zero, mul_zero, add_zero]
    have hsum := Ideal.add_mem _
      (Ideal.mul_mem_left _ (algebraMap K' (Polynomial K') u) hmem0)
      (Ideal.mul_mem_left _ (algebraMap K' (Polynomial K') v) hmem1)
    rwa [hmem] at hsum
  have chartPoint : ∀ (v : Fin 2 → Polynomial K)
      (hv : Ideal.span (Set.range v) = ⊤)
      (hij : Ideal.span (Set.range fun l : Fin 2 =>
        if l = 0 then v 0 * algebraMap K (Polynomial K) (α i) +
            v 1 * algebraMap K (Polynomial K) (β i)
        else v 0 * algebraMap K (Polynomial K) (α j) +
            v 1 * algebraMap K (Polynomial K) (β j)) = ⊤),
      projectiveCoordinatePoint (R := K) v hv ≫ m =
        projectiveCoordinatePoint (R := K)
          (fun l : Fin 2 =>
            if l = 0 then v 0 * algebraMap K (Polynomial K) (α i) +
                v 1 * algebraMap K (Polynomial K) (β i)
            else v 0 * algebraMap K (Polynomial K) (α j) +
                v 1 * algebraMap K (Polynomial K) (β j)) hij := by
    intro v hv hij
    let z : Fin 6 → Polynomial K := fun k =>
      v 0 * algebraMap K (Polynomial K) (α k) +
        v 1 * algebraMap K (Polynomial K) (β k)
    have hlin := hαβ (Polynomial K) v hv
    have hz : Ideal.span (Set.range z) = ⊤ := by
      simpa only [z] using hlin.1
    let c : Spec (CommRingCat.of (Polynomial K)) ⟶ P1 K :=
      projectiveCoordinatePoint (R := K) v hv
    let h_c : Spec (CommRingCat.of (Polynomial K)) ⟶ C :=
      c ≫ T.inv ≫ e.inv ≫ pullback.fst π t
    have h_c_f : h_c ≫ f = projectiveCoordinatePoint (R := ℂ) z hz := by
      have hpt : c ≫ T.inv ≫ h' = projectiveCoordinatePoint (R := ℂ) z hz := by
        simpa only [c, T, h', z] using hlin.2 hz
      calc
        h_c ≫ f = c ≫ T.inv ≫ (e.inv ≫ pullback.fst π t ≫ f) := by
              dsimp only [h_c]
              simp only [Category.assoc]
        _ = c ≫ T.inv ≫ h' := by dsimp only [h']
        _ = projectiveCoordinatePoint (R := ℂ) z hz := hpt
    have h_c_base : h_c ≫ π =
        Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial K))) := by
      have hpt : c ≫ toBaseK =
          Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
        simpa only [toBaseK, c] using
          projectiveCoordinatePoint_toBase (R := K) (A := Polynomial K) v hv
      calc
        h_c ≫ π = c ≫ T.inv ≫ e.inv ≫ (pullback.fst π t ≫ π) := by
              dsimp only [h_c]
              simp only [Category.assoc]
        _ = c ≫ T.inv ≫ e.inv ≫ (pullback.snd π t ≫ t) := by
              rw [pullback.condition]
        _ = c ≫ T.inv ≫ (e.inv ≫ pullback.snd π t) ≫ t := by
              simp only [Category.assoc]
        _ = c ≫ (T.inv ≫ Proj.toSpecCoeff
              (MvPolynomial.homogeneousSubmodule (Fin 2) K)) ≫ t := by
              rw [he_inv_snd]
              simp only [Category.assoc]
        _ = c ≫ (toBaseK ≫ t) := by
              rw [hT_toBase]
        _ = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) ≫ t := by
              rw [← Category.assoc, hpt]
        _ = Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial K))) := by
              change Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) ≫
                Spec.map (CommRingCat.ofHom (algebraMap A K)) = _
              rw [← Spec.map_comp]
              congr 1
    let pair : Fin 2 → Polynomial K := fun l => if l = 0 then z i else z j
    have hpair : Ideal.span (Set.range pair) = ⊤ := by
      simpa only [pair, z] using hij
    have h_cg : h_c ≫ g = projectiveCoordinatePoint (R := A) pair hpair := by
      have h := projectionMap_rule π f hf i j hcover g hg_restrict h_c h_c_base
        z hz h_c_f hij
      simpa only [pair] using h
    have h_fst : ((c ≫ m) ≫ BC.inv) ≫ pullback.fst q t =
        projectiveCoordinatePoint (R := A) pair hpair := by
      calc
        ((c ≫ m) ≫ BC.inv) ≫ pullback.fst q t
            = c ≫ m ≫ (BC.inv ≫ pullback.fst q t) := by simp only [Category.assoc]
        _ = c ≫ T.inv ≫ e.inv ≫ sourceIso.inv ≫ F_s ≫
              (targetIso.hom ≫ BC.inv ≫ pullback.fst q t) := by
              dsimp only [m, φ]
              simp only [Category.assoc]
        _ = c ≫ T.inv ≫ e.inv ≫ sourceIso.inv ≫ F_s ≫ q.fiberι s := by
              rw [htarget_inv_fst]
        _ = c ≫ T.inv ≫ e.inv ≫ sourceIso.inv ≫
              (F_s ≫ q.fiberι s) := by simp only [Category.assoc]
        _ = c ≫ T.inv ≫ e.inv ≫ sourceIso.inv ≫
              ((g ≫ q).fiberι s ≫ g) := by
              rw [Stacks.Flatness.fiberHom_fiberι]
        _ = c ≫ T.inv ≫ e.inv ≫
              (sourceIso.inv ≫ (g ≫ q).fiberι s) ≫ g := by
              simp only [Category.assoc]
        _ = c ≫ T.inv ≫ e.inv ≫ pullback.fst π t ≫ g := by
              rw [hsource_inv_fst]
        _ = h_c ≫ g := by
              dsimp only [h_c]
              simp only [Category.assoc]
        _ = projectiveCoordinatePoint (R := A) pair hpair := h_cg
    have h_snd : ((c ≫ m) ≫ BC.inv) ≫ pullback.snd q t =
        Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
      calc
        ((c ≫ m) ≫ BC.inv) ≫ pullback.snd q t
            = c ≫ m ≫ (BC.inv ≫ pullback.snd q t) := by simp only [Category.assoc]
        _ = c ≫ m ≫ toBaseK := by rw [hBC_inv_snd]
        _ = c ≫ (m ≫ toBaseK) := by rw [Category.assoc]
        _ = c ≫ toBaseK := by rw [m_toBase]
        _ = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) :=
              projectiveCoordinatePoint_toBase (R := K) (A := Polynomial K) v hv
    let b : Spec (CommRingCat.of (Polynomial K)) ⟶ pullback q t :=
      (c ≫ m) ≫ BC.inv
    have hb : b ≫ BC.hom = projectiveCoordinatePoint (R := K) pair hpair := by
      have h := projectiveCoordinatePoint_baseChange_lift (A := A) (K := K)
        (B := Polynomial K) pair hpair b h_fst h_snd
      simpa only [BC] using h
    have hbm : b ≫ BC.hom = c ≫ m := by
      dsimp only [b]
      simp only [Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]
    have hconcl : c ≫ m = projectiveCoordinatePoint (R := K) pair hpair := by
      rw [← hbm, hb]
    simpa only [c, pair, z] using hconcl
  have hv0 : Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial K)) = ⊤ := by
    have h1 : (1 : Polynomial K) ∈
        Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial K)) :=
      Ideal.subset_span ⟨0, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hv1 : Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial K)) = ⊤ := by
    have h1 : (1 : Polynomial K) ∈
        Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial K)) :=
      Ideal.subset_span ⟨1, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hij0 : Ideal.span (Set.range fun l : Fin 2 =>
      if l = 0 then (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 *
          algebraMap K (Polynomial K) (α i) +
        (![1, Polynomial.X] : Fin 2 → Polynomial K) 1 *
          algebraMap K (Polynomial K) (β i)
      else (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 *
          algebraMap K (Polynomial K) (α j) +
        (![1, Polynomial.X] : Fin 2 → Polynomial K) 1 *
          algebraMap K (Polynomial K) (β j)) = ⊤ := by
    have hdet0 : α i * β j - β i * α j ≠ 0 := by
      have hcomm : β i * α j = α j * β i := mul_comm _ _
      rw [hcomm]
      exact hdet
    have h := span_linear_forms_top (K' := K) (α i) (β i) (α j) (β j) hdet0
    have hfun : (fun l : Fin 2 =>
        if l = 0 then (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 *
            algebraMap K (Polynomial K) (α i) +
          (![1, Polynomial.X] : Fin 2 → Polynomial K) 1 *
            algebraMap K (Polynomial K) (β i)
        else (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 *
            algebraMap K (Polynomial K) (α j) +
          (![1, Polynomial.X] : Fin 2 → Polynomial K) 1 *
            algebraMap K (Polynomial K) (β j)) =
        (fun l : Fin 2 =>
          if l = 0 then algebraMap K (Polynomial K) (α i) +
              Polynomial.X * algebraMap K (Polynomial K) (β i)
          else algebraMap K (Polynomial K) (α j) +
              Polynomial.X * algebraMap K (Polynomial K) (β j)) := by
      funext l
      fin_cases l <;> simp [Polynomial.algebraMap_eq] <;> ring
    rw [hfun]
    exact h
  have hij1 : Ideal.span (Set.range fun l : Fin 2 =>
      if l = 0 then (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 *
          algebraMap K (Polynomial K) (α i) +
        (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1 *
          algebraMap K (Polynomial K) (β i)
      else (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 *
          algebraMap K (Polynomial K) (α j) +
        (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1 *
          algebraMap K (Polynomial K) (β j)) = ⊤ := by
    have hdet' : β i * α j - α i * β j ≠ 0 := by
      intro h0
      apply hdet
      linear_combination -h0
    have h := span_linear_forms_top (K' := K) (β i) (α i) (β j) (α j) hdet'
    have hfun : (fun l : Fin 2 =>
        if l = 0 then (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 *
            algebraMap K (Polynomial K) (α i) +
          (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1 *
            algebraMap K (Polynomial K) (β i)
        else (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 *
            algebraMap K (Polynomial K) (α j) +
          (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1 *
            algebraMap K (Polynomial K) (β j)) =
        (fun l : Fin 2 =>
          if l = 0 then algebraMap K (Polynomial K) (β i) +
              Polynomial.X * algebraMap K (Polynomial K) (α i)
          else algebraMap K (Polynomial K) (β j) +
              Polynomial.X * algebraMap K (Polynomial K) (α j)) := by
      funext l
      fin_cases l <;> simp [Polynomial.algebraMap_eq] <;> ring
    rw [hfun]
    exact h
  have hdetM : α i * β j - β i * α j ≠ 0 := by
    have hcomm : β i * α j = α j * β i := mul_comm _ _
    rw [hcomm]
    exact hdet
  obtain ⟨eM, heMbase, heM⟩ :=
    p1MatrixIso (K := K) (α i) (β i) (α j) (β j) hdetM
  have hunit0 : Ideal.span (Set.range fun k : Fin 2 =>
      if k = 0 then algebraMap K (Polynomial K) (α i) *
            (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 +
          algebraMap K (Polynomial K) (β i) *
            (![1, Polynomial.X] : Fin 2 → Polynomial K) 1
      else algebraMap K (Polynomial K) (α j) *
            (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 +
          algebraMap K (Polynomial K) (β j) *
            (![1, Polynomial.X] : Fin 2 → Polynomial K) 1) = ⊤ := by
    have hfun : (fun k : Fin 2 =>
        if k = 0 then algebraMap K (Polynomial K) (α i) *
              (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 +
            algebraMap K (Polynomial K) (β i) *
              (![1, Polynomial.X] : Fin 2 → Polynomial K) 1
        else algebraMap K (Polynomial K) (α j) *
              (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 +
            algebraMap K (Polynomial K) (β j) *
              (![1, Polynomial.X] : Fin 2 → Polynomial K) 1) =
        (fun l : Fin 2 =>
          if l = 0 then (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 *
              algebraMap K (Polynomial K) (α i) +
            (![1, Polynomial.X] : Fin 2 → Polynomial K) 1 *
              algebraMap K (Polynomial K) (β i)
          else (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 *
              algebraMap K (Polynomial K) (α j) +
            (![1, Polynomial.X] : Fin 2 → Polynomial K) 1 *
              algebraMap K (Polynomial K) (β j)) := by
      funext l
      fin_cases l <;> ring
    rw [hfun]
    exact hij0
  have hunit1 : Ideal.span (Set.range fun k : Fin 2 =>
      if k = 0 then algebraMap K (Polynomial K) (α i) *
            (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 +
          algebraMap K (Polynomial K) (β i) *
            (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1
      else algebraMap K (Polynomial K) (α j) *
            (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 +
          algebraMap K (Polynomial K) (β j) *
            (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1) = ⊤ := by
    have hfun : (fun k : Fin 2 =>
        if k = 0 then algebraMap K (Polynomial K) (α i) *
              (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 +
            algebraMap K (Polynomial K) (β i) *
              (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1
        else algebraMap K (Polynomial K) (α j) *
              (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 +
            algebraMap K (Polynomial K) (β j) *
              (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1) =
        (fun l : Fin 2 =>
          if l = 0 then (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 *
              algebraMap K (Polynomial K) (α i) +
            (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1 *
              algebraMap K (Polynomial K) (β i)
          else (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 *
              algebraMap K (Polynomial K) (α j) +
            (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1 *
              algebraMap K (Polynomial K) (β j)) := by
      funext l
      fin_cases l <;> ring
    rw [hfun]
    exact hij1
  have hc0 : p1Chart0 K ≫ m = p1Chart0 K ≫ eM.hom := by
    let v0 : Fin 2 → Polynomial K := ![1, Polynomial.X]
    let f0 : Fin 2 → Polynomial K := fun l =>
      if l = 0 then v0 0 * algebraMap K (Polynomial K) (α i) +
          v0 1 * algebraMap K (Polynomial K) (β i)
      else v0 0 * algebraMap K (Polynomial K) (α j) +
          v0 1 * algebraMap K (Polynomial K) (β j)
    let g0 : Fin 2 → Polynomial K := fun k =>
      if k = 0 then algebraMap K (Polynomial K) (α i) * v0 0 +
          algebraMap K (Polynomial K) (β i) * v0 1
      else algebraMap K (Polynomial K) (α j) * v0 0 +
          algebraMap K (Polynomial K) (β j) * v0 1
    have hf0 : f0 = fun l : Fin 2 =>
        if l = 0 then (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 *
            algebraMap K (Polynomial K) (α i) +
          (![1, Polynomial.X] : Fin 2 → Polynomial K) 1 *
            algebraMap K (Polynomial K) (β i)
        else (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 *
            algebraMap K (Polynomial K) (α j) +
          (![1, Polynomial.X] : Fin 2 → Polynomial K) 1 *
            algebraMap K (Polynomial K) (β j) := by
      funext l; fin_cases l <;> rfl
    have hg0 : g0 = fun k : Fin 2 =>
        if k = 0 then algebraMap K (Polynomial K) (α i) *
              (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 +
            algebraMap K (Polynomial K) (β i) *
              (![1, Polynomial.X] : Fin 2 → Polynomial K) 1
        else algebraMap K (Polynomial K) (α j) *
              (![1, Polynomial.X] : Fin 2 → Polynomial K) 0 +
            algebraMap K (Polynomial K) (β j) *
              (![1, Polynomial.X] : Fin 2 → Polynomial K) 1 := by
      funext k; fin_cases k <;> rfl
    have hij0' : Ideal.span (Set.range f0) = ⊤ := by rw [hf0]; exact hij0
    have hunit0' : Ideal.span (Set.range g0) = ⊤ := by rw [hg0]; exact hunit0
    have hxy0 : f0 = g0 := by
      funext l; fin_cases l <;> simp [f0, g0, v0] <;> ring
    have hpoint0 : projectiveCoordinatePoint (R := K) f0 hij0' =
        projectiveCoordinatePoint (R := K) g0 hunit0' :=
      projectiveCoordinatePoint_congr (R := K) (A := Polynomial K) (ι := Fin 2)
        f0 g0 hij0' hunit0' hxy0
    have hc0_eq : p1Chart0 K = projectiveCoordinatePoint (R := K) v0 hv0 := by
      simpa only [v0] using p1Chart0_eq K
    have hchart := chartPoint v0 hv0 hij0'
    have hmatrix := heM (Polynomial K) v0 hv0 hunit0'
    have hchart' : projectiveCoordinatePoint (R := K) v0 hv0 ≫ m =
        projectiveCoordinatePoint (R := K) f0 hij0' := by
      simpa only [f0] using hchart
    have hmatrix' : projectiveCoordinatePoint (R := K) v0 hv0 ≫ eM.hom =
        projectiveCoordinatePoint (R := K) g0 hunit0' := by
      simpa only [g0] using hmatrix
    calc
      p1Chart0 K ≫ m = projectiveCoordinatePoint (R := K) v0 hv0 ≫ m := by
            rw [hc0_eq]
      _ = projectiveCoordinatePoint (R := K) f0 hij0' := hchart'
      _ = projectiveCoordinatePoint (R := K) g0 hunit0' := hpoint0
      _ = projectiveCoordinatePoint (R := K) v0 hv0 ≫ eM.hom := hmatrix'.symm
      _ = p1Chart0 K ≫ eM.hom := by rw [← hc0_eq]
  have hc1 : p1Chart1 K ≫ m = p1Chart1 K ≫ eM.hom := by
    let v1 : Fin 2 → Polynomial K := ![Polynomial.X, 1]
    let f1 : Fin 2 → Polynomial K := fun l =>
      if l = 0 then v1 0 * algebraMap K (Polynomial K) (α i) +
          v1 1 * algebraMap K (Polynomial K) (β i)
      else v1 0 * algebraMap K (Polynomial K) (α j) +
          v1 1 * algebraMap K (Polynomial K) (β j)
    let g1 : Fin 2 → Polynomial K := fun k =>
      if k = 0 then algebraMap K (Polynomial K) (α i) * v1 0 +
          algebraMap K (Polynomial K) (β i) * v1 1
      else algebraMap K (Polynomial K) (α j) * v1 0 +
          algebraMap K (Polynomial K) (β j) * v1 1
    have hf1 : f1 = fun l : Fin 2 =>
        if l = 0 then (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 *
            algebraMap K (Polynomial K) (α i) +
          (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1 *
            algebraMap K (Polynomial K) (β i)
        else (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 *
            algebraMap K (Polynomial K) (α j) +
          (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1 *
            algebraMap K (Polynomial K) (β j) := by
      funext l; fin_cases l <;> rfl
    have hg1 : g1 = fun k : Fin 2 =>
        if k = 0 then algebraMap K (Polynomial K) (α i) *
              (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 +
            algebraMap K (Polynomial K) (β i) *
              (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1
        else algebraMap K (Polynomial K) (α j) *
              (![Polynomial.X, 1] : Fin 2 → Polynomial K) 0 +
            algebraMap K (Polynomial K) (β j) *
              (![Polynomial.X, 1] : Fin 2 → Polynomial K) 1 := by
      funext k; fin_cases k <;> rfl
    have hij1' : Ideal.span (Set.range f1) = ⊤ := by rw [hf1]; exact hij1
    have hunit1' : Ideal.span (Set.range g1) = ⊤ := by rw [hg1]; exact hunit1
    have hxy1 : f1 = g1 := by
      funext l; fin_cases l <;> simp [f1, g1, v1] <;> ring
    have hpoint1 : projectiveCoordinatePoint (R := K) f1 hij1' =
        projectiveCoordinatePoint (R := K) g1 hunit1' :=
      projectiveCoordinatePoint_congr (R := K) (A := Polynomial K) (ι := Fin 2)
        f1 g1 hij1' hunit1' hxy1
    have hc1_eq : p1Chart1 K = projectiveCoordinatePoint (R := K) v1 hv1 := by
      simpa only [v1] using p1Chart1_eq K
    have hchart := chartPoint v1 hv1 hij1'
    have hmatrix := heM (Polynomial K) v1 hv1 hunit1'
    have hchart' : projectiveCoordinatePoint (R := K) v1 hv1 ≫ m =
        projectiveCoordinatePoint (R := K) f1 hij1' := by
      simpa only [f1] using hchart
    have hmatrix' : projectiveCoordinatePoint (R := K) v1 hv1 ≫ eM.hom =
        projectiveCoordinatePoint (R := K) g1 hunit1' := by
      simpa only [g1] using hmatrix
    calc
      p1Chart1 K ≫ m = projectiveCoordinatePoint (R := K) v1 hv1 ≫ m := by
            rw [hc1_eq]
      _ = projectiveCoordinatePoint (R := K) f1 hij1' := hchart'
      _ = projectiveCoordinatePoint (R := K) g1 hunit1' := hpoint1
      _ = projectiveCoordinatePoint (R := K) v1 hv1 ≫ eM.hom := hmatrix'.symm
      _ = p1Chart1 K ≫ eM.hom := by rw [← hc1_eq]
  have hm_eq : m = eM.hom := p1_hom_ext m eM.hom hc0 hc1
  let φIso : pullback π t ≅ P1 K := e.trans (T.trans eM)
  have hφ_eq : φ = φIso.hom := by
    have hφm : φ = e.hom ≫ T.hom ≫ m := by
      dsimp only [m]
      rw [Iso.hom_inv_id_assoc T, Iso.hom_inv_id_assoc e]
    rw [hφm, hm_eq]
    rfl
  haveI : IsIso φ := by
    rw [hφ_eq]
    infer_instance
  have hFs : F_s = sourceIso.hom ≫ φ ≫ targetIso.inv := by
    dsimp only [φ]
    symm
    rw [Category.assoc, Iso.hom_inv_id_assoc sourceIso,
      Category.assoc, Iso.hom_inv_id targetIso, Category.comp_id]
  haveI : IsIso F_s := by
    rw [hFs]
    infer_instance
  change IsIso F_s
  exact inferInstance

end HodgeAtoms
