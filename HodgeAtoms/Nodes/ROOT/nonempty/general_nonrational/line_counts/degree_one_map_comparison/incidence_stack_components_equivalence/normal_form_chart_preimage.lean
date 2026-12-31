module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_rule
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.projective_chart_normalized_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The two charts of the projective line over `Spec A` map into the two basic opens of
`P^5` at the indices `i` and `j` under `inv g ≫ f`. -/
theorem normalForm_chart_preimage_eq_top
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
    (g : C ⟶ P1 A) [IsIso g]
    (hg_base : g ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) = π)
    (hcover : curveChartOpen f i ⊔ curveChartOpen f j = ⊤)
    (hg_restrict : ∀ (V : C.affineOpens) (r : Fin 2)
      (hV : V.1 ≤ curveChartOpen f (normalFormChartCoord i j r)),
      V.1.ι ≫ g = affineChartMap π f hf V i j r hV) :
    ((p1Chart0 A ≫ inv g ≫ f) ⁻¹ᵁ p5ChartOpen i = ⊤) ∧
    ((p1Chart1 A ≫ inv g ≫ f) ⁻¹ᵁ p5ChartOpen j = ⊤) := by
  classical
  have h2 : inv g ≫ π = ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
    rw [← hg_base, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hchart_toBase : ∀ (v : Fin 2 → Polynomial A) (hv : Ideal.span (Set.range v) = ⊤)
      (chart : Spec (CommRingCat.of (Polynomial A)) ⟶ P1 A)
      (hchart : chart = projectiveCoordinatePoint (R := A) v hv),
      chart ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
        Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) := by
    intro v hv chart hchart
    rw [hchart]
    exact projectiveCoordinatePoint_toBase v hv
  -- The core chart argument: the preimage at the chart's target index is everything.
  have hchart : ∀ (v : Fin 2 → Polynomial A) (hv : Ideal.span (Set.range v) = ⊤)
      (r : Fin 2) (hr : v r = 1)
      (chart : Spec (CommRingCat.of (Polynomial A)) ⟶ P1 A)
      (hchartDef : chart = projectiveCoordinatePoint (R := A) v hv)
      (s t : Fin 6) (hcase : (r = 0 ∧ s = i ∧ t = j) ∨ (r = 1 ∧ s = j ∧ t = i))
      (hcs : curveChartOpen f s ⊔ curveChartOpen f t = ⊤),
      (chart ≫ inv g ≫ f) ⁻¹ᵁ p5ChartOpen s = ⊤ := by
    intro v hv r hr chart hchartDef s t hcase hcs
    apply eq_top_iff.mpr
    intro p _
    by_contra hnot
    -- The residue field at p.
    let X : Scheme.{0} := Spec (CommRingCat.of (Polynomial A))
    let k := X.fromSpecResidueField p
    letI algA : Algebra A ↥(X.residueField p) :=
      ((Spec.preimage k).hom.comp (algebraMap A (Polynomial A))).toAlgebra
    letI algC : Algebra ℂ ↥(X.residueField p) :=
      ((algebraMap A ↥(X.residueField p)).comp (algebraMap ℂ A)).toAlgebra
    letI tower : IsScalarTower ℂ A ↥(X.residueField p) :=
      IsScalarTower.of_algebraMap_eq fun c => rfl
    -- The point q of C, which lies in the `t`-chart.
    set q := (chart ≫ inv g) p with hq_def
    have hqnot : q ∉ curveChartOpen f s := by
      intro hq
      rw [curveChartOpen_def] at hq
      apply hnot
      exact hq
    have hsup : q ∈ curveChartOpen f s ∨ q ∈ curveChartOpen f t := by
      have hq_univ : q ∈ (⊤ : C.Opens) := trivial
      rwa [← hcs, TopologicalSpace.Opens.mem_sup] at hq_univ
    have hq : q ∈ curveChartOpen f t := hsup.resolve_left hqnot
    -- The composite through the chart.
    set hC : Spec (CommRingCat.of ↥(X.residueField p)) ⟶ C := k ≫ chart ≫ inv g with hC_def
    -- `Spec K` has a single point, so the preimage of the `t`-chart is everything.
    have hpreT : (hC ≫ f) ⁻¹ᵁ p5ChartOpen t = ⊤ := by
      apply eq_top_iff.mpr
      intro s₀ _
      have hks : k s₀ = p := X.fromSpecResidueField_apply p s₀
      have hmem : (hC ≫ f) s₀ ∈ p5ChartOpen t := by
        rw [hC_def]
        simp only [Scheme.Hom.comp_apply, hks]
        rw [curveChartOpen_def] at hq
        exact hq
      exact hmem
    -- The structure map of `hC ≫ f`.
    have hh : hC ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A ↥(X.residueField p))) := by
      have e1 : hC ≫ π = k ≫ chart ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
        rw [hC_def]
        simp only [Category.assoc]
        rw [h2]
      rw [e1, hchart_toBase v hv chart hchartDef, ← Spec.map_preimage k,
        ← Spec.map_comp,
        ← CommRingCat.ofHom_hom (Spec.preimage k), ← CommRingCat.ofHom_comp]
    have hstruct : (hC ≫ f) ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ↥(X.residueField p))) := by
      have hCg : inv g ≫ f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
          ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
        rw [hf, ← Category.assoc, h2]
      have e2 : (hC ≫ f) ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
          k ≫ ((chart ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) := by
        rw [hC_def]
        simp only [Category.assoc]
        rw [hCg]
      rw [e2, hchart_toBase v hv chart hchartDef, ← Category.assoc,
        ← Spec.map_preimage k, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_hom (Spec.preimage k), ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp]
    -- The normalized point in the `t`-chart.
    have hD : ((hC ≫ f) ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6)
            (ULift.{0, 0} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
          (MvPolynomial.X t) = ⊤ := by
      rw [p5ChartOpen_def] at hpreT
      erw [Scheme.Hom.comp_preimage] at hpreT
      exact hpreT
    obtain ⟨z, hzt, ⟨hz, hpt⟩, -⟩ :=
      @projective_chart_normalized_point ℂ ↥(X.residueField p) inferInstance inferInstance algC
        (Fin 6) inferInstance t (hC ≫ f) hstruct hD
    -- The `s`-coordinate of `z` is `0`, else the preimage at `s` is everything.
    have hzs : z s = 0 := by
      by_contra hsz
      have hunit : IsUnit (z s) := isUnit_iff_ne_zero.mpr hsz
      have hpreS : (hC ≫ f) ⁻¹ᵁ p5ChartOpen s = ⊤ := by
        rw [hpt]
        exact @preimage_p5ChartOpen_eq_top_of_isUnit ↥(X.residueField p) inferInstance algC z hz s hunit
      have hkpre : k ⁻¹ᵁ ((chart ≫ inv g ≫ f) ⁻¹ᵁ p5ChartOpen s) = ⊤ := by
        have e : k ≫ (chart ≫ inv g ≫ f) = hC ≫ f := by
          rw [hC_def]
          simp only [Category.assoc]
        rw [← Scheme.Hom.comp_preimage, e]
        exact hpreS
      exact hnot (mem_of_preimage_fromSpecResidueField_eq_top p hkpre)
    -- `span {z i, z j}` is everything.
    have hij' : Ideal.span (Set.range fun l : Fin 2 => if l = 0 then z i else z j) = ⊤ := by
      have hmem : (1 : ↥(X.residueField p)) ∈
          Ideal.span (Set.range fun l : Fin 2 => if l = 0 then z i else z j) := by
        cases hcase with
        | inl hcase' =>
          obtain ⟨-, rsi, rtj⟩ := hcase'
          subst s
          subst t
          have h1 : (fun l : Fin 2 => if l = 0 then z i else z j) 1 = 1 := hzt
          rw [← h1]
          exact Ideal.subset_span ⟨1, rfl⟩
        | inr hcase' =>
          obtain ⟨-, rsi, rtj⟩ := hcase'
          subst s
          subst t
          have h1 : (fun l : Fin 2 => if l = 0 then z i else z j) 0 = 1 := hzt
          rw [← h1]
          exact Ideal.subset_span ⟨0, rfl⟩
      exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
    -- Apply the projection rule to `hC`.
    have hpt' : hC ≫ f = projectiveCoordinatePoint (R := ℂ) z hz := hpt
    have hrule : hC ≫ g = projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then z i else z j) hij' :=
      @projectionMap_rule A inferInstance inferInstance C π f hf i j hcover g hg_restrict
        ↥(X.residueField p) inferInstance algA algC tower hC hh z hz hpt' hij'
    -- But `hC ≫ g = k ≫ chart`.
    have hcharte : k ≫ chart = hC ≫ g := by
      rw [hC_def]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    -- The chart maps to the point `![1, φ X]`.
    let φalg : Polynomial A →ₐ[A] ↥(X.residueField p) :=
      Polynomial.aeval ((Spec.preimage k).hom Polynomial.X)
    have hφ : (Spec.preimage k).hom = φalg.toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a
        show (Spec.preimage k).hom (Polynomial.C a) =
          Polynomial.aeval ((Spec.preimage k).hom Polynomial.X) (Polynomial.C a)
        rw [Polynomial.aeval_C]
        exact rfl
      · show (Spec.preimage k).hom Polynomial.X =
          Polynomial.aeval ((Spec.preimage k).hom Polynomial.X) Polynomial.X
        rw [Polynomial.aeval_X]
    have hmap : Spec.preimage k =
        CommRingCat.ofHom (Polynomial.aeval ((Spec.preimage k).hom Polynomial.X)).toRingHom := by
      apply CommRingCat.hom_ext
      exact hφ
    have hchartK : k ≫ chart = projectiveCoordinatePoint (R := A)
        (fun l => φalg (v l))
        (@ideal_span_range_algHom_eq_top A (Polynomial A) ↥(X.residueField p)
          inferInstance inferInstance inferInstance inferInstance algA (Fin 2) φalg v hv) := by
      rw [hchartDef, ← Spec.map_preimage k, hmap]
      exact @projectiveCoordinatePoint_map A (Polynomial A) ↥(X.residueField p)
        inferInstance inferInstance inferInstance inferInstance algA φalg (Fin 2) v hv
        (@ideal_span_range_algHom_eq_top A (Polynomial A) ↥(X.residueField p)
          inferInstance inferInstance inferInstance inferInstance algA (Fin 2) φalg v hv)
    -- The two points agree, and they differ by a unit.
    have hfg : hC ≫ g = k ≫ chart := hcharte.symm
    have hpts : projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then z i else z j) hij' =
        projectiveCoordinatePoint (R := A)
          (fun l => φalg (v l))
          (@ideal_span_range_algHom_eq_top A (Polynomial A) ↥(X.residueField p)
            inferInstance inferInstance inferInstance inferInstance algA (Fin 2) φalg v hv) := by
      rw [← hrule, hfg]
      exact hchartK
    obtain ⟨u, hu⟩ := @projective_coordinate_proportional A ↥(X.residueField p)
      inferInstance inferInstance algA (Fin 2) inferInstance
      (fun l : Fin 2 => if l = 0 then z i else z j) (fun l => φalg (v l)) hij'
      (@ideal_span_range_algHom_eq_top A (Polynomial A) ↥(X.residueField p)
        inferInstance inferInstance inferInstance inferInstance algA (Fin 2) φalg v hv) hpts
    have huv := hu r
    have hw1 : φalg (v r) = 1 := by
      rw [hr]
      exact map_one φalg
    have hzero : (if r = 0 then z i else z j) = 0 := by
      cases hcase with
      | inl hcase' =>
        obtain ⟨rfl, rsi, -⟩ := hcase'
        subst s
        exact hzs
      | inr hcase' =>
        obtain ⟨rfl, rsi, -⟩ := hcase'
        subst s
        exact hzs
    rw [hzero, mul_zero] at huv
    rw [hw1] at huv
    exact one_ne_zero huv
  constructor
  · exact hchart (![1, Polynomial.X] : Fin 2 → Polynomial A)
      (by
        have h1 : (1 : Polynomial A) ∈
            Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) :=
          Ideal.subset_span ⟨0, by simp⟩
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      0 (by simp) (p1Chart0 A) (p1Chart0_eq A) i j
      (Or.inl ⟨rfl, rfl, rfl⟩) hcover
  · have hcs : curveChartOpen f j ⊔ curveChartOpen f i = ⊤ := by
      rw [sup_comm]
      exact hcover
    exact hchart (![Polynomial.X, 1] : Fin 2 → Polynomial A)
      (by
        have h1 : (1 : Polynomial A) ∈
            Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial A)) :=
          Ideal.subset_span ⟨1, by simp⟩
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      1 (by simp) (p1Chart1 A) (p1Chart1_eq A) j i
      (Or.inr ⟨rfl, rfl, rfl⟩) hcs
end HodgeAtoms
