module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import SymplecticGeometry.Geometry.Manifold.Complex.HomologicalOrientation
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker

import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import SymplecticGeometry.Geometry.Manifold.Projectivization.TwistCore
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class.api
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Oka.Topology.Sheaves.Cohomology.MayerVietorisNatural
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import SymplecticGeometry.AlgebraicTopology.Singular.MayerVietoris.Connecting
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Suspension
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Line
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Complex
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import SymplecticGeometry.Geometry.Manifold.Complex.FundamentalClass
import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.hyperplane_line_positive_normalization.projective_line_twist_exponential_degree.singular_resolution_representative
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_degree_zero.ext_zero_via_resolution
import TauCeti.CategoryTheory.Sites.ConstantSheaf

public section

open CategoryTheory CategoryTheory.Limits Module TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff LinearAlgebra.Projectivization MonoidalCategory

namespace HodgeAtoms

noncomputable section

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace
attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instCompactSpace

private abbrev P1 := Projectivization ℂ (Fin 2 → ℂ)
private abbrev X1 : TopCat.{0} := TopCat.of P1

private noncomputable def p1AffineOpen (i : Fin 2) : Opens X1 :=
  ⟨Projectivization.affineOpen i, Projectivization.isOpen_affineOpen i⟩

private lemma p1AffineOpen_sup : p1AffineOpen 0 ⊔ p1AffineOpen 1 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen x
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

private noncomputable def p1Z (x : P1) : ℂ :=
  Projectivization.twistTransition (𝕜 := ℂ) 1 1 0 x

private noncomputable def p1ZInv (x : P1) : ℂ :=
  Projectivization.twistTransition (𝕜 := ℂ) 1 0 1 x

private noncomputable def p1WPos : Opens X1 :=
  ⟨{x : P1 | x ∈ p1AffineOpen 0 ⊓ p1AffineOpen 1 ∧ p1Z x ∈ Complex.slitPlane}, by
    exact isOpen_iff_mem_nhds.mpr fun x ⟨hx, hxs⟩ =>
      Filter.inter_mem ((p1AffineOpen 0 ⊓ p1AffineOpen 1).isOpen.mem_nhds hx)
        ((Projectivization.contMDiffOn_twistTransition (𝕜 := ℂ) (n := 1) 1 1 0 ω).continuousOn.continuousAt
          ((p1AffineOpen 1 ⊓ p1AffineOpen 0).isOpen.mem_nhds ⟨hx.2, hx.1⟩)
          |>.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hxs))⟩

private noncomputable def p1WNeg : Opens X1 :=
  ⟨{x : P1 | x ∈ p1AffineOpen 0 ⊓ p1AffineOpen 1 ∧ -p1Z x ∈ Complex.slitPlane}, by
    exact isOpen_iff_mem_nhds.mpr fun x ⟨hx, hxs⟩ =>
      Filter.inter_mem ((p1AffineOpen 0 ⊓ p1AffineOpen 1).isOpen.mem_nhds hx)
        (((Projectivization.contMDiffOn_twistTransition (𝕜 := ℂ) (n := 1) 1 1 0 ω).continuousOn.continuousAt
          ((p1AffineOpen 1 ⊓ p1AffineOpen 0).isOpen.mem_nhds ⟨hx.2, hx.1⟩)).neg
          |>.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hxs))⟩

private lemma p1WPos_sup_p1WNeg : p1WPos ⊔ p1WNeg = p1AffineOpen 0 ⊓ p1AffineOpen 1 := by
  ext x
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    have hne : p1Z x ≠ 0 := Projectivization.twistTransition_ne_zero 1 hx.2 hx.1
    by_cases him : (p1Z x).im = 0
    · by_cases hre : 0 < (p1Z x).re
      · exact Or.inl ⟨hx, Complex.mem_slitPlane_iff.mpr (Or.inl hre)⟩
      · refine Or.inr ⟨hx, Complex.mem_slitPlane_iff.mpr (Or.inl ?_)⟩
        simp only [Complex.neg_re, neg_pos]
        have hre_ne : (p1Z x).re ≠ 0 := by
          intro h0; apply hne; exact Complex.ext h0 him
        exact lt_of_le_of_ne (not_lt.mp hre) hre_ne
    · exact Or.inl ⟨hx, Complex.mem_slitPlane_iff.mpr (Or.inr him)⟩

set_option backward.isDefEq.respectTransparency false in
private noncomputable def p1Frame (i : Fin 2) :
    LocalFrame 1 P1 (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber (p1AffineOpen i) where
  toSection x := Projectivization.homogeneousSection (𝕜 := ℂ) (n := 1) 1 (MvPolynomial.X i) x.1
  isLocalFrameOn := by
    let : ∀ x : P1, AddCommGroup ((Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber x) :=
      fun _ => Module.addCommMonoidToAddCommGroup ℂ
    have hsec_ne : ∀ (x : P1), x ∈ p1AffineOpen i →
        (Projectivization.homogeneousSection (𝕜 := ℂ) (n := 1) 1 (MvPolynomial.X i) x : ℂ) ≠ 0 := by
      intro x hx
      rw [Projectivization.homogeneousSection_def]
      have hxi : x.rep i ≠ 0 := (Projectivization.mem_affineOpen_iff i x).1 hx
      have hxa := Projectivization.rep_indexAt_twistCore_ne_zero (𝕜 := ℂ) (1 : ℤ) x
      simp [MvPolynomial.eval_X, div_ne_zero hxi hxa]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ p1AffineOpen i := hx
      rw [Fintype.linearIndependent_iff]
      intro g hg u
      simp only [Fintype.sum_unique, PUnit.default_eq_unit, hx', ↓reduceDIte] at hg
      have h' : g () *
          Projectivization.homogeneousSection (𝕜 := ℂ) (n := 1) 1 (MvPolynomial.X i) x = 0 := hg
      exact (mul_eq_zero.mp h').resolve_right (hsec_ne x hx')
    · intro x hx
      have hx' : x ∈ p1AffineOpen i := hx
      have hne := hsec_ne x hx'
      rw [top_le_iff, Submodule.eq_top_iff']
      intro v
      simp only [hx', ↓reduceDIte, Set.range_const, Submodule.mem_span_singleton]
      let v' : ℂ := v
      let s' : ℂ := Projectivization.homogeneousSection (𝕜 := ℂ) (n := 1) 1 (MvPolynomial.X i) x
      exact ⟨v' / s', div_mul_cancel₀ v' hne⟩
    · intro _
      have hc := Projectivization.contMDiff_homogeneousSection (𝕜 := ℂ) (n := 1)
        (MvPolynomial.isHomogeneous_X ℂ i) ω
      rw [Nat.cast_one] at hc
      exact hc.contMDiffOn.congr fun x hx => by
        have hx' : x ∈ p1AffineOpen i := hx
        simp [TotalSpace.mk', hx']

private noncomputable def p1ZInvUnit :
    Additive ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.obj
      (op (p1AffineOpen 0 ⊓ p1AffineOpen 1)))ˣ :=
  Additive.ofMul
    { val := TauCeti.holomorphicStructureSheaf.ofContMDiff
        (fun x : ↥(p1AffineOpen 0 ⊓ p1AffineOpen 1) => p1ZInv x.1)
        ((Projectivization.contMDiffOn_twistTransition (𝕜 := ℂ) (n := 1) 1 0 1 ω).comp_contMDiff
          contMDiff_subtypeVal fun x => ⟨x.2.1, x.2.2⟩)
      inv := TauCeti.holomorphicStructureSheaf.ofContMDiff
        (fun x : ↥(p1AffineOpen 0 ⊓ p1AffineOpen 1) => p1Z x.1)
        ((Projectivization.contMDiffOn_twistTransition (𝕜 := ℂ) (n := 1) 1 1 0 ω).comp_contMDiff
          contMDiff_subtypeVal fun x => ⟨x.2.2, x.2.1⟩)
      val_inv := by
        apply TauCeti.holomorphicStructureSheaf.ext
        intro x
        rw [TauCeti.holomorphicStructureSheaf.mul_apply]
        erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
          TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
        rw [TauCeti.holomorphicStructureSheaf.one_apply]
        simp only [p1ZInv, p1Z, Projectivization.twistTransition_def, zpow_one]
        have h0 : x.1.rep 0 ≠ 0 := (Projectivization.mem_affineOpen_iff 0 x.1).1 x.2.1
        have h1 : x.1.rep 1 ≠ 0 := (Projectivization.mem_affineOpen_iff 1 x.1).1 x.2.2
        field_simp
      inv_val := by
        apply TauCeti.holomorphicStructureSheaf.ext
        intro x
        rw [TauCeti.holomorphicStructureSheaf.mul_apply]
        erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
          TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
        rw [TauCeti.holomorphicStructureSheaf.one_apply]
        simp only [p1ZInv, p1Z, Projectivization.twistTransition_def, zpow_one]
        have h0 : x.1.rep 0 ≠ 0 := (Projectivization.mem_affineOpen_iff 0 x.1).1 x.2.1
        have h1 : x.1.rep 1 ≠ 0 := (Projectivization.mem_affineOpen_iff 1 x.1).1 x.2.2
        field_simp }

private noncomputable def p1LogPos :
    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.obj (op p1WPos) :=
  TauCeti.holomorphicStructureSheaf.ofContMDiff
    (fun x : p1WPos => -(Complex.log (p1Z x.1) / (2 * Real.pi * Complex.I)))
    (by
      intro x
      have hz : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω (fun y : p1WPos => p1Z y.1) x :=
        ((Projectivization.contMDiffOn_twistTransition (𝕜 := ℂ) (n := 1) 1 1 0 ω).contMDiffAt
          ((p1AffineOpen 1 ⊓ p1AffineOpen 0).isOpen.mem_nhds ⟨x.2.1.2, x.2.1.1⟩)).comp x
          contMDiff_subtypeVal.contMDiffAt
      have hdiff : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
        fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt
      have hlog : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω Complex.log (p1Z x.1) :=
        ((hdiff.analyticAt (Complex.isOpen_slitPlane.mem_nhds x.2.2)).contDiffAt).contMDiffAt
      exact ((hlog.comp x hz).div_const _).neg)

private noncomputable def p1LogNeg :
    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.obj (op p1WNeg) :=
  TauCeti.holomorphicStructureSheaf.ofContMDiff
    (fun x : p1WNeg => -((Complex.log (-p1Z x.1) + Real.pi * Complex.I) / (2 * Real.pi * Complex.I)))
    (by
      intro x
      have hz : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω (fun y : p1WNeg => -p1Z y.1) x :=
        (((Projectivization.contMDiffOn_twistTransition (𝕜 := ℂ) (n := 1) 1 1 0 ω).contMDiffAt
          ((p1AffineOpen 1 ⊓ p1AffineOpen 0).isOpen.mem_nhds ⟨x.2.1.2, x.2.1.1⟩)).comp x
          contMDiff_subtypeVal.contMDiffAt).neg
      have hdiff : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
        fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt
      have hlog : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω Complex.log (-p1Z x.1) :=
        ((hdiff.analyticAt (Complex.isOpen_slitPlane.mem_nhds x.2.2)).contDiffAt).contMDiffAt
      exact (((hlog.comp x hz).add contMDiffAt_const).div_const _).neg)

private noncomputable def p1WUp : Opens X1 :=
  ⟨{x : P1 | x ∈ p1WPos ⊓ p1WNeg ∧ 0 < (p1Z x).im},
    isOpen_iff_mem_nhds.mpr fun x ⟨hx, him⟩ =>
      Filter.inter_mem ((p1WPos ⊓ p1WNeg).isOpen.mem_nhds hx)
        (Complex.continuous_im.continuousAt.comp
          ((Projectivization.contMDiffOn_twistTransition (𝕜 := ℂ) (n := 1) 1 1 0 ω).continuousOn.continuousAt
            ((p1AffineOpen 1 ⊓ p1AffineOpen 0).isOpen.mem_nhds ⟨hx.1.1.2, hx.1.1.1⟩))
          |>.preimage_mem_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds him))⟩

private noncomputable def p1WLo : Opens X1 :=
  ⟨{x : P1 | x ∈ p1WPos ⊓ p1WNeg ∧ (p1Z x).im < 0},
    isOpen_iff_mem_nhds.mpr fun x ⟨hx, him⟩ =>
      Filter.inter_mem ((p1WPos ⊓ p1WNeg).isOpen.mem_nhds hx)
        (Complex.continuous_im.continuousAt.comp
          ((Projectivization.contMDiffOn_twistTransition (𝕜 := ℂ) (n := 1) 1 1 0 ω).continuousOn.continuousAt
            ((p1AffineOpen 1 ⊓ p1AffineOpen 0).isOpen.mem_nhds ⟨hx.1.1.2, hx.1.1.1⟩))
          |>.preimage_mem_nhds ((isOpen_lt continuous_id continuous_const).mem_nhds him))⟩

private lemma p1WUp_sup_p1WLo : p1WUp ⊔ p1WLo = p1WPos ⊓ p1WNeg := by
  ext x
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    have h1 := Complex.mem_slitPlane_iff.mp hx.1.2
    have h2 := Complex.mem_slitPlane_iff.mp hx.2.2
    have him : (p1Z x).im ≠ 0 := by
      intro h0
      rcases h1 with hr1 | hi1
      · rcases h2 with hr2 | hi2
        · simp only [Complex.neg_re, neg_pos] at hr2; linarith
        · simp [h0] at hi2
      · exact hi1 h0
    exact (lt_or_gt_of_ne him).symm.imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)

private lemma p1WUp_inf_p1WLo : p1WUp ⊓ p1WLo = ⊥ := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exfalso; linarith [h1.2, h2.2]
  · intro h; exact False.elim h

private noncomputable def p1ConstOne (U : Opens X1) :
    (TopCat.Sheaf.constZ X1).obj.obj (op U) :=
  (toSheafify (Opens.grothendieckTopology X1)
    ((Functor.const (Opens X1)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op U)
    (ULift.up (1 : ℤ))

private noncomputable def p1JumpSecExists :
    { s : (TopCat.Sheaf.constZ X1).obj.obj (op (p1WPos ⊓ p1WNeg)) //
      (TopCat.Sheaf.constZ X1).obj.map
        (homOfLE (p1WUp_sup_p1WLo ▸ le_sup_left : p1WUp ≤ p1WPos ⊓ p1WNeg)).op s = 0 ∧
      (TopCat.Sheaf.constZ X1).obj.map
        (homOfLE (p1WUp_sup_p1WLo ▸ le_sup_right : p1WLo ≤ p1WPos ⊓ p1WNeg)).op s =
        p1ConstOne p1WLo } := by
  let S : X1.AbSheaf := TopCat.Sheaf.constZ X1
  have hterm : IsTerminal (S.obj.obj (op ⊥)) := TopCat.Sheaf.isTerminalOfEmpty S
  have hbot : Subsingleton (S.obj.obj (op (p1WUp ⊓ p1WLo))) := by
    rw [p1WUp_inf_p1WLo]
    refine ⟨fun a b => ?_⟩
    have heq := hterm.hom_ext
      (AddCommGrpCat.ofHom (zmultiplesHom _ a))
      (AddCommGrpCat.ofHom (zmultiplesHom _ b))
    have h1 := ConcreteCategory.congr_hom heq (1 : ℤ)
    simpa [one_zsmul] using h1
  have hex := TopCat.Sheaf.MayerVietoris.exact_toProd_fromProd p1WUp p1WLo S 0
  let p : CategoryTheory.Sheaf.H'.{0} S 0 p1WUp × CategoryTheory.Sheaf.H'.{0} S 0 p1WLo :=
    (0, (TopCat.Sheaf.MayerVietoris.zeroAddEquiv S p1WLo).symm (p1ConstOne p1WLo))
  have hp : TopCat.Sheaf.MayerVietoris.fromProd p1WUp p1WLo S 0 p = 0 := by
    apply (TopCat.Sheaf.MayerVietoris.zeroAddEquiv S (p1WUp ⊓ p1WLo)).injective
    exact Subsingleton.elim _ _
  have hmem : p ∈ Set.range (TopCat.Sheaf.MayerVietoris.toProd p1WUp p1WLo S 0) :=
    (hex p).mp hp
  let q := Classical.choose hmem
  have hq := Classical.choose_spec hmem
  let s₀ := TopCat.Sheaf.MayerVietoris.zeroAddEquiv S (p1WUp ⊔ p1WLo) q
  refine ⟨S.obj.map (eqToHom p1WUp_sup_p1WLo.symm).op s₀, ?_, ?_⟩
  · have h1 : TopCat.Sheaf.MayerVietoris.res S 0 le_sup_left q = 0 := congrArg Prod.fst hq
    have h1' := congrArg (TopCat.Sheaf.MayerVietoris.zeroAddEquiv S p1WUp) h1
    rw [TopCat.Sheaf.MayerVietoris.zeroAddEquiv_res, map_zero] at h1'
    have hcomp : S.obj.map (homOfLE (p1WUp_sup_p1WLo ▸ le_sup_left : p1WUp ≤ p1WPos ⊓ p1WNeg)).op
        (S.obj.map (eqToHom p1WUp_sup_p1WLo.symm).op s₀) =
        (S.obj.map (eqToHom p1WUp_sup_p1WLo.symm).op ≫
          S.obj.map (homOfLE (p1WUp_sup_p1WLo ▸ le_sup_left : p1WUp ≤ p1WPos ⊓ p1WNeg)).op) s₀ := rfl
    refine hcomp.trans ?_
    rw [← Functor.map_comp, ← op_comp]
    exact h1'
  · have h2 : TopCat.Sheaf.MayerVietoris.res S 0 le_sup_right q =
        (TopCat.Sheaf.MayerVietoris.zeroAddEquiv S p1WLo).symm (p1ConstOne p1WLo) :=
      congrArg Prod.snd hq
    have h2' := congrArg (TopCat.Sheaf.MayerVietoris.zeroAddEquiv S p1WLo) h2
    rw [TopCat.Sheaf.MayerVietoris.zeroAddEquiv_res, AddEquiv.apply_symm_apply] at h2'
    have hcomp : S.obj.map (homOfLE (p1WUp_sup_p1WLo ▸ le_sup_right : p1WLo ≤ p1WPos ⊓ p1WNeg)).op
        (S.obj.map (eqToHom p1WUp_sup_p1WLo.symm).op s₀) =
        (S.obj.map (eqToHom p1WUp_sup_p1WLo.symm).op ≫
          S.obj.map (homOfLE (p1WUp_sup_p1WLo ▸ le_sup_right : p1WLo ≤ p1WPos ⊓ p1WNeg)).op) s₀ := rfl
    refine hcomp.trans ?_
    rw [← Functor.map_comp, ← op_comp]
    exact h2'

set_option backward.isDefEq.respectTransparency false in
/-- Helper: naturality of `extClass` for a Mayer–Vietoris square `(A, B)` and a short exact
sequence `S` of abelian sheaves, given sections `s` over `A ⊔ B`, `tA` over `A`, `tB` over `B`,
and `c` over `A ⊓ B` with `tA|_{A⊓B} - tB|_{A⊓B} = f(c)` and `g(tA) = s|_A`, `g(tB) = s|_B`. -/
private lemma mv_extClass_eq_of_lift (A B : Opens X1)
    {S : ShortComplex X1.AbSheaf} (hS : S.ShortExact)
    (c : S.X₁.obj.obj (op (A ⊓ B)))
    (tA : S.X₂.obj.obj (op A)) (tB : S.X₂.obj.obj (op B))
    (s : S.X₃.obj.obj (op (A ⊔ B)))
    (hdiff : S.X₂.obj.map (homOfLE inf_le_left).op tA -
        S.X₂.obj.map (homOfLE inf_le_right).op tB = S.f.hom.app (op (A ⊓ B)) c)
    (hA : S.g.hom.app (op A) tA = S.X₃.obj.map (homOfLE le_sup_left).op s)
    (hB : S.g.hom.app (op B) tB = S.X₃.obj.map (homOfLE le_sup_right).op s) :
    (Opens.mayerVietorisSquare A B).shortComplex_shortExact.extClass.comp
        (Abelian.Ext.mk₀ ((TopCat.Sheaf.freeYonedaHomEquiv (A ⊓ B) S.X₁).symm c)) (add_zero 1) =
      (Abelian.Ext.mk₀ ((TopCat.Sheaf.freeYonedaHomEquiv (A ⊔ B) S.X₃).symm s)).comp
        hS.extClass (zero_add 1) := by
  let sq := Opens.mayerVietorisSquare A B
  let φ₁ : TopCat.Sheaf.freeYoneda (A ⊓ B) ⟶ S.X₁ :=
    (TopCat.Sheaf.freeYonedaHomEquiv (A ⊓ B) S.X₁).symm c
  let φA : TopCat.Sheaf.freeYoneda A ⟶ S.X₂ := (TopCat.Sheaf.freeYonedaHomEquiv A S.X₂).symm tA
  let φB : TopCat.Sheaf.freeYoneda B ⟶ S.X₂ := (TopCat.Sheaf.freeYonedaHomEquiv B S.X₂).symm tB
  let φ₂ : TopCat.Sheaf.freeYoneda A ⊞ TopCat.Sheaf.freeYoneda B ⟶ S.X₂ := biprod.desc φA φB
  let φ₃ : TopCat.Sheaf.freeYoneda (A ⊔ B) ⟶ S.X₃ :=
    (TopCat.Sheaf.freeYonedaHomEquiv (A ⊔ B) S.X₃).symm s
  let iL : TopCat.Sheaf.freeYoneda (A ⊓ B) ⟶ TopCat.Sheaf.freeYoneda A :=
    TopCat.Sheaf.MayerVietoris.incl inf_le_left
  let iR : TopCat.Sheaf.freeYoneda (A ⊓ B) ⟶ TopCat.Sheaf.freeYoneda B :=
    TopCat.Sheaf.MayerVietoris.incl inf_le_right
  let jL : TopCat.Sheaf.freeYoneda A ⟶ TopCat.Sheaf.freeYoneda (A ⊔ B) :=
    TopCat.Sheaf.MayerVietoris.incl le_sup_left
  let jR : TopCat.Sheaf.freeYoneda B ⟶ TopCat.Sheaf.freeYoneda (A ⊔ B) :=
    TopCat.Sheaf.MayerVietoris.incl le_sup_right
  have h12 : φ₁ ≫ S.f = biprod.lift iL (-iR) ≫ φ₂ := by
    apply (TopCat.Sheaf.freeYonedaHomEquiv (A ⊓ B) S.X₂).injective
    rw [TopCat.Sheaf.freeYonedaHomEquiv_comp]
    dsimp only [φ₁, φ₂]
    rw [Equiv.apply_symm_apply]
    rw [biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg,
      TopCat.Sheaf.MayerVietoris.freeYonedaHomEquiv_eq_app]
    change S.f.hom.app (op (A ⊓ B)) c =
      (iL ≫ φA).hom.app (op (A ⊓ B))
        (TopCat.Sheaf.freeYonedaHomEquiv (A ⊓ B) (TopCat.Sheaf.freeYoneda (A ⊓ B)) (𝟙 _)) -
      (iR ≫ φB).hom.app (op (A ⊓ B))
        (TopCat.Sheaf.freeYonedaHomEquiv (A ⊓ B) (TopCat.Sheaf.freeYoneda (A ⊓ B)) (𝟙 _))
    rw [← TopCat.Sheaf.MayerVietoris.freeYonedaHomEquiv_eq_app (iL ≫ φA),
      ← TopCat.Sheaf.MayerVietoris.freeYonedaHomEquiv_eq_app (iR ≫ φB),
      TopCat.Sheaf.MayerVietoris.freeYonedaHomEquiv_incl_comp,
      TopCat.Sheaf.MayerVietoris.freeYonedaHomEquiv_incl_comp]
    dsimp only [φA, φB]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hdiff.symm
  have h23 : φ₂ ≫ S.g = biprod.desc jL jR ≫ φ₃ := by
    apply biprod.hom_ext'
    · apply (TopCat.Sheaf.freeYonedaHomEquiv A S.X₃).injective
      dsimp only [φ₂]
      rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, TopCat.Sheaf.freeYonedaHomEquiv_comp,
        TopCat.Sheaf.MayerVietoris.freeYonedaHomEquiv_incl_comp]
      dsimp only [φA, φ₃]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hA
    · apply (TopCat.Sheaf.freeYonedaHomEquiv B S.X₃).injective
      dsimp only [φ₂]
      rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, TopCat.Sheaf.freeYonedaHomEquiv_comp,
        TopCat.Sheaf.MayerVietoris.freeYonedaHomEquiv_incl_comp]
      dsimp only [φB, φ₃]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hB
  let τ : sq.shortComplex ⟶ S :=
    { τ₁ := φ₁, τ₂ := φ₂, τ₃ := φ₃, comm₁₂ := h12, comm₂₃ := h23 }
  exact ShortComplex.ShortExact.extClass_naturality sq.shortComplex_shortExact hS τ

set_option backward.isDefEq.respectTransparency false in
private lemma p1Twist_exp_eq_iterated_mv :
    (Abelian.Ext.mk₀ ((TopCat.Sheaf.freeYonedaHomEquiv (p1AffineOpen 0 ⊔ p1AffineOpen 1)
        (exponentialSequence 1 P1).X₁).symm (p1ConstOne (p1AffineOpen 0 ⊔ p1AffineOpen 1)))).comp
      (exponentialChernClass 1 P1 (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber) (zero_add 2) =
    (Opens.mayerVietorisSquare (p1AffineOpen 0) (p1AffineOpen 1)).shortComplex_shortExact.extClass.comp
      ((Abelian.Ext.mk₀ (TopCat.Sheaf.MayerVietoris.incl p1WPos_sup_p1WNeg.ge)).comp
        ((Opens.mayerVietorisSquare p1WPos p1WNeg).shortComplex_shortExact.extClass.comp
          (Abelian.Ext.mk₀ ((TopCat.Sheaf.freeYonedaHomEquiv (p1WPos ⊓ p1WNeg)
            (exponentialSequence 1 P1).X₁).symm p1JumpSecExists.1)) (add_zero 1))
        (zero_add 1)) (by omega) := by
  let L := (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber
  let F := Classical.choice (frameExtension_exists 1 P1 L)
  have hline : lineBundleClass 1 P1 L = F.shortExact.extClass := lineBundleClass_eq_extClass 1 P1 L F
  -- Step 1: line bundle class via Mayer–Vietoris on (U0, U1)
  let h01 : p1AffineOpen 0 ⊓ p1AffineOpen 1 ≤ p1AffineOpen 0 := inf_le_left
  let h10 : p1AffineOpen 0 ⊓ p1AffineOpen 1 ≤ p1AffineOpen 1 := inf_le_right
  let rFrame : ∀ (i : Fin 2) (h : p1AffineOpen 0 ⊓ p1AffineOpen 1 ≤ p1AffineOpen i),
      LocalFrame 1 P1 L (p1AffineOpen 0 ⊓ p1AffineOpen 1) := fun i h =>
    { toSection := fun x => (p1Frame i).toSection ⟨x.1, h x.2⟩
      isLocalFrameOn := by
        let : ∀ x : P1, AddCommGroup (L x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
        exact ((p1Frame i).isLocalFrameOn.mono h).congr fun _ x hx => by
          have hx' : x ∈ p1AffineOpen 0 ⊓ p1AffineOpen 1 := hx
          have hxi : x ∈ p1AffineOpen i := h hx'
          simp only [hx', hxi, ↓reduceDIte] }
  have hdiff1 : F.X.obj.map (homOfLE h01).op (F.frameSection _ (p1Frame 0)) -
      F.X.obj.map (homOfLE h10).op (F.frameSection _ (p1Frame 1)) =
      F.f.hom.app (op (p1AffineOpen 0 ⊓ p1AffineOpen 1)) p1ZInvUnit := by
    rw [F.restrict_frame _ _ h01 (p1Frame 0) (rFrame 0 h01) (fun _ => rfl),
      F.restrict_frame _ _ h10 (p1Frame 1) (rFrame 1 h10) (fun _ => rfl)]
    have hsc := F.scale_frame _ (rFrame 1 h10) (rFrame 0 h01) p1ZInvUnit (fun x => by
      change Projectivization.homogeneousSection (𝕜 := ℂ) (n := 1) 1 (MvPolynomial.X 0) x.1 =
        (TauCeti.holomorphicStructureSheaf.ofContMDiff
          (fun y : ↥(p1AffineOpen 0 ⊓ p1AffineOpen 1) => p1ZInv y.1) _ x) *
          Projectivization.homogeneousSection (𝕜 := ℂ) (n := 1) 1 (MvPolynomial.X 1) x.1
      rw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
        Projectivization.homogeneousSection_def, Projectivization.homogeneousSection_def]
      simp only [p1ZInv, Projectivization.twistTransition_def, zpow_one, MvPolynomial.eval_X]
      have h1 : x.1.rep 1 ≠ 0 := (Projectivization.mem_affineOpen_iff 1 x.1).1 x.2.2
      have ha := Projectivization.rep_indexAt_twistCore_ne_zero (𝕜 := ℂ) (1 : ℤ) x.1
      field_simp)
    rw [hsc, add_sub_cancel_right]
  have hdeg : ∀ (U : Opens X1) (s : LocalFrame 1 P1 L U),
      F.g.hom.app (op U) (F.frameSection U s) = p1ConstOne U := by
    intro U s
    rw [F.degree_one]
    dsimp only [p1ConstOne, constantSheafAdj, constantSheaf, TopCat.Sheaf.constZ]
    rw [Adjunction.comp_unit_app]
    simp only [constantPresheafAdj_unit_app, sheafificationAdjunction_unit_app]
    exact (NatTrans.naturality_apply
      (toSheafify (Opens.grothendieckTopology X1)
        ((Functor.const (Opens X1)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
      (Limits.terminal.from U).op (ULift.up (1 : ℤ))).symm
  have hconst_res : ∀ {U V : Opens X1} (h : V ≤ U),
      (TopCat.Sheaf.constZ X1).obj.map (homOfLE h).op (p1ConstOne U) = p1ConstOne V := by
    intro U V h
    exact (NatTrans.naturality_apply
      (toSheafify (Opens.grothendieckTopology X1)
        ((Functor.const (Opens X1)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
      (homOfLE h).op (ULift.up (1 : ℤ))).symm
  have hmv1 := mv_extClass_eq_of_lift (p1AffineOpen 0) (p1AffineOpen 1) F.shortExact
    p1ZInvUnit (F.frameSection _ (p1Frame 0)) (F.frameSection _ (p1Frame 1))
    (p1ConstOne (p1AffineOpen 0 ⊔ p1AffineOpen 1)) hdiff1
    ((hdeg _ _).trans (hconst_res le_sup_left).symm)
    ((hdeg _ _).trans (hconst_res le_sup_right).symm)
  -- Step 2: exponential boundary via Mayer–Vietoris on (Wpos, Wneg)
  let zInvW := (exponentialSequence 1 P1).X₃.obj.map (homOfLE p1WPos_sup_p1WNeg.le).op p1ZInvUnit
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hA2 : (exponentialSequence 1 P1).g.hom.app (op p1WPos) p1LogPos =
      (exponentialSequence 1 P1).X₃.obj.map (homOfLE le_sup_left).op zInvW := by
    apply Additive.toMul.injective
    apply Units.ext
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    refine (exponentialSequence_g_apply 1 P1 p1WPos p1LogPos x).trans ?_
    dsimp only [zInvW]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    rw [p1LogPos, TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
    have hmul : 2 * Real.pi * Complex.I * -(Complex.log (p1Z x.1) / (2 * Real.pi * Complex.I)) =
        -Complex.log (p1Z x.1) := by field_simp
    rw [hmul, Complex.exp_neg, Complex.exp_log (show p1Z x.1 ≠ 0 from
      Projectivization.twistTransition_ne_zero 1 x.2.1.2 x.2.1.1)]
    have hrhs : TauCeti.holomorphicStructureSheaf.toFun _ _ _
        ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.map
          (homOfLE (le_sup_left.trans p1WPos_sup_p1WNeg.le)).op
          (Additive.toMul p1ZInvUnit).val) x = p1ZInv x.1 := by
      rw [TauCeti.holomorphicStructureSheaf.map_apply]
      exact TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ _
    refine (?_ : (p1Z x.1)⁻¹ = p1ZInv x.1).trans hrhs.symm
    simp [p1Z, p1ZInv, Projectivization.twistTransition_def, zpow_one]
  have hB2 : (exponentialSequence 1 P1).g.hom.app (op p1WNeg) p1LogNeg =
      (exponentialSequence 1 P1).X₃.obj.map (homOfLE le_sup_right).op zInvW := by
    apply Additive.toMul.injective
    apply Units.ext
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    refine (exponentialSequence_g_apply 1 P1 p1WNeg p1LogNeg x).trans ?_
    dsimp only [zInvW]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    rw [p1LogNeg, TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
    have hmul : 2 * Real.pi * Complex.I *
        -((Complex.log (-p1Z x.1) + Real.pi * Complex.I) / (2 * Real.pi * Complex.I)) =
        -(Complex.log (-p1Z x.1) + Real.pi * Complex.I) := by field_simp
    rw [hmul, Complex.exp_neg, Complex.exp_add,
      Complex.exp_log (neg_ne_zero.mpr (show p1Z x.1 ≠ 0 from
        Projectivization.twistTransition_ne_zero 1 x.2.1.2 x.2.1.1)), Complex.exp_pi_mul_I]
    simp only [mul_neg_one, neg_neg]
    have hrhs : TauCeti.holomorphicStructureSheaf.toFun _ _ _
        ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.map
          (homOfLE (le_sup_right.trans p1WPos_sup_p1WNeg.le)).op
          (Additive.toMul p1ZInvUnit).val) x = p1ZInv x.1 := by
      rw [TauCeti.holomorphicStructureSheaf.map_apply]
      exact TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ _
    refine (?_ : (p1Z x.1)⁻¹ = p1ZInv x.1).trans hrhs.symm
    simp [p1Z, p1ZInv, Projectivization.twistTransition_def, zpow_one]
  have hdiff2 : (exponentialSequence 1 P1).X₂.obj.map (homOfLE inf_le_left).op p1LogPos -
      (exponentialSequence 1 P1).X₂.obj.map (homOfLE inf_le_right).op p1LogNeg =
      (exponentialSequence 1 P1).f.hom.app (op (p1WPos ⊓ p1WNeg)) p1JumpSecExists.1 := by
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    let aPos : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.obj (op (p1WPos ⊓ p1WNeg)) :=
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.map (homOfLE inf_le_left).op p1LogPos
    let aNeg : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.obj (op (p1WPos ⊓ p1WNeg)) :=
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.map (homOfLE inf_le_right).op p1LogNeg
    change (aPos - aNeg) x = _
    rw [TauCeti.holomorphicStructureSheaf.sub_apply]
    have haPos : aPos x = -(Complex.log (p1Z x.1) / (2 * Real.pi * Complex.I)) := by
      dsimp only [aPos]; rw [TauCeti.holomorphicStructureSheaf.map_apply, p1LogPos,
        TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
    have haNeg : aNeg x = -((Complex.log (-p1Z x.1) + Real.pi * Complex.I) / (2 * Real.pi * Complex.I)) := by
      dsimp only [aNeg]; rw [TauCeti.holomorphicStructureSheaf.map_apply, p1LogNeg,
        TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
    rw [haPos, haNeg]
    have hx_mem : x.1 ∈ p1WUp ⊔ p1WLo := p1WUp_sup_p1WLo.symm ▸ x.2
    rcases hx_mem with hup | hlo
    · have hnat : (exponentialSequence 1 P1).X₂.obj.map
          (homOfLE (p1WUp_sup_p1WLo ▸ le_sup_left : p1WUp ≤ p1WPos ⊓ p1WNeg)).op
          ((exponentialSequence 1 P1).f.hom.app (op (p1WPos ⊓ p1WNeg)) p1JumpSecExists.1) = 0 := by
        have h := congrArg (fun m => m p1JumpSecExists.1)
          ((exponentialSequence 1 P1).f.hom.naturality
            (homOfLE (p1WUp_sup_p1WLo ▸ le_sup_left : p1WUp ≤ p1WPos ⊓ p1WNeg)).op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
        erw [p1JumpSecExists.2.1, map_zero] at h
        exact h.symm
      have hval := congrArg
        (fun g : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.obj (op p1WUp) =>
          g ⟨x.1, hup⟩) hnat
      erw [TauCeti.holomorphicStructureSheaf.map_apply,
        TauCeti.holomorphicStructureSheaf.zero_apply] at hval
      refine (?_ : _ = (0 : ℂ)).trans hval.symm
      · rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hup.2]
        push_cast; field_simp; ring
    · have hnat : (exponentialSequence 1 P1).X₂.obj.map
          (homOfLE (p1WUp_sup_p1WLo ▸ le_sup_right : p1WLo ≤ p1WPos ⊓ p1WNeg)).op
          ((exponentialSequence 1 P1).f.hom.app (op (p1WPos ⊓ p1WNeg)) p1JumpSecExists.1) =
          algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.obj (op p1WLo))
            (1 : ℂ) := by
        have h := congrArg (fun m => m p1JumpSecExists.1)
          ((exponentialSequence 1 P1).f.hom.naturality
            (homOfLE (p1WUp_sup_p1WLo ▸ le_sup_right : p1WLo ≤ p1WPos ⊓ p1WNeg)).op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
        erw [p1JumpSecExists.2.2] at h
        have hf := exponentialSequence_f_on_constant 1 P1 p1WLo (ULift.up.{0} 1)
        simp only [Int.cast_one] at hf
        exact h.symm.trans hf
      have hval := congrArg
        (fun g : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) P1).obj.obj (op p1WLo) =>
          g ⟨x.1, hlo⟩) hnat
      erw [TauCeti.holomorphicStructureSheaf.map_apply,
        TauCeti.holomorphicStructureSheaf.algebraMap_apply] at hval
      refine (?_ : _ = (1 : ℂ)).trans hval.symm
      · rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hlo.2]
        push_cast; field_simp; ring
  have hmv2 := mv_extClass_eq_of_lift p1WPos p1WNeg (exponentialSequence_shortExact 1 P1)
    p1JumpSecExists.1 p1LogPos p1LogNeg zInvW hdiff2 hA2 hB2
  have hincl : TopCat.Sheaf.MayerVietoris.incl p1WPos_sup_p1WNeg.ge ≫
      (TopCat.Sheaf.freeYonedaHomEquiv (p1WPos ⊔ p1WNeg) (exponentialSequence 1 P1).X₃).symm zInvW =
      (TopCat.Sheaf.freeYonedaHomEquiv (p1AffineOpen 0 ⊓ p1AffineOpen 1)
        (exponentialSequence 1 P1).X₃).symm p1ZInvUnit := by
    apply (TopCat.Sheaf.freeYonedaHomEquiv _ _).injective
    rw [TopCat.Sheaf.MayerVietoris.freeYonedaHomEquiv_incl_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    dsimp only [zInvW]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    simp
  rw [exponentialChernClass_eq_delta, Sheaf.H.δ, hline]
  change (Abelian.Ext.mk₀ _).comp (F.shortExact.extClass.comp
    (exponentialSequence_shortExact 1 P1).extClass (by omega)) (zero_add 2) = _
  rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (by omega) (by omega)]
  erw [← hmv1, Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by omega), ← hincl,
    ← Abelian.Ext.mk₀_comp_mk₀,
    Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), ← hmv2]

section Singular

attribute [-instance] Linear.preadditiveIntLinear

/-- Postcomposing a span-singleton morphism with a linear map that kills the
spanning element gives zero. -/
private theorem p1ToSpanSingletonCompEqZero {M₁ M₂ : ModuleCat.{0} ℤ} (f : M₁ ⟶ M₂) (x : M₁)
    (h : f.hom x = 0) :
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M₁ x) ≫ f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply, LinearMap.map_smul, one_smul, h, smul_zero,
    ModuleCat.hom_zero, LinearMap.zero_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Kronecker adjointness between simplicial cochain Mayer–Vietoris `δ` and chain `δ`. -/
private lemma kronecker_mayerVietorisδ
    {X₁ X₂ X₃ X₄ : SSet.{0}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t] (R M : ModuleCat.{0} ℤ) (n : ℕ)
    (α : ((X₁.chainComplex R).linearYonedaObj ℤ M).homology n) :
    TauCeti.ChainComplex.kronecker ℤ (X₄.chainComplex R) M (n + 1)
      (SSet.mayerVietorisCochainδ R ℤ M sq n (n + 1) rfl α) =
    SSet.mayerVietorisδ R sq (n + 1) n rfl ≫
      TauCeti.ChainComplex.kronecker ℤ (X₁.chainComplex R) M n α := by
  let Sc := (sq.map ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R)).shortComplex
  let hSc : Sc.ShortExact := SSet.shortExact_mayerVietorisShortComplex R sq
  let Scc := SSet.mayerVietorisCochainShortComplex R ℤ M sq.toCommSq
  let hScc : Scc.ShortExact := SSet.shortExact_mayerVietorisCochainShortComplex R ℤ M sq
  obtain ⟨c₁, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n α
  have hgepi : Function.Surjective (Scc.g.f n).hom :=
    (ModuleCat.epi_iff_surjective (Scc.g.f n)).mp (hScc.map_of_exact (HomologicalComplex.eval _ _ n)).epi_g
  obtain ⟨c₂, hc₂⟩ := hgepi (Scc.X₃.iCycles n c₁)
  have hdc₂_zero : Scc.g.f (n + 1) (Scc.X₂.d n (n + 1) c₂) = 0 := by
    have hcomm := ConcreteCategory.congr_hom (Scc.g.comm n (n + 1)) c₂
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hc₂] at hcomm
    rw [← hcomm, ← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]
    simp
  obtain ⟨c₃, hc₃⟩ :=
    ((ShortComplex.moduleCat_exact_iff (Scc.map (HomologicalComplex.eval _ _ (n + 1)))).mp
      (hScc.map_of_exact (HomologicalComplex.eval _ _ (n + 1))).exact) _ hdc₂_zero
  letI : Module ℤ ((X₁.chainComplex R).X n ⟶ M) := Linear.homModule _ _
  letI : Module ℤ ((X₄.chainComplex R).X (n + 1) ⟶ M) := Linear.homModule _ _
  have hδc : hScc.δ n (n + 1) rfl (Scc.X₃.homologyπ n c₁) =
      Scc.X₁.homologyπ (n + 1) (Scc.X₁.liftCycles
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Scc.X₁.X (n + 1)) c₃))
        (n + 2) (by simp) (p1ToSpanSingletonCompEqZero (Scc.X₁.d (n + 1) (n + 2)) c₃ (by
          apply (ModuleCat.mono_iff_injective (Scc.f.f (n + 2))).mp
            (hScc.map_of_exact (HomologicalComplex.eval _ _ (n + 2))).mono_f
          rw [map_zero]
          erw [← ConcreteCategory.comp_apply, ← Scc.f.comm, ConcreteCategory.comp_apply]
          erw [hc₃]
          rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
          simp)) 1) := by
    let φ₁ : ModuleCat.of ℤ ℤ ⟶ Scc.X₃.X n :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Scc.X₃.X n) (Scc.X₃.iCycles n c₁))
    let φ₂ : ModuleCat.of ℤ ℤ ⟶ Scc.X₂.X n :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Scc.X₂.X n) c₂)
    let φ₃ : ModuleCat.of ℤ ℤ ⟶ Scc.X₁.X (n + 1) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Scc.X₁.X (n + 1)) c₃)
    have h := hScc.δ_eq n (n + 1) rfl φ₁
      (p1ToSpanSingletonCompEqZero (Scc.X₃.d n (n + 1)) (Scc.X₃.iCycles n c₁) (by
        change (Scc.X₃.iCycles n ≫ Scc.X₃.d n (n + 1)) c₁ = 0
        simp))
      φ₂ (ModuleCat.hom_ext <| by
        dsimp only [φ₁, φ₂]
        rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
          LinearMap.comp_toSpanSingleton, hc₂])
      φ₃ (ModuleCat.hom_ext <| by
        dsimp only [φ₂, φ₃]
        rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
          LinearMap.comp_toSpanSingleton, LinearMap.comp_toSpanSingleton]
        exact congrArg (LinearMap.toSpanSingleton ℤ (Scc.X₂.X (n + 1))) hc₃)
      (n + 2) (by simp)
    have h1 := ConcreteCategory.congr_hom h (1 : ℤ)
    have hlift : Scc.X₃.liftCycles φ₁ (n + 1) (by simp)
        (p1ToSpanSingletonCompEqZero (Scc.X₃.d n (n + 1)) (Scc.X₃.iCycles n c₁) (by
          change (Scc.X₃.iCycles n ≫ Scc.X₃.d n (n + 1)) c₁ = 0
          simp)) 1 = c₁ := by
      apply (ModuleCat.mono_iff_injective (Scc.X₃.iCycles n)).mp inferInstance
      change (Scc.X₃.liftCycles φ₁ (n + 1) (by simp)
        (p1ToSpanSingletonCompEqZero (Scc.X₃.d n (n + 1)) (Scc.X₃.iCycles n c₁) (by
          change (Scc.X₃.iCycles n ≫ Scc.X₃.d n (n + 1)) c₁ = 0
          simp)) ≫ Scc.X₃.iCycles n) 1 = _
      rw [HomologicalComplex.liftCycles_i]
      simp only [φ₁, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
      exact @one_smul ℤ ((X₁.chainComplex R).X n ⟶ M) _
        ((@Module.toDistribMulAction ℤ ((X₁.chainComplex R).X n ⟶ M) _ _ (inferInstance : Module ℤ ((X₁.chainComplex R).X n ⟶ M))).toMulAction)
        ((ConcreteCategory.hom (HomologicalComplex.iCycles Scc.X₃ n)) c₁)
    simpa [hlift] using h1
  let c₃_a : (X₂.chainComplex R).X n ⟶ M :=
    (biprod.fst (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
      (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).f n c₂
  let c₃_b : (X₃.chainComplex R).X n ⟶ M :=
    (biprod.snd (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
      (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).f n c₂
  ext x
  obtain ⟨z₄, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ (n + 1) x
  have hgepi_z : Function.Surjective (Sc.g.f (n + 1)).hom :=
    (ModuleCat.epi_iff_surjective (Sc.g.f (n + 1))).mp
      (hSc.map_of_exact (HomologicalComplex.eval _ _ (n + 1))).epi_g
  obtain ⟨z₂, hz₂⟩ := hgepi_z (Sc.X₃.iCycles (n + 1) z₄)
  have hdz₂_zero : Sc.g.f n (Sc.X₂.d (n + 1) n z₂) = 0 := by
    have hcomm := ConcreteCategory.congr_hom (Sc.g.comm (n + 1) n) z₂
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz₂] at hcomm
    rw [← hcomm, ← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]
    simp
  obtain ⟨z₁, hz₁⟩ :=
    ((ShortComplex.moduleCat_exact_iff (Sc.map (HomologicalComplex.eval _ _ n))).mp
      (hSc.map_of_exact (HomologicalComplex.eval _ _ n)).exact) _ hdz₂_zero
  have hδz : hSc.δ (n + 1) n rfl (Sc.X₃.homologyπ (n + 1) z₄) =
      Sc.X₁.homologyπ n (Sc.X₁.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z₁))
        ((ComplexShape.down ℕ).next n) rfl (p1ToSpanSingletonCompEqZero
          (Sc.X₁.d n ((ComplexShape.down ℕ).next n)) z₁ (by
          apply (ModuleCat.mono_iff_injective (Sc.f.f _)).mp
            (hSc.map_of_exact (HomologicalComplex.eval _ _ _)).mono_f
          rw [map_zero]
          erw [← ConcreteCategory.comp_apply, ← Sc.f.comm, ConcreteCategory.comp_apply]
          erw [hz₁]
          rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
          simp)) 1) := by
    let ψ₄ : ModuleCat.of ℤ ℤ ⟶ Sc.X₃.X (n + 1) := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (Sc.X₃.iCycles (n + 1) z₄))
    let ψ₂ : ModuleCat.of ℤ ℤ ⟶ Sc.X₂.X (n + 1) := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z₂)
    let ψ₁ : ModuleCat.of ℤ ℤ ⟶ Sc.X₁.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z₁)
    have h := hSc.δ_eq (n + 1) n rfl ψ₄
      (p1ToSpanSingletonCompEqZero (Sc.X₃.d (n + 1) n) (Sc.X₃.iCycles (n + 1) z₄) (by
        change (Sc.X₃.iCycles (n + 1) ≫ Sc.X₃.d (n + 1) n) z₄ = 0
        simp))
      ψ₂ (ModuleCat.hom_ext <| by
        dsimp only [ψ₂, ψ₄]
        rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
          LinearMap.comp_toSpanSingleton, hz₂]
        rfl)
      ψ₁ (ModuleCat.hom_ext <| by
        dsimp only [ψ₁, ψ₂]
        rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
        change (Sc.f.f n).hom ∘ₗ LinearMap.toSpanSingleton ℤ (Sc.X₁.X n) z₁ =
          (Sc.X₂.d (n + 1) n).hom ∘ₗ LinearMap.toSpanSingleton ℤ (Sc.X₂.X (n + 1)) z₂
        rw [LinearMap.comp_toSpanSingleton, LinearMap.comp_toSpanSingleton]
        exact congrArg (LinearMap.toSpanSingleton ℤ (Sc.X₂.X n)) hz₁)
      ((ComplexShape.down ℕ).next n) rfl
    have h1 := ConcreteCategory.congr_hom h (1 : ℤ)
    have hlift : Sc.X₃.liftCycles ψ₄ n (by simp)
        (p1ToSpanSingletonCompEqZero (Sc.X₃.d (n + 1) n) (Sc.X₃.iCycles (n + 1) z₄) (by
          change (Sc.X₃.iCycles (n + 1) ≫ Sc.X₃.d (n + 1) n) z₄ = 0
          simp)) 1 = z₄ := by
      apply (ModuleCat.mono_iff_injective (Sc.X₃.iCycles (n + 1))).mp inferInstance
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
      simp only [ψ₄, ModuleCat.hom_ofHom]
      erw [LinearMap.toSpanSingleton_apply]
      exact @one_smul ℤ ↥(Sc.X₃.X (n + 1)) _
        ((@Module.toDistribMulAction ℤ ↥(Sc.X₃.X (n + 1)) _ _ (inferInstance : Module ℤ ↥(Sc.X₃.X (n + 1)))).toMulAction)
        ((ConcreteCategory.hom (HomologicalComplex.iCycles Sc.X₃ (n + 1))) z₄)
    simp only [ConcreteCategory.comp_apply, hlift] at h1
    exact h1
  rw [ConcreteCategory.comp_apply, SSet.mayerVietorisCochainδ_def R ℤ M sq n (n + 1) rfl,
    SSet.mayerVietorisδ_def R sq (n + 1) n rfl]
  rw [hδc, ← ConcreteCategory.comp_apply, TauCeti.ChainComplex.kronecker_homologyπ,
    ConcreteCategory.comp_apply]
  have hlc3 : Scc.X₁.iCycles (n + 1)
      (Scc.X₁.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Scc.X₁.X (n + 1)) c₃))
        (n + 2) (by simp) (p1ToSpanSingletonCompEqZero (Scc.X₁.d (n + 1) (n + 2)) c₃ (by
          apply (ModuleCat.mono_iff_injective (Scc.f.f (n + 2))).mp
            (hScc.map_of_exact (HomologicalComplex.eval _ _ (n + 2))).mono_f
          rw [map_zero]
          erw [← ConcreteCategory.comp_apply, ← Scc.f.comm, ConcreteCategory.comp_apply]
          erw [hc₃]
          rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
          simp)) 1) = c₃ := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
    exact @one_smul ℤ ((X₄.chainComplex R).X (n + 1) ⟶ M) _
      ((@Module.toDistribMulAction ℤ ((X₄.chainComplex R).X (n + 1) ⟶ M) _ _ (inferInstance : Module ℤ ((X₄.chainComplex R).X (n + 1) ⟶ M))).toMulAction) c₃
  erw [hlc3, hδz]
  have hlc1 : Sc.X₁.iCycles n
      (Sc.X₁.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z₁))
        ((ComplexShape.down ℕ).next n) rfl (p1ToSpanSingletonCompEqZero
          (Sc.X₁.d n ((ComplexShape.down ℕ).next n)) z₁ (by
          apply (ModuleCat.mono_iff_injective (Sc.f.f _)).mp
            (hSc.map_of_exact (HomologicalComplex.eval _ _ _)).mono_f
          rw [map_zero]
          erw [← ConcreteCategory.comp_apply, ← Sc.f.comm, ConcreteCategory.comp_apply]
          erw [hz₁]
          rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
          simp)) 1) = z₁ := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
    simp only [ModuleCat.hom_ofHom]
    erw [LinearMap.toSpanSingleton_apply]
    exact @one_smul ℤ ↥(Sc.X₁.X n) _
      ((@Module.toDistribMulAction ℤ ↥(Sc.X₁.X n) _ _ (inferInstance : Module ℤ ↥(Sc.X₁.X n))).toMulAction) z₁
  have hRHS : (ConcreteCategory.hom
        (TauCeti.ChainComplex.kronecker ℤ (X₁.chainComplex R) M n
          ((ConcreteCategory.hom (HomologicalComplex.homologyπ ((X₁.chainComplex R).linearYonedaObj ℤ M) n)) c₁)))
      ((ConcreteCategory.hom (HomologicalComplex.homologyπ Sc.X₁ n))
        ((ConcreteCategory.hom
          (HomologicalComplex.liftCycles Sc.X₁ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z₁))
            ((ComplexShape.down ℕ).next n) rfl (p1ToSpanSingletonCompEqZero
              (Sc.X₁.d n ((ComplexShape.down ℕ).next n)) z₁ (by
              apply (ModuleCat.mono_iff_injective (Sc.f.f _)).mp
                (hSc.map_of_exact (HomologicalComplex.eval _ _ _)).mono_f
              rw [map_zero]
              erw [← ConcreteCategory.comp_apply, ← Sc.f.comm, ConcreteCategory.comp_apply]
              erw [hz₁]
              rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
              simp)))) 1)) =
      (ConcreteCategory.hom (HomologicalComplex.iCycles ((X₁.chainComplex R).linearYonedaObj ℤ M) n c₁)) z₁ := by
    show (ConcreteCategory.hom (HomologicalComplex.homologyπ Sc.X₁ n ≫
        TauCeti.ChainComplex.kronecker ℤ (X₁.chainComplex R) M n
          ((ConcreteCategory.hom (HomologicalComplex.homologyπ ((X₁.chainComplex R).linearYonedaObj ℤ M) n)) c₁)))
      ((ConcreteCategory.hom (HomologicalComplex.liftCycles Sc.X₁ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z₁))
              ((ComplexShape.down ℕ).next n) rfl (p1ToSpanSingletonCompEqZero
                (Sc.X₁.d n ((ComplexShape.down ℕ).next n)) z₁ (by
                apply (ModuleCat.mono_iff_injective (Sc.f.f _)).mp
                  (hSc.map_of_exact (HomologicalComplex.eval _ _ _)).mono_f
                rw [map_zero]
                erw [← ConcreteCategory.comp_apply, ← Sc.f.comm, ConcreteCategory.comp_apply]
                erw [hz₁]
                rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
                simp)))) 1) =
      (ConcreteCategory.hom (HomologicalComplex.iCycles ((X₁.chainComplex R).linearYonedaObj ℤ M) n c₁)) z₁
    erw [TauCeti.ChainComplex.kronecker_homologyπ]
    rw [ConcreteCategory.comp_apply, hlc1]
    simp [Sc]
  rw [hRHS]
  have hpair : (ConcreteCategory.hom c₃)
        ((ConcreteCategory.hom (HomologicalComplex.iCycles Sc.X₃ (n + 1))) z₄) =
      (ConcreteCategory.hom ((ConcreteCategory.hom (HomologicalComplex.iCycles Scc.X₃ n)) c₁)) z₁ := by
    let u : (X₂.chainComplex R).X (n + 1) :=
      (biprod.fst (X := X₂.chainComplex R) (Y := X₃.chainComplex R)).f (n + 1) z₂
    let v : (X₃.chainComplex R).X (n + 1) :=
      (biprod.snd (X := X₂.chainComplex R) (Y := X₃.chainComplex R)).f (n + 1) z₂
    have hsum : (SSet.chainComplexMap r R).f (n + 1) u +
        (SSet.chainComplexMap b R).f (n + 1) v = Sc.X₃.iCycles (n + 1) z₄ := by
      have hdesc : (biprod.fst ≫ SSet.chainComplexMap r R +
          biprod.snd ≫ SSet.chainComplexMap b R).f (n + 1) =
          (biprod.desc (SSet.chainComplexMap r R) (SSet.chainComplexMap b R)).f (n + 1) :=
        congrArg (fun φ : (X₂.chainComplex R ⊞ X₃.chainComplex R) ⟶ X₄.chainComplex R => φ.f (n + 1))
          (by exact biprod.desc_eq.symm)
      rw [← hz₂]
      exact (ConcreteCategory.congr_hom hdesc z₂)
    have hdu : (X₂.chainComplex R).d (n + 1) n u = (SSet.chainComplexMap t R).f n z₁ := by
      have hcomm := ConcreteCategory.congr_hom
        ((biprod.fst (X := X₂.chainComplex R) (Y := X₃.chainComplex R)).comm (n + 1) n) z₂
      have hf : ((Sc.f ≫ biprod.fst).f n) z₁ = (SSet.chainComplexMap t R).f n z₁ := by
        change ((biprod.lift (SSet.chainComplexMap t R) (-SSet.chainComplexMap l R) ≫
          biprod.fst).f n) z₁ = _
        simp
      rw [← hf, HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
      erw [hz₁]
      exact hcomm
    have hdv : (X₃.chainComplex R).d (n + 1) n v = -((SSet.chainComplexMap l R).f n z₁) := by
      have hcomm := ConcreteCategory.congr_hom
        ((biprod.snd (X := X₂.chainComplex R) (Y := X₃.chainComplex R)).comm (n + 1) n) z₂
      have hf : ((Sc.f ≫ biprod.snd).f n) z₁ = -((SSet.chainComplexMap l R).f n z₁) := by
        change ((biprod.lift (SSet.chainComplexMap t R) (-SSet.chainComplexMap l R) ≫
          biprod.snd).f n) z₁ = _
        simp
      rw [← hf, HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
      erw [hz₁]
      exact hcomm
    have hda : (SSet.chainComplexMap r R).f (n + 1) ≫ c₃ =
        (X₂.chainComplex R).d (n + 1) n ≫ c₃_a := by
      have h1 : ((biprod.fst (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
            (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).f (n + 1))
          ((ConcreteCategory.hom (Scc.map (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.up ℕ) (n + 1))).f) c₃) =
        ((biprod.fst (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
            (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).f (n + 1))
          ((ConcreteCategory.hom (Scc.X₂.d n (n + 1))) c₂) := by
        rw [hc₃]
      have hL : ((biprod.fst (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
            (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).f (n + 1)) (Scc.f.f (n + 1) c₃) =
          (SSet.chainComplexMap r R).f (n + 1) ≫ c₃ := by
        rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f]
        simp [Scc, SSet.mayerVietorisCochainShortComplex]
      have hR : ((biprod.fst (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
            (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).f (n + 1)) (Scc.X₂.d n (n + 1) c₂) =
          (X₂.chainComplex R).d (n + 1) n ≫ c₃_a := by
        rw [← ConcreteCategory.comp_apply,
          ← (biprod.fst (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
            (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).comm n (n + 1),
          ConcreteCategory.comp_apply]
        exact TauCeti.ChainComplex.linearYonedaObj_d_apply (X := X₂.chainComplex R)
          (k := ℤ) (Y := M) n (n + 1) c₃_a
      exact hL.symm.trans (h1.trans hR)
    have hdb : (SSet.chainComplexMap b R).f (n + 1) ≫ c₃ =
        (X₃.chainComplex R).d (n + 1) n ≫ c₃_b := by
      have h1 : ((biprod.snd (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
            (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).f (n + 1))
          ((ConcreteCategory.hom (Scc.map (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.up ℕ) (n + 1))).f) c₃) =
        ((biprod.snd (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
            (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).f (n + 1))
          ((ConcreteCategory.hom (Scc.X₂.d n (n + 1))) c₂) := by
        rw [hc₃]
      have hL : ((biprod.snd (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
            (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).f (n + 1)) (Scc.f.f (n + 1) c₃) =
          (SSet.chainComplexMap b R).f (n + 1) ≫ c₃ := by
        rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f]
        simp [Scc, SSet.mayerVietorisCochainShortComplex]
      have hR : ((biprod.snd (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
            (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).f (n + 1)) (Scc.X₂.d n (n + 1) c₂) =
          (X₃.chainComplex R).d (n + 1) n ≫ c₃_b := by
        rw [← ConcreteCategory.comp_apply,
          ← (biprod.snd (X := (X₂.chainComplex R).linearYonedaObj ℤ M)
            (Y := (X₃.chainComplex R).linearYonedaObj ℤ M)).comm n (n + 1),
          ConcreteCategory.comp_apply]
        exact TauCeti.ChainComplex.linearYonedaObj_d_apply (X := X₃.chainComplex R)
          (k := ℤ) (Y := M) n (n + 1) c₃_b
      exact hL.symm.trans (h1.trans hR)
    have hdiff : Scc.X₃.iCycles n c₁ =
        (SSet.chainComplexMap t R).f n ≫ c₃_a - (SSet.chainComplexMap l R).f n ≫ c₃_b := by
      rw [← hc₂]
      simp only [Scc, SSet.mayerVietorisCochainShortComplex]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simp only [HomologicalComplex.biprod_desc_f_apply, LinearMap.add_apply, LinearMap.neg_apply,
        sub_eq_add_neg] <;> rfl
    have h1 : (ConcreteCategory.hom c₃) ((ConcreteCategory.hom ((SSet.chainComplexMap r R).f (n + 1))) u) =
        (ConcreteCategory.hom ((SSet.chainComplexMap t R).f n ≫ c₃_a)) z₁ := by
      rw [← ConcreteCategory.comp_apply, hda, ConcreteCategory.comp_apply, hdu,
        ← ConcreteCategory.comp_apply]
    have h2 : (ConcreteCategory.hom c₃) ((ConcreteCategory.hom ((SSet.chainComplexMap b R).f (n + 1))) v) =
        -((ConcreteCategory.hom ((SSet.chainComplexMap l R).f n ≫ c₃_b)) z₁) := by
      rw [← ConcreteCategory.comp_apply, hdb, ConcreteCategory.comp_apply, hdv, map_neg,
        ← ConcreteCategory.comp_apply]
    rw [← hsum, map_add, h1, h2, hdiff]
    show (ConcreteCategory.hom ((SSet.chainComplexMap t R).f n ≫ c₃_a)) z₁ +
        -((ConcreteCategory.hom ((SSet.chainComplexMap l R).f n ≫ c₃_b)) z₁) =
      ((ConcreteCategory.hom ((SSet.chainComplexMap t R).f n ≫ c₃_a)) -
        (ConcreteCategory.hom ((SSet.chainComplexMap l R).f n ≫ c₃_b))) z₁
    rw [LinearMap.sub_apply, sub_eq_add_neg]
  exact hpair

set_option backward.isDefEq.respectTransparency false in
/-- Kronecker adjointness between singular cohomology Mayer–Vietoris `δ` and singular homology `δ`. -/
private lemma singularKronecker_singularCohomologyMayerVietorisδ
    (R M : ModuleCat.{0} ℤ) {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (α : (TopCat.of ↥(U ∩ V)).singularCohomology R ℤ M n) :
    X.singularKronecker (R := R) (M := M) ℤ (n + 1)
      (TopCat.singularCohomologyMayerVietorisδ R ℤ M hU hV hUV n (n + 1) rfl α) =
    TopCat.mayerVietorisδ R hU hV hUV (n + 1) n rfl ≫
      (TopCat.of ↥(U ∩ V)).singularKronecker (R := R) (M := M) ℤ n α := by
  have := TauCeti.isIso_homologyMap_smallSingularChainι R ![U, V] (hU.vecCons hV)
    ((U.iUnion_vecCons_pair V).trans hUV) (n + 1)
  rw [TopCat.singularKronecker_def, TopCat.singularKronecker_def]
  rw [← cancel_epi (SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R (n + 1)),
    TopCat.homologyMap_ι_comp_mayerVietorisδ_assoc R hU hV hUV (n + 1) n rfl]
  erw [← TauCeti.ChainComplex.kronecker_naturality
    (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι R) (n + 1)]
  change TauCeti.ChainComplex.kronecker ℤ _ M (n + 1)
    ((TopCat.singularCohomologyMayerVietorisδ R ℤ M hU hV hUV n (n + 1) rfl ≫
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (X.smallSingularSubcomplex ![U, V]).ι) (n + 1)) α) = _
  rw [TopCat.singularCohomologyMayerVietorisδ_comp_homologyMap R ℤ M hU hV hUV n (n + 1) rfl]
  exact kronecker_mayerVietorisδ (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V) R M n α

private abbrev p1U0 : Set X1 := (p1AffineOpen 0 : Set P1)
private abbrev p1U1 : Set X1 := (p1AffineOpen 1 : Set P1)
private abbrev p1U01 : TopCat.{0} := TopCat.of ↥(p1U0 ∩ p1U1)
private def p1VPos : Set p1U01 := {x | x.1 ∈ (p1WPos : Set P1)}
private def p1VNeg : Set p1U01 := {x | x.1 ∈ (p1WNeg : Set P1)}

private lemma p1VPos_isOpen : IsOpen p1VPos := p1WPos.isOpen.preimage continuous_subtypeVal
private lemma p1VNeg_isOpen : IsOpen p1VNeg := p1WNeg.isOpen.preimage continuous_subtypeVal
private lemma p1VPos_union_p1VNeg : p1VPos ∪ p1VNeg = Set.univ := by
  ext ⟨x, hx⟩
  simp only [Set.mem_union, p1VPos, p1VNeg, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact Set.ext_iff.mp (congrArg SetLike.coe p1WPos_sup_p1WNeg) x |>.mpr hx

private noncomputable def p1JumpClassExists :
    {u : (TopCat.of ↥(p1VPos ∩ p1VNeg)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 0 //
      ∀ x : ↥(p1VPos ∩ p1VNeg),
        TauCeti.singularCohomologyZeroEval x u = if 0 < (p1Z x.1.1).im then 0 else 1} :=
  ⟨_, (TauCeti.exists_singularCohomologyZeroEval_eq (X := TopCat.of ↥(p1VPos ∩ p1VNeg))
    (f := fun x : ↥(p1VPos ∩ p1VNeg) => if 0 < (p1Z x.1.1).im then (0 : ℤ) else 1) (by
      intro (x : ↥(p1VPos ∩ p1VNeg)) (y : ↥(p1VPos ∩ p1VNeg)) hxy
      obtain ⟨γ⟩ := hxy
      let γ' : Path (x : ↥(p1VPos ∩ p1VNeg)) y := γ
      have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (p1Z (γ' t).1.1).im) :=
        Complex.continuous_im.comp <|
          (Projectivization.contMDiffOn_twistTransition (𝕜 := ℂ) (n := 1) 1 1 0 ω).continuousOn.comp_continuous
            (continuous_subtypeVal.comp (continuous_subtypeVal.comp γ'.continuous))
            (fun t => ⟨(γ' t).1.2.2, (γ' t).1.2.1⟩)
      have hne : ∀ t : Set.Icc (0 : ℝ) 1, (p1Z (γ' t).1.1).im ≠ 0 := by
        intro t ht
        have hp := Complex.mem_slitPlane_iff.mp (γ' t).2.1.2 |>.resolve_right (not_not_intro ht)
        have hn := Complex.mem_slitPlane_iff.mp (γ' t).2.2.2 |>.resolve_right (by simp [ht])
        simp only [Complex.neg_re, neg_pos] at hn
        linarith
      by_cases hx : 0 < (p1Z x.1.1).im
      · have hy : 0 < (p1Z y.1.1).im := by
          by_contra hy'
          have hy'' : (p1Z y.1.1).im < 0 := lt_of_le_of_ne (not_lt.mp hy') (by simpa using hne 1)
          have hmem : (0 : ℝ) ∈ Set.Icc (p1Z y.1.1).im (p1Z x.1.1).im := ⟨hy''.le, hx.le⟩
          obtain ⟨t, ht0, ht⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
            (f := fun s : ℝ => if hs : s ∈ Set.Icc (0 : ℝ) 1 then (p1Z (γ' ⟨s, hs⟩).1.1).im else 0)
            (by
              rw [continuousOn_iff_continuous_restrict]
              exact hcont.congr fun ⟨s, hs⟩ => by simp only [Set.domRestrict_apply, dif_pos hs])
            (by simpa [γ'] using hmem)
          exact hne ⟨t, ht0⟩ (by simpa [ht0] using ht)
        simp [hx, hy]
      · have hy : ¬ 0 < (p1Z y.1.1).im := by
          intro hy'
          have hx'' : (p1Z x.1.1).im < 0 := lt_of_le_of_ne (not_lt.mp hx) (by simpa using hne 0)
          have hmem : (0 : ℝ) ∈ Set.Icc (p1Z x.1.1).im (p1Z y.1.1).im := ⟨hx''.le, hy'.le⟩
          obtain ⟨t, ht0, ht⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
            (f := fun s : ℝ => if hs : s ∈ Set.Icc (0 : ℝ) 1 then (p1Z (γ' ⟨s, hs⟩).1.1).im else 0)
            (by
              rw [continuousOn_iff_continuous_restrict]
              exact hcont.congr fun ⟨s, hs⟩ => by simp only [Set.domRestrict_apply, dif_pos hs])
            (by simpa [γ'] using hmem)
          exact hne ⟨t, ht0⟩ (by simpa [ht0] using ht)
        simp [hx, hy])).choose_spec⟩

private noncomputable def p1Alpha1 :
    p1U01.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1 :=
  TopCat.singularCohomologyMayerVietorisδ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ))
    p1VPos_isOpen p1VNeg_isOpen p1VPos_union_p1VNeg 0 1 rfl p1JumpClassExists.1

private noncomputable def p1Alpha2 :
    X1.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2 :=
  TopCat.singularCohomologyMayerVietorisδ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ))
    (p1AffineOpen 0).isOpen (p1AffineOpen 1).isOpen (congrArg SetLike.coe p1AffineOpen_sup) 1 2 rfl p1Alpha1

/-- Rotating the standard orthonormal basis of `ℂ` by multiplication by `Complex.I`
preserves the complex orientation. -/
private theorem p1OrientationAux (e : ℂ ≃ₗᵢ[ℝ] ℂ) (he : ∀ z, e z = Complex.I * z) :
    (Complex.orthonormalBasisOneI.map e).toBasis.orientation = Complex.orientation := by
  have hb0 : (Complex.orthonormalBasisOneI.map e) 0 = Complex.I := by simp [he]
  have hb1 : (Complex.orthonormalBasisOneI.map e) 1 = -1 := by simp [he]
  have hesymm : ∀ z, e.symm z = -Complex.I * z := fun z => by
    apply e.injective
    rw [LinearIsometryEquiv.apply_symm_apply, he]
    simp [← mul_assoc]
  rw [Complex.orientation, Module.Basis.orientation_eq_iff_det_pos]
  have hmap : (Complex.orthonormalBasisOneI.map e).toBasis =
      Complex.orthonormalBasisOneI.toBasis.map e.toLinearEquiv := rfl
  have hdet : (Complex.orthonormalBasisOneI.map e).toBasis.det ⇑Complex.basisOneI = 1 := by
    rw [hmap, Module.Basis.det_map, Module.Basis.det_apply]
    simp [Matrix.det_fin_two, Module.Basis.toMatrix_apply, hesymm,
      Complex.coe_basisOneI_repr, Complex.orthonormalBasisOneI_repr_apply]
  rw [hdet]; norm_num

/-- The orientation induced by a real-linear identification of `ℝ` with the orthogonal
complement of a unit vector via multiplication by `Complex.I` is the last-vector
orientation of the rotated basis `![I, -1]`. -/
private theorem p1EROrientationAux (b : OrthonormalBasis (Fin 2) ℝ ℂ) (hb0 : b 0 = Complex.I)
    (eR : ℝ ≃L[ℝ] (ℝ ∙ (b (Fin.last 1) : ℂ))ᗮ)
    (heR : ∀ t : ℝ, (eR t : ℂ) = t • Complex.I) :
    ((Module.Basis.singleton (Fin 1) ℝ).orientation.map (Fin 1) eR.toLinearEquiv) =
      b.orthogonalLast.toBasis.orientation := by
  have horth : (b.orthogonalLast 0 : ℂ) = Complex.I := by
    rw [OrthonormalBasis.coe_orthogonalLast_apply]
    simp [hb0]
  have hmap : ((Module.Basis.singleton (Fin 1) ℝ).map eR.toLinearEquiv) 0 =
      b.orthogonalLast.toBasis 0 := by
    ext
    show (((Module.Basis.singleton (Fin 1) ℝ).map eR.toLinearEquiv) 0 : ℂ) =
      (b.orthogonalLast 0 : ℂ)
    simp [heR, horth]
  have hdet : ((Module.Basis.singleton (Fin 1) ℝ).map eR.toLinearEquiv).det
      b.orthogonalLast.toBasis = 1 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_one]
    simp only [Module.Basis.toMatrix_apply, ← hmap, Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [← Module.Basis.orientation_map, Module.Basis.orientation_eq_iff_det_pos, hdet]
  norm_num

set_option backward.isDefEq.respectTransparency false in
/-- The iterated Mayer–Vietoris singular class `p1Alpha2` evaluates to `+1` on `[ℂℙ¹]`. -/
private lemma p1_iterated_mv_eval :
    SymplecticGeometry.complexManifoldEvalFundamentalClass (Fin 1 → ℂ) P1 (finrank_fin_fun ℂ)
      ((X1.integralCohomologyEquiv 2).symm p1Alpha2) = 1 := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let Z0 : ModuleCat.{0} ℤ := 𝟙_ (ModuleCat.{0} ℤ)
  let o := SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ) P1 (finrank_fin_fun ℂ)
  have hn : Module.finrank ℝ (Fin 1 → ℂ) = 2 := by simp
  let fund := o.fundamentalClass hn
  -- Step 1: reduce evaluation to pairing `p1JumpClass` with `δ_V (δ_U [ℂℙ¹])` in `H₀`.
  let φ : R ⟶ Z0 := TauCeti.integralCoeffIso.hom
  have heval_step :
      SymplecticGeometry.complexManifoldEvalFundamentalClass (Fin 1 → ℂ) P1 (finrank_fin_fun ℂ)
        ((X1.integralCohomologyEquiv 2).symm p1Alpha2) =
      ((TopCat.of ↥(p1VPos ∩ p1VNeg)).singularKronecker (R := Z0) (M := Z0) ℤ 0
        p1JumpClassExists.1).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map φ).app
          (TopCat.of ↥(p1VPos ∩ p1VNeg)))
          (TopCat.mayerVietorisδ R p1VPos_isOpen p1VNeg_isOpen p1VPos_union_p1VNeg 1 0 rfl
            (TopCat.mayerVietorisδ R (p1AffineOpen 0).isOpen (p1AffineOpen 1).isOpen
              (congrArg SetLike.coe p1AffineOpen_sup) 2 1 rfl fund))) := by
    rw [SymplecticGeometry.complexManifoldEvalFundamentalClass_def,
      TauCeti.HomologicalOrientation.evalFundamentalClass_apply,
      TauCeti.HomologicalOrientation.mapFundamentalClass_id]
    have hcoeff := congrArg (fun m => m.hom
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map φ).app X1 fund))
      (TopCat.singularKronecker_integralCohomologyEquiv X1 2
        ((X1.integralCohomologyEquiv 2).symm p1Alpha2))
    simp only [LinearEquiv.apply_symm_apply] at hcoeff
    have hcancel :
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
          TauCeti.integralCoeffIso.inv).app X1)
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map φ).app X1) fund) =
        fund := by
      have h2 : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map φ) ≫
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
            TauCeti.integralCoeffIso.inv)).app X1 = 𝟙 _ := by
        simp [φ, ← Functor.map_comp]
      exact ConcreteCategory.congr_hom h2 fund
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, hcancel] at hcoeff
    erw [← hcoeff]
    have hα2 : (X1.singularKronecker ℤ 2) p1Alpha2 =
        TopCat.mayerVietorisδ Z0 (p1AffineOpen 0).isOpen (p1AffineOpen 1).isOpen
          (congrArg SetLike.coe p1AffineOpen_sup) 2 1 rfl ≫
          (p1U01.singularKronecker ℤ 1) p1Alpha1 :=
      singularKronecker_singularCohomologyMayerVietorisδ Z0 Z0
        (p1AffineOpen 0).isOpen (p1AffineOpen 1).isOpen (congrArg SetLike.coe p1AffineOpen_sup) 1 p1Alpha1
    have hα1 : (p1U01.singularKronecker ℤ 1) p1Alpha1 =
        TopCat.mayerVietorisδ Z0 p1VPos_isOpen p1VNeg_isOpen p1VPos_union_p1VNeg 1 0 rfl ≫
          ((TopCat.of ↥(p1VPos ∩ p1VNeg)).singularKronecker ℤ 0) p1JumpClassExists.1 :=
      singularKronecker_singularCohomologyMayerVietorisδ Z0 Z0
        p1VPos_isOpen p1VNeg_isOpen p1VPos_union_p1VNeg 0 p1JumpClassExists.1
    rw [hα2, hα1]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hnat1 := ConcreteCategory.congr_hom
      (TopCat.mayerVietorisδ_coefficient_naturality φ
        (p1AffineOpen 0).isOpen (p1AffineOpen 1).isOpen (congrArg SetLike.coe p1AffineOpen_sup) 2 1 rfl) fund
    have hnat2 := ConcreteCategory.congr_hom
      (TopCat.mayerVietorisδ_coefficient_naturality φ
        p1VPos_isOpen p1VNeg_isOpen p1VPos_union_p1VNeg 1 0 rfl)
      (TopCat.mayerVietorisδ R (p1AffineOpen 0).isOpen (p1AffineOpen 1).isOpen
        (congrArg SetLike.coe p1AffineOpen_sup) 2 1 rfl fund)
    erw [← hnat1, ← hnat2]
    rfl
  -- Step 2: compute `δ_V (δ_U [ℂℙ¹]) = [f(-I)] - [f(I)]` in `H₀(p1VPos ∩ p1VNeg; ULift ℤ)`.
  let f : C(ℂ, P1) :=
    ⟨fun z => Projectivization.mk ℂ ![1, z] (fun h => by simpa using congrFun h 0),
      Projectivization.continuous_mk (by fun_prop)
        (fun z h => by simpa using congrFun h 0)⟩
  have hf_mk_eq : ∀ z : ℂ, (f z) =
      Projectivization.mk ℂ ![1, z] (fun h => by simpa using congrFun h 0) := fun z => rfl
  have hf_rep0 : ∀ z : ℂ, (f z).rep 0 ≠ 0 := by
    intro z
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) ![1, z]
      (fun h => by simpa using congrFun h 0)
    have h0 := congrFun hc 0
    simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0
    have h0' : (f z).rep 0 = (c : ℂ) := by rw [hf_mk_eq]; simpa [Units.smul_def] using h0.symm
    rw [h0']; exact Units.ne_zero c
  have hf_rep1 : ∀ {z : ℂ}, z ≠ 0 → (f z).rep 1 ≠ 0 := by
    intro z hz
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) ![1, z]
      (fun h => by simpa using congrFun h 0)
    have h1 := congrFun hc 1
    simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul] at h1
    have h1' : (f z).rep 1 = (c : ℂ) * z := by rw [hf_mk_eq]; exact h1.symm
    rw [h1']; exact mul_ne_zero (Units.ne_zero c) hz
  have hf_rep1_eq : ∀ z : ℂ, (f z).rep 1 = (f z).rep 0 * z := by
    intro z
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) ![1, z]
      (fun h => by simpa using congrFun h 0)
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
      at h0 h1
    have h0' : (f z).rep 0 = (c : ℂ) := by rw [hf_mk_eq]; simpa [Units.smul_def] using h0.symm
    have h1' : (f z).rep 1 = (c : ℂ) * z := by rw [hf_mk_eq]; exact h1.symm
    rw [h1', h0']
  have hf_U0 : ∀ z : ℂ, f z ∈ p1U0 := fun z =>
    (Projectivization.mem_affineOpen_iff 0 _).mpr (hf_rep0 z)
  have hf_z : ∀ z : ℂ, p1Z (f z) = z := by
    intro z
    rw [hf_mk_eq]
    simp [p1Z, Projectivization.twistTransition_def, Projectivization.rep_div_rep_mk]
  have hf_eq_chart : ∀ z : ℂ,
      f z = (Projectivization.affineOpenPartialHomeomorph (K := ℂ) (n := 1) 0).symm (fun _ => z) := by
    intro z
    let e0 := Projectivization.affineOpenPartialHomeomorph (K := ℂ) (n := 1) 0
    have htoe : e0.toPartialEquiv = Projectivization.affineChart (K := ℂ) (n := 1) 0 :=
      Projectivization.affineOpenPartialHomeomorph_toPartialEquiv 0
    have hs : f z ∈ e0.source := by
      show f z ∈ e0.toPartialEquiv.source
      rw [htoe, Projectivization.affineChart_source]
      exact hf_U0 z
    have ht : (fun _ => z) ∈ e0.target := by
      show (fun _ => z) ∈ e0.toPartialEquiv.target
      rw [htoe, Projectivization.affineChart_target]
      exact Set.mem_univ _
    have hmem : e0.symm (fun _ => z) ∈ e0.source :=
      e0.toPartialEquiv.map_target' ht
    apply e0.injOn hs hmem
    erw [e0.right_inv ht]
    erw [Projectivization.coe_affineOpenPartialHomeomorph]
    rw [hf_mk_eq z, Projectivization.affineChart_mk]
    funext j
    fin_cases j
    simp [Fin.succAbove]
  let ptNegI : ↥(p1VPos ∩ p1VNeg) :=
    ⟨⟨f (-Complex.I), hf_U0 _,
        (Projectivization.mem_affineOpen_iff 1 _).mpr
          (hf_rep1 (neg_ne_zero.mpr Complex.I_ne_zero))⟩,
      ⟨⟨hf_U0 _,
          (Projectivization.mem_affineOpen_iff 1 _).mpr
            (hf_rep1 (neg_ne_zero.mpr Complex.I_ne_zero))⟩,
        by rw [hf_z, Complex.mem_slitPlane_iff]; right; simp⟩,
      ⟨⟨hf_U0 _,
          (Projectivization.mem_affineOpen_iff 1 _).mpr
            (hf_rep1 (neg_ne_zero.mpr Complex.I_ne_zero))⟩,
        by rw [hf_z, neg_neg, Complex.mem_slitPlane_iff]; right; simp⟩⟩
  let ptPosI : ↥(p1VPos ∩ p1VNeg) :=
    ⟨⟨f Complex.I, hf_U0 _,
        (Projectivization.mem_affineOpen_iff 1 _).mpr (hf_rep1 Complex.I_ne_zero)⟩,
      ⟨⟨hf_U0 _,
          (Projectivization.mem_affineOpen_iff 1 _).mpr (hf_rep1 Complex.I_ne_zero)⟩,
        by rw [hf_z, Complex.mem_slitPlane_iff]; right; simp⟩,
      ⟨⟨hf_U0 _,
          (Projectivization.mem_affineOpen_iff 1 _).mpr (hf_rep1 Complex.I_ne_zero)⟩,
        by rw [hf_z, Complex.mem_slitPlane_iff]; right; simp⟩⟩
  have hf_U1 : ∀ z : ℂ, z ≠ 0 → f z ∈ p1U1 := fun z hz =>
    (Projectivization.mem_affineOpen_iff 1 _).mpr (hf_rep1 hz)
  have hf_inj : Function.Injective f := fun z₁ z₂ h => by
    have := congrArg p1Z h; rwa [hf_z, hf_z] at this
  let fCompl : TopCat.of ({0}ᶜ : Set ℂ) ⟶ p1U01 :=
    TopCat.ofHom ⟨fun z => ⟨f z.1, hf_U0 z.1, hf_U1 z.1 z.2⟩,
      (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hU1_eq : p1U1 = {f 0}ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    show x ∈ Projectivization.affineOpen 1 ↔ x ≠ f 0
    rw [Projectivization.mem_affineOpen_iff]
    constructor
    · intro hx1 hxeq
      subst hxeq
      exact hx1 (by rw [hf_rep1_eq]; simp)
    · intro hne hx1
      apply hne
      show x = Projectivization.mk ℂ ![1, 0] (fun h => by simpa using congrFun h 0)
      rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
      have hx0 : x.rep 0 ≠ 0 := by
        intro h0
        exact Projectivization.rep_ne_zero x (by ext i; fin_cases i <;> assumption)
      refine ⟨Units.mk0 (x.rep 0) hx0, ?_⟩
      ext i; fin_cases i <;> simp [hx1]
  have hf_loc : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) 1 f 0 := by
    let e0 := Projectivization.affineOpenPartialHomeomorph (K := ℂ) (n := 1) 0
    have ht0 : (0 : Fin 1 → ℂ) ∈ e0.target := by
      show (0 : Fin 1 → ℂ) ∈ e0.toPartialEquiv.target
      rw [show e0.toPartialEquiv = Projectivization.affineChart (K := ℂ) (n := 1) 0 from
        Projectivization.affineOpenPartialHomeomorph_toPartialEquiv 0,
        Projectivization.affineChart_target]
      exact Set.mem_univ _
    have he0 : IsLocalDiffeomorphAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) 1 e0.symm 0 :=
      e0.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
        (Projectivization.affineOpenPartialHomeomorph_mem_maximalAtlas 0) ht0
    let g0 : ℂ ≃L[ℂ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
    have hg0 : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) 1 (⇑g0) 0 := by
      have h := (g0.toPartialDiffeomorph (n := 1)).isLocalDiffeomorphAt (hx := by
        rw [show (g0.toPartialDiffeomorph (n := 1)).source =
            (g0.toPartialDiffeomorph (n := 1)).toPartialEquiv.source from rfl,
          ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
        exact Set.mem_univ 0)
      erw [ContinuousLinearEquiv.coe_toPartialDiffeomorph] at h
      exact h
    have hcomp : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) 1 (e0.symm ∘ ⇑g0) 0 := by
      exact hg0.comp (K := 𝓘(ℂ, Fin 1 → ℂ)) (P := P1) he0
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall hf_eq_chart)
  have hδU :
      TopCat.mayerVietorisδ R (p1AffineOpen 0).isOpen (p1AffineOpen 1).isOpen (congrArg SetLike.coe p1AffineOpen_sup)
        2 1 rfl fund =
      SSet.homologyMap (TopCat.toSSet.map fCompl) R 1
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomologyδ R 2 1 rfl
          (Complex.orientation.localOrientation Complex.finrank_real_complex).val) := by
    let f0 : TopCat.of ℂ ⟶ TopCat.of p1U0 :=
      TopCat.ofHom ⟨fun z => ⟨f z, hf_U0 z⟩, f.continuous.subtype_mk _⟩
    let pf : TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)) ⟶ TopPair.interPair p1U0 p1U1 :=
      TopPair.ofSubsetMap f0 (fun z hz => by simpa [f0, TopPair.interPair] using hf_U1 z hz)
    have hnat := ConcreteCategory.congr_hom (TopPair.singularHomologyδ_naturality R pf 2 1 rfl)
      (Complex.orientation.localOrientation Complex.finrank_real_complex).val
    have hloc_C :
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val =
        ((SymplecticGeometry.complexManifoldHomologicalOrientation ℂ ℂ
          (by exact Module.finrank_self ℂ)).toFun 0).val := by
      rw [SymplecticGeometry.complexManifoldHomologicalOrientation_eq_complexHomologicalOrientation
        (hE := by exact Module.finrank_self ℂ)]
      exact congrArg Subtype.val
        TauCeti.complexHomologicalOrientation_apply_zero.symm
    have hpre : f ⁻¹' {f 0} ⊆ {0} := fun z hz => Set.mem_singleton_iff.mpr (hf_inj hz)
    have hori_pre : (SymplecticGeometry.complexManifoldOrientationOfFinrank ℂ ℂ
        (show Module.finrank ℂ ℂ = 0 + 1 from Module.finrank_self ℂ)).IsOrientationPreservingAt
        (SymplecticGeometry.complexManifoldOrientationOfFinrank (Fin 1 → ℂ) P1
        (show Module.finrank ℂ (Fin 1 → ℂ) = 0 + 1 from finrank_fin_fun ℂ)) (⇑f) 0 :=
      hf_loc.isOrientationPreservingAt_complexManifoldOrientationOfFinrank _ _ 1
    have hori := TauCeti.Manifold.Orientation.localHomologyMap_toHomologicalOrientation
      (hE := SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one (V := ℂ) (r := 0)
        (by exact Module.finrank_self ℂ))
      (hF := SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one (finrank_fin_fun ℂ))
      f hpre hori_pre
    have hpf_exc :
        TopPair.singularHomologyMap (TopPair.excisionMap p1U0 p1U1) R 2
          (TopPair.singularHomologyMap pf R 2
            (Complex.orientation.localOrientation Complex.finrank_real_complex).val) =
        (TopPair.ofSubset p1U1).singularHomologyπ R 2 fund := by
      have hcomp : pf ≫ TopPair.excisionMap p1U0 p1U1 =
          TopPair.ofSubsetMap (TopCat.ofHom f) (fun z hz => hf_U1 z hz) := by
        apply TopPair.hom_ext_of_fst
        simp only [pf, f0, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst,
          TopPair.excisionMap]
        ext z
        rfl
      rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hcomp]
      have hfund := o.singularHomologyToLocalHomology_fundamentalClass
        (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one (finrank_fin_fun ℂ)) (f 0)
      dsimp only [o] at hfund
      rw [SymplecticGeometry.complexManifoldHomologicalOrientation_def] at hfund
      have key : ∀ (S : Set P1) (hS : S = {f 0}ᶜ)
          (hST : Set.MapsTo (⇑(TopCat.ofHom f)) ({0}ᶜ : Set ℂ) S),
          TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hST) R 2
              (Complex.orientation.localOrientation Complex.finrank_real_complex).val =
            (TopPair.ofSubset S).singularHomologyπ R 2 fund := by
        intro S hS hST
        subst hS
        have hπ' : (TopPair.ofSubset ({f 0}ᶜ : Set P1)).singularHomologyπ R 2 fund =
            TauCeti.singularHomologyToLocalHomology R (f 0) (2 * 0 + 1 + 1)
              (o.fundamentalClass hn) := by
          rw [TauCeti.singularHomologyToLocalHomology_apply,
            ← ConcreteCategory.comp_apply]
          exact (ConcreteCategory.congr_hom
            (TauCeti.singularHomologyπ_localHomologyRestriction R
              (Set.subset_univ {f 0}) (2 * 0 + 1 + 1)) _).symm
        rw [hπ', hloc_C, SymplecticGeometry.complexManifoldHomologicalOrientation_def]
        convert hori.trans hfund.symm using 1 <;>
          first | rfl |
            (congr; first | rfl | rw [TauCeti.localHomologyMap_def]) |
            (dsimp only [o];
             rw [SymplecticGeometry.complexManifoldHomologicalOrientation_def])
      exact key p1U1 hU1_eq (fun z hz => hf_U1 z hz)
    have hcover : interior p1U0 ∪ interior p1U1 = Set.univ := by
      rw [(p1AffineOpen 0).isOpen.interior_eq, (p1AffineOpen 1).isOpen.interior_eq]
      exact congrArg SetLike.coe p1AffineOpen_sup
    have hiso : IsIso (TopPair.singularHomologyMap (TopPair.excisionMap p1U0 p1U1) R 2) :=
      TopPair.isIso_singularHomologyMap_excisionMap R p1U0 p1U1 hcover 2
    rw [TopCat.mayerVietorisδ_eq_singularHomologyδ_left R (p1AffineOpen 0).isOpen
      (p1AffineOpen 1).isOpen (congrArg SetLike.coe p1AffineOpen_sup) 2 1 rfl]
    simp only [ConcreteCategory.comp_apply]
    erw [← hpf_exc, IsIso.hom_inv_id_apply, ← hnat]
    -- Both sides are `hom K (hom G x)` vs `hom H x`; compare the composites `G ≫ K` and `H`.
    have hcomp : (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd pf)) R 1) ≫
        (SSet.homologyMap (TopCat.toSSet.map (TopPair.interPairSndIso p1U0 p1U1).hom) R 1) =
        SSet.homologyMap (TopCat.toSSet.map fCompl) R 1 := by
      rw [← SSet.homologyMap_comp, ← TopCat.toSSet.map_comp]
      congr 2
      have hmap : TopPair.Hom.snd pf ≫ (TopPair.interPairSndIso p1U0 p1U1).hom = fCompl := by
        apply TopCat.hom_ext
        ext z
        simp only [TopCat.hom_comp, ContinuousMap.comp_apply]
        change ((TopPair.interPairSndIso p1U0 p1U1).hom (TopPair.Hom.snd pf z) : P1) = f z.val
        rw [TopPair.interPairSndIso_hom_apply, TopPair.coe_interPairSndHomeomorph_apply]
        rw [TopPair.ofSubsetMap_snd_apply]
        rfl
      rw [hmap]
    have h := congrArg (fun g => (ConcreteCategory.hom g)
      ((ConcreteCategory.hom ((TopPair.ofSubset {0}ᶜ).singularHomologyδ R 2 1 rfl))
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val)) hcomp
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  -- Step 3: apply `mayerVietorisδ_singularHomologyδ_localOrientation` to `b = ![I, -1]`.
  let mulI : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => Complex.I * z
      invFun := fun z => -Complex.I * z
      left_inv := fun z => by simp [← mul_assoc]
      right_inv := fun z => by simp [← mul_assoc]
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun r x => by simp [Complex.real_smul]; ring
      norm_map' := fun z => by simp }
  let b : OrthonormalBasis (Fin 2) ℝ ℂ := Complex.orthonormalBasisOneI.map mulI
  have hb0 : b 0 = Complex.I := by simp [b, mulI]
  have hb1 : b 1 = -1 := by simp [b, mulI]
  have hb_ori : b.toBasis.orientation = Complex.orientation :=
    p1OrientationAux mulI (fun z => rfl)
  let p : Metric.sphere (0 : ℂ) 1 := ⟨b (Fin.last 1), by simp⟩
  have hp_val : (p : ℂ) = -1 := hb1
  have hmaps_pos : Set.MapsTo fCompl (SymplecticGeometry.complRay p) p1VPos := by
    rintro ⟨z, hz⟩ hzp
    rw [SymplecticGeometry.mem_complRay_iff] at hzp
    refine ⟨⟨hf_U0 z, hf_U1 z hz⟩, ?_⟩
    show p1Z (f z) ∈ Complex.slitPlane
    rw [hf_z, Complex.mem_slitPlane_iff]
    by_cases him : z.im = 0
    · left
      by_contra hle
      have hre : z.re < 0 := lt_of_le_of_ne (not_lt.mp hle) (fun h0 => hz (Complex.ext h0 him))
      exact hzp (-z.re) (neg_pos.mpr hre) (by
        apply Complex.ext <;> simp [hp_val, Complex.real_smul, him])
    · exact Or.inr him
  have hmaps_neg : Set.MapsTo fCompl (SymplecticGeometry.complRay (-p)) p1VNeg := by
    rintro ⟨z, hz⟩ hzp
    rw [SymplecticGeometry.mem_complRay_iff] at hzp
    refine ⟨⟨hf_U0 z, hf_U1 z hz⟩, ?_⟩
    show -p1Z (f z) ∈ Complex.slitPlane
    rw [hf_z, Complex.mem_slitPlane_iff]
    by_cases him : z.im = 0
    · left
      simp only [Complex.neg_re, neg_pos]
      by_contra hle
      have hre : 0 < z.re := lt_of_le_of_ne (not_lt.mp hle) (fun h0 => hz (Complex.ext h0.symm him))
      exact hzp z.re hre (by
        apply Complex.ext <;> simp [hp_val, Complex.real_smul, him])
    · exact Or.inr (by simpa using him)
  have hδV :
      TopCat.mayerVietorisδ R p1VPos_isOpen p1VNeg_isOpen p1VPos_union_p1VNeg 1 0 rfl
        (TopCat.mayerVietorisδ R (p1AffineOpen 0).isOpen (p1AffineOpen 1).isOpen
          (congrArg SetLike.coe p1AffineOpen_sup) 2 1 rfl fund) =
      (TauCeti.singularHomology₀Section R ptNegI).hom 1 -
        (TauCeti.singularHomology₀Section R ptPosI).hom 1 := by
    rw [hδU]
    have hnat := ConcreteCategory.congr_hom
      (TopCat.mayerVietorisδ_naturality R
        (SymplecticGeometry.isOpen_complRay p) (SymplecticGeometry.isOpen_complRay (-p))
        (SymplecticGeometry.complRay_union_complRay_neg p)
        p1VPos_isOpen p1VNeg_isOpen p1VPos_union_p1VNeg fCompl hmaps_pos hmaps_neg 1 0 rfl)
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomologyδ R 2 1 rfl
        (b.toBasis.orientation.localOrientation
          ((Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin _))).val)
    simp only [ConcreteCategory.comp_apply] at hnat
    have hsusp := SymplecticGeometry.mayerVietorisδ_singularHomologyδ_localOrientation b
    have hloc_eq :
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val =
        (b.toBasis.orientation.localOrientation
          ((Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin _))).val := by
      have h2 : b.toBasis.orientation.localOrientation
            ((Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin _)) =
          Complex.orientation.localOrientation Complex.finrank_real_complex := by
        congr 1
      rw [h2]
    rw [hloc_eq, ← hnat, hsusp]
    let eRlin : ℝ ≃ₗ[ℝ] (ℝ ∙ (p : ℂ))ᗮ :=
      { toFun := fun t => ⟨t • Complex.I, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          simp [hp_val, Complex.inner]⟩
        invFun := fun v => (v.1 : ℂ).im
        left_inv := fun t => by simp [Complex.real_smul]
        right_inv := fun v => by
          have hv := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp v.2
          simp [hp_val, Complex.inner] at hv
          ext1
          apply Complex.ext <;> simp [Complex.real_smul, hv]
        map_add' := fun x y => by ext; simp [add_smul]
        map_smul' := fun r x => by ext; simp [mul_smul] }
    let eR : ℝ ≃L[ℝ] (ℝ ∙ (p : ℂ))ᗮ := eRlin.toContinuousLinearEquiv
    have heR_ori :
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.map (Fin 1) eR.toLinearEquiv) =
        b.orthogonalLast.toBasis.orientation :=
      p1EROrientationAux b hb0 eR (fun t => rfl)
    have hR_pair := ConcreteCategory.congr_hom
      (TopPair.singularHomologyδ_naturality R eR.complZeroPairIso.hom 1 0 rfl)
      ((Module.Basis.singleton (Fin 1) ℝ).orientation.localOrientation (Module.finrank_self ℝ)).val
    simp only [ConcreteCategory.comp_apply] at hR_pair
    have hR_loc :
        (b.orthogonalLast.toBasis.orientation.localOrientation
          ((Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (Fintype.card_fin _))).val =
        TopPair.singularHomologyMap eR.complZeroPairIso.hom R 1
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.localOrientation
            (Module.finrank_self ℝ)).val := by
      rw [← heR_ori, Orientation.localOrientation_map, TauCeti.LocalOrientation.coe_map]
    rw [hR_loc]
    erw [← hR_pair, TauCeti.singularHomologyδ_localOrientation_real]
    simp only [map_sub, TauCeti.homologyMap_singularHomology₀Section_apply]
    congr 1
    · have step1 := TauCeti.homologyMap_singularHomology₀Section_apply
        (TopPair.Hom.snd eR.complZeroPairIso.hom) (⟨-1, by simp⟩ : ↥({0}ᶜ : Set ℝ)) (1 : ↥R)
      have step2 := TauCeti.homologyMap_singularHomology₀Section_apply
        (TopCat.ofHom (SymplecticGeometry.complZeroOrthogonalInclusion p))
        (TopPair.Hom.snd eR.complZeroPairIso.hom ⟨-1, by simp⟩) (1 : ↥R)
      have step3 := TauCeti.homologyMap_singularHomology₀Section_apply
        (f := TopCat.ofHom ⟨Set.MapsTo.restrict (⇑(ConcreteCategory.hom fCompl))
          (SymplecticGeometry.complRay p ∩ SymplecticGeometry.complRay (-p)) (p1VPos ∩ p1VNeg)
          (fun z hz => ⟨hmaps_pos hz.1, hmaps_neg hz.2⟩),
          by fun_prop⟩)
        (SymplecticGeometry.complZeroOrthogonalInclusion p
          (TopPair.Hom.snd eR.complZeroPairIso.hom ⟨-1, by simp⟩)) (1 : ↥R)
      erw [step1, step2, step3]
      congr 1
      ext z
      congr
      ext
      simp [fCompl, f, eR, eRlin, ptNegI,
        SymplecticGeometry.coe_complZeroOrthogonalInclusion_apply,
        ContinuousLinearEquiv.complZeroPairIso_hom, TopPair.ofSubsetMap_snd_apply]
    · have step1 := TauCeti.homologyMap_singularHomology₀Section_apply
        (TopPair.Hom.snd eR.complZeroPairIso.hom) (⟨1, by simp⟩ : ↥({0}ᶜ : Set ℝ)) (1 : ↥R)
      have step2 := TauCeti.homologyMap_singularHomology₀Section_apply
        (TopCat.ofHom (SymplecticGeometry.complZeroOrthogonalInclusion p))
        (TopPair.Hom.snd eR.complZeroPairIso.hom ⟨1, by simp⟩) (1 : ↥R)
      have step3 := TauCeti.homologyMap_singularHomology₀Section_apply
        (f := TopCat.ofHom ⟨Set.MapsTo.restrict (⇑(ConcreteCategory.hom fCompl))
          (SymplecticGeometry.complRay p ∩ SymplecticGeometry.complRay (-p)) (p1VPos ∩ p1VNeg)
          (fun z hz => ⟨hmaps_pos hz.1, hmaps_neg hz.2⟩),
          by fun_prop⟩)
        (SymplecticGeometry.complZeroOrthogonalInclusion p
          (TopPair.Hom.snd eR.complZeroPairIso.hom ⟨1, by simp⟩)) (1 : ↥R)
      erw [step1, step2, step3]
      congr 1
      ext z
      congr
      ext
      simp [fCompl, f, eR, eRlin, ptPosI,
        SymplecticGeometry.coe_complZeroOrthogonalInclusion_apply,
        ContinuousLinearEquiv.complZeroPairIso_hom, TopPair.ofSubsetMap_snd_apply]
  -- Step 4: evaluate `p1JumpClass` on `[ptNegI] - [ptPosI]`.
  rw [heval_step, hδV, map_sub, map_sub]
  have h1 : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map φ).app _)
      ((TauCeti.singularHomology₀Section R ptNegI).hom 1) =
      (TauCeti.singularHomology₀Section (X := TopCat.of ↥(p1VPos ∩ p1VNeg)) Z0 ptNegI).hom (1 : ℤ) := by
    have h := ConcreteCategory.congr_hom
      (TauCeti.singularHomology₀Section_coefficient_naturality
        (X := TopCat.of ↥(p1VPos ∩ p1VNeg)) φ ptNegI) (ULift.up (1 : ℤ))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    refine h.trans ?_
    congr 1
    rw [show φ (ULift.up (1 : ℤ)) = (1 : ℤ) from
      TauCeti.integralCoeffIso_hom_apply (ULift.up (1 : ℤ))]
  have h2 : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map φ).app _)
      ((TauCeti.singularHomology₀Section R ptPosI).hom 1) =
      (TauCeti.singularHomology₀Section (X := TopCat.of ↥(p1VPos ∩ p1VNeg)) Z0 ptPosI).hom (1 : ℤ) := by
    have h := ConcreteCategory.congr_hom
      (TauCeti.singularHomology₀Section_coefficient_naturality
        (X := TopCat.of ↥(p1VPos ∩ p1VNeg)) φ ptPosI) (ULift.up (1 : ℤ))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    refine h.trans ?_
    congr 1
    rw [show φ (ULift.up (1 : ℤ)) = (1 : ℤ) from
      TauCeti.integralCoeffIso_hom_apply (ULift.up (1 : ℤ))]
  rw [h1, h2]
  have he1 : ((TopCat.of ↥(p1VPos ∩ p1VNeg)).singularKronecker ℤ 0 p1JumpClassExists.1).hom
      ((TauCeti.singularHomology₀Section Z0 ptNegI).hom 1) =
      TauCeti.singularCohomologyZeroEval ptNegI p1JumpClassExists.1 :=
      (TauCeti.singularCohomologyZeroEval_apply ptNegI p1JumpClassExists.1).symm
  have he2 : ((TopCat.of ↥(p1VPos ∩ p1VNeg)).singularKronecker ℤ 0 p1JumpClassExists.1).hom
      ((TauCeti.singularHomology₀Section Z0 ptPosI).hom 1) =
      TauCeti.singularCohomologyZeroEval ptPosI p1JumpClassExists.1 :=
      (TauCeti.singularCohomologyZeroEval_apply ptPosI p1JumpClassExists.1).symm
  rw [he1, he2, p1JumpClassExists.2 ptNegI, p1JumpClassExists.2 ptPosI]
  simp [ptNegI, ptPosI, hf_z]

end Singular

section SheafSingularComparison

open HodgeAtoms.SheafSingular

attribute [-instance] Linear.preadditiveIntLinear

local notation "𝒵" => (ModuleCat.of ℤ ℤ)
local notation "SC" => TopCat.singularCochainComplex 𝒵 ℤ 𝒵
local notation "pullC" => TopCat.singularCochainComplexMap (R := 𝒵) (k := ℤ) (M := 𝒵)

set_option backward.isDefEq.respectTransparency false in
/-- Lift a prescribed representative of a singular connecting class, working backwards
through the exact sequence on small simplices. -/
private theorem singularBoundaryLift {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ)
    (n : ℕ) (a : (SC (TopCat.of ↥(U ∩ V))).homology n)
    (z : (SC X).cycles (n + 1))
    (hz : TopCat.singularCohomologyMayerVietorisδ 𝒵 ℤ 𝒵 hU hV h n (n+1) rfl a =
      (SC X).homologyπ (n+1) z) :
    ∃ (u : (SC (TopCat.of U)).X n) (v : (SC (TopCat.of V)).X n)
      (w : (SC (TopCat.of ↥(U ∩ V))).cycles n),
      (SC (TopCat.of ↥(U ∩ V))).homologyπ n w = a ∧
      (pullC (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V))))).f n u -
        (pullC (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U))))).f n v =
          (SC (TopCat.of ↥(U ∩ V))).iCycles n w ∧
      (SC (TopCat.of U)).d n (n+1) u =
        (pullC (TopCat.ofHom (ContinuousMap.subtypeVal U))).f (n+1) ((SC X).iCycles (n+1) z) ∧
      (SC (TopCat.of V)).d n (n+1) v =
        (pullC (TopCat.ofHom (ContinuousMap.subtypeVal V))).f (n+1) ((SC X).iCycles (n+1) z) := by
  let sq := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V
  let S := SSet.mayerVietorisCochainShortComplex 𝒵 ℤ 𝒵 sq.toCommSq
  have hS : S.ShortExact := SSet.shortExact_mayerVietorisCochainShortComplex 𝒵 ℤ 𝒵 sq
  let r : SC X ⟶ S.X₁ := SSet.cochainComplexMap (X.smallSingularSubcomplex ![U, V]).ι
  have hδ : hS.δ n (n+1) rfl a =
      S.X₁.homologyπ (n+1) (HomologicalComplex.cyclesMap r (n+1) z) := by
    have e := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMayerVietorisδ_comp_homologyMap 𝒵 ℤ 𝒵 hU hV h n (n+1) rfl) a
    rw [ConcreteCategory.comp_apply, hz, HomologicalComplex.moduleCat_homologyMap_homologyπ,
      SSet.mayerVietorisCochainδ_def 𝒵 ℤ 𝒵 sq n (n+1) rfl] at e
    exact e.symm
  obtain ⟨b, w, db, gb, hw⟩ := hS.moduleCat_exists_d_eq_of_δ_eq n (n+1) rfl a
    (HomologicalComplex.cyclesMap r (n+1) z) hδ
  let p : S.X₂ ⟶ SC (TopCat.of U) := biprod.fst
  let q : S.X₂ ⟶ SC (TopCat.of V) := biprod.snd
  have hp : r ≫ S.f ≫ p = pullC (TopCat.ofHom (ContinuousMap.subtypeVal U)) := by
    dsimp only [S, SSet.mayerVietorisCochainShortComplex, p, r]
    rw [biprod.lift_fst, ← SSet.cochainComplexMap_comp, TopCat.toSmallSingularSubcomplex_ι]
  have hq : r ≫ S.f ≫ q = pullC (TopCat.ofHom (ContinuousMap.subtypeVal V)) := by
    dsimp only [S, SSet.mayerVietorisCochainShortComplex, q, r]
    rw [biprod.lift_snd, ← SSet.cochainComplexMap_comp, TopCat.toSmallSingularSubcomplex_ι]
  have d : S.X₂.d n (n+1) b = S.f.f (n+1) (r.f (n+1) ((SC X).iCycles (n+1) z)) := by
    refine db.trans ?_
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  refine ⟨p.f n b, q.f n b, w, hw, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ gb
    dsimp only [S, SSet.mayerVietorisCochainShortComplex]
    rw [HomologicalComplex.biprod_desc_f_apply, HomologicalComplex.neg_f_apply, sub_eq_add_neg]
    rfl
  · rw [← hp, HomologicalComplex.Hom.comm_apply, d, HomologicalComplex.comp_f,
      HomologicalComplex.comp_f, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  · rw [← hq, HomologicalComplex.Hom.comm_apply, d, HomologicalComplex.comp_f,
      HomologicalComplex.comp_f, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]

open TopCat.Sheaf TopCat.Sheaf.MayerVietoris

set_option backward.isDefEq.respectTransparency false in
/-- Transport the two local primitives to a complex of sheaves and combine them
into a single morphism out of the middle term of the open-cover sequence. -/
private lemma resolutionBoundaryLift {X : TopCat.{0}} (K : CochainComplex X.AbSheaf ℕ)
    (Φ : ∀ (U : Opens X) (T : TopCat.{0}), (TopCat.of U ⟶ T) → ∀ k : ℕ,
        ((SC T).X k) →+ (freeYoneda U ⟶ K.X k))
    (res : ∀ (U V : Opens X) (h : U ≤ V) (T T' : TopCat.{0}) (f : TopCat.of U ⟶ T)
        (g : TopCat.of V ⟶ T') (i : T ⟶ T'),
        f ≫ i = (Opens.toTopCat X).map (homOfLE h) ≫ g →
        ∀ (k : ℕ) (c : (SC T').X k),
          incl h ≫ Φ V T' g k c = Φ U T f k ((pullC i).f k c))
    (d : ∀ (U : Opens X) (T : TopCat.{0}) (f : TopCat.of U ⟶ T) (k : ℕ) (c : (SC T).X k),
        Φ U T f k c ≫ K.d k (k+1) = Φ U T f (k+1) ((SC T).d k (k+1) c))
    (A B : Opens X) {Y : TopCat.{0}} {U V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ)
    (j : TopCat.of ↥(A ⊔ B) ⟶ Y)
    (i : TopCat.of ↥(A ⊓ B) ⟶ TopCat.of ↥(U ∩ V))
    (p : TopCat.of A ⟶ TopCat.of U) (q : TopCat.of B ⟶ TopCat.of V)
    (hp : i ≫ TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left) =
      (Opens.toTopCat X).map (homOfLE inf_le_left) ≫ p)
    (hq : i ≫ TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right) =
      (Opens.toTopCat X).map (homOfLE inf_le_right) ≫ q)
    (hp' : p ≫ TopCat.ofHom (ContinuousMap.subtypeVal U) =
      (Opens.toTopCat X).map (homOfLE le_sup_left) ≫ j)
    (hq' : q ≫ TopCat.ofHom (ContinuousMap.subtypeVal V) =
      (Opens.toTopCat X).map (homOfLE le_sup_right) ≫ j)
    (n : ℕ) (a : (SC (TopCat.of ↥(U ∩ V))).homology n)
    (z : (SC Y).cycles (n+1))
    (hz : TopCat.singularCohomologyMayerVietorisδ 𝒵 ℤ 𝒵 hU hV h n (n+1) rfl a =
      (SC Y).homologyπ (n+1) z) :
    let S := (Opens.mayerVietorisSquare A B).shortComplex
    ∃ (w : (SC (TopCat.of ↥(U ∩ V))).cycles n) (t : S.X₂ ⟶ K.X n),
      (SC (TopCat.of ↥(U ∩ V))).homologyπ n w = a ∧
      S.f ≫ t = Φ _ _ i n ((SC _).iCycles n w) ∧
      S.g ≫ Φ _ _ j (n+1) ((SC Y).iCycles (n+1) z) = t ≫ K.d n (n+1) := by
  intro S
  obtain ⟨u,v,w,hw,hsub,hu,hv⟩ := singularBoundaryLift hU hV h n a z hz
  refine ⟨w, biprod.desc (Φ A _ p n u) (Φ B _ q n v), hw, ?_, ?_⟩
  · change biprod.lift (incl (inf_le_left : A ⊓ B ≤ A))
        (-incl (inf_le_right : A ⊓ B ≤ B)) ≫ biprod.desc _ _ = _
    rw [biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg,
      res _ _ _ _ _ i p _ hp, res _ _ _ _ _ i q _ hq, ← map_sub, hsub]
  · change biprod.desc (incl (le_sup_left : A ≤ A ⊔ B))
        (incl (le_sup_right : B ≤ A ⊔ B)) ≫ _ = biprod.desc (Φ A _ p n u) (Φ B _ q n v) ≫ K.d n (n+1)
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, d, hu, res _ _ _ _ _ p j _ hp']
    · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, d, hv, res _ _ _ _ _ q j _ hq']

private lemma p1TopUnit :
    (freeYonedaTopUnit (X := X1)) ≫
      (freeYonedaHomEquiv ⊤ (constZ X1)).symm (p1ConstOne ⊤) = 𝟙 _ := by
  apply (constZHomEquiv _).injective
  rw [constZHomEquiv_comp, freeYonedaTopUnit, Equiv.apply_symm_apply,
    ← freeYonedaHomEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  symm
  simp only [constZHomEquiv, Equiv.trans_apply, Adjunction.homEquiv_id,
    constantSheafAdj_unit_app]
  rfl


/-- The constant-sheaf identification `ι : Z_Y(ULift) ⟶ Z_Y(ℤ)`. -/
private noncomputable def p1Iota :
    TopCat.Sheaf.const X1 (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      TopCat.Sheaf.const X1 (AddCommGrpCat.of ℤ) :=
  (TopCat.Sheaf.constantFunctor X1).map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom

open Abelian

/-- Two successive lifts in an injective resolution contribute signs −1 and +1.
The maps i and a allow for a change of presentation of an open and of the whole space. -/
private lemma doubleBoundarySign {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    {F G P : C} {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
    (R : InjectiveResolution G) (η : F ⟶ G)
    (i : T.X₁ ⟶ S.X₃) (a : P ⟶ T.X₃) (b : T.X₃ ⟶ P) (hab : a ≫ b = 𝟙 P)
    (j : S.X₁ ⟶ F) (c : Ext P F 2)
    (hc : (Ext.mk₀ b).comp c (zero_add 2) =
      hT.extClass.comp ((Ext.mk₀ i).comp
        (hS.extClass.comp (Ext.mk₀ j) (add_zero 1)) (zero_add 1)) rfl)
    (u : S.X₂ ⟶ R.cocomplex.X 0) (v : T.X₂ ⟶ R.cocomplex.X 1)
    (y : S.X₃ ⟶ R.cocomplex.X 1) (z : T.X₃ ⟶ R.cocomplex.X 2)
    (hu : S.f ≫ u = j ≫ η ≫ R.ι₀) (hdu : S.g ≫ y = u ≫ R.cocomplex.d 0 1)
    (hv : T.f ≫ v = i ≫ y) (hdv : T.g ≫ z = v ≫ R.cocomplex.d 1 2)
    (hz : (a ≫ z) ≫ R.cocomplex.d 2 3 = 0) :
    R.extMk (a ≫ z) 3 rfl hz = -c.comp (Ext.mk₀ η) (add_zero 2) := by
  have dy : y ≫ R.cocomplex.d 1 2 = 0 := by
    have := hS.epi_g
    rw [← cancel_epi S.g, ← Category.assoc, hdu, Category.assoc,
      HomologicalComplex.d_comp_d, comp_zero, comp_zero]
  have e₁ := R.extClass_comp_extMk hS ((j ≫ η) ≫ R.ι₀) u
    (hu.trans (Category.assoc j η _).symm) 1 rfl (-y)
    (by simp [hdu]) 2 rfl
  rw [extZero_via_resolution, ← R.neg_extMk y 2 rfl dy] at e₁
  have e₂ := R.extClass_comp_extMk hT (i ≫ y) v hv 2 rfl z (by
    have he : Int.negOnePow (2 : ℤ) = 1 := rfl
    simpa only [Nat.cast_ofNat, he, one_smul] using hdv) 3 rfl
  have e := congrArg (fun x => (Ext.mk₀ a).comp
    (Ext.comp x (Ext.mk₀ η) (add_zero 2)) (zero_add 2)) hc
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, hab, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e₁,
    Ext.comp_neg, Ext.comp_neg, Ext.comp_neg, R.mk₀_comp_extMk, e₂,
    R.mk₀_comp_extMk] at e
  rw [e, neg_neg]

private lemma p1TopSection_retract (W : Opens X1) (h : ⊤ ≤ W) :
    (freeYonedaTopUnit (X := X1) ≫ incl h) ≫
      (freeYonedaHomEquiv W (constZ X1)).symm (p1ConstOne W) = 𝟙 _ := by
  obtain rfl : W = ⊤ := top_unique h
  rw [incl_self, Category.comp_id]
  exact p1TopUnit


set_option backward.isDefEq.respectTransparency false in
/-- The singular-to-sheaf comparison of the cochain model class `p1Alpha2` gives the negative
of the exponential Chern class of the twist. -/
private lemma p1SingularComparison :
    SheafSingular.singularToConstantSheafCohomology 1 P1 2
        ((cochainModelComparison ℤ X1 2).inv p1Alpha2) =
      - (Abelian.Ext.mk₀ p1Iota).postcomp _ (add_zero 2)
          (exponentialChernClass 1 P1 (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber) := by
  let R := injectiveResolution (TopCat.Sheaf.const X1 (AddCommGrpCat.of ℤ))
  obtain ⟨Φ, res, d, hzero, hglobal⟩ := singularResolutionRepresentative 1 P1 R
  obtain ⟨z, hz⟩ := (SC X1).moduleCat_homologyπ_surjective 2 p1Alpha2
  let W := p1AffineOpen 0 ⊔ p1AffineOpen 1
  let J := p1WPos ⊔ p1WNeg
  let D := p1WPos ⊓ p1WNeg
  let j : TopCat.of W ⟶ X1 := TopCat.ofHom (ContinuousMap.subtypeVal (W : Set X1))
  let k : TopCat.of J ⟶ p1U01 :=
    (Opens.toTopCat X1).map (homOfLE p1WPos_sup_p1WNeg.le)
  let i : TopCat.of D ⟶ TopCat.of ↥(p1VPos ∩ p1VNeg) :=
    TopCat.ofHom ⟨fun x => ⟨⟨x.1, x.2.1.1⟩, x.2⟩,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩
  let p : TopCat.of p1WPos ⟶ TopCat.of p1VPos :=
    TopCat.ofHom ⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩
  let q : TopCat.of p1WNeg ⟶ TopCat.of p1VNeg :=
    TopCat.ofHom ⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩
  obtain ⟨w, v, hw, hv, hdv⟩ := resolutionBoundaryLift R.cocomplex Φ res d
    (p1AffineOpen 0) (p1AffineOpen 1) (Y := X1) (U := p1U0) (V := p1U1)
    (p1AffineOpen 0).isOpen (p1AffineOpen 1).isOpen (congrArg SetLike.coe p1AffineOpen_sup) j
    (𝟙 p1U01) (𝟙 _) (𝟙 _) rfl rfl rfl rfl 1 p1Alpha1 z hz.symm
  obtain ⟨w₀, u, hw₀, hu, hdu⟩ := resolutionBoundaryLift R.cocomplex Φ res d
    p1WPos p1WNeg (Y := p1U01) p1VPos_isOpen p1VNeg_isOpen p1VPos_union_p1VNeg k
    i p q rfl rfl rfl rfl 0 p1JumpClassExists.1 w hw.symm
  let y := Φ J p1U01 k 1 ((SC p1U01).iCycles 1 w)
  let t := Φ W X1 j 2 ((SC X1).iCycles 2 z)
  let jump := (freeYonedaHomEquiv D (constZ X1)).symm p1JumpSecExists.1
  have hu' : (Opens.mayerVietorisSquare p1WPos p1WNeg).shortComplex.f ≫ u =
      jump ≫ p1Iota ≫ R.ι₀ := by
    rw [hu]
    let up : p1WUp ≤ D := le_sup_left.trans p1WUp_sup_p1WLo.le
    let lo : p1WLo ≤ D := le_sup_right.trans p1WUp_sup_p1WLo.le
    have localVal (U : Opens X1) (h : U ≤ D) (m : ℤ)
        (hm : ∀ x : U, (if 0 < (p1Z x.1).im then (0 : ℤ) else 1) = m)
        (hs : (constZ X1).obj.map (homOfLE h).op p1JumpSecExists.1 =
          (toSheafify (Opens.grothendieckTopology X1)
            ((Functor.const (Opens X1)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app
              (op U) (ULift.up m)) :
        incl h ≫ Φ D _ i 0 ((SC _).iCycles 0 w₀) =
          incl h ≫ jump ≫ p1Iota ≫ R.ι₀ := by
      let f := (Opens.toTopCat X1).map (homOfLE h) ≫ i
      have he := res U D h _ _ f i (𝟙 _) (Category.comp_id f) 0 ((SC _).iCycles 0 w₀)
      rw [TopCat.singularCochainComplexMap_id, HomologicalComplex.id_f,
        ConcreteCategory.id_apply] at he
      rw [he, hzero U _ f w₀ m (by
        intro x
        rw [hw₀, p1JumpClassExists.2]
        exact hm x), ← Category.assoc (incl h) jump]
      have hj : incl h ≫ jump = (freeYonedaHomEquiv U (constZ X1)).symm
          ((constZ X1).obj.map (homOfLE h).op p1JumpSecExists.1) := by
        apply (freeYonedaHomEquiv U _).injective
        rw [freeYonedaHomEquiv_incl_comp, Equiv.apply_symm_apply]
        exact ((freeYonedaHomEquiv U (constZ X1)).apply_symm_apply _).symm
      rw [hj, hs]
      rfl
    have h₁ := localVal p1WUp up 0 (fun x => ite_eq_left x.2.2) (by
      rw [p1JumpSecExists.2.1]
      exact (map_zero _).symm)
    have h₂ := localVal p1WLo lo 1 (fun x => ite_eq_right (not_lt.mpr x.2.2.le)) p1JumpSecExists.2.2
    apply (freeYonedaHomEquiv D _).injective
    apply TopCat.Sheaf.eq_of_locally_eq₂ (R.cocomplex.X 0) (homOfLE up) (homOfLE lo) p1WUp_sup_p1WLo.ge
    · rw [← freeYonedaHomEquiv_incl_comp, ← freeYonedaHomEquiv_incl_comp, h₁]
    · rw [← freeYonedaHomEquiv_incl_comp, ← freeYonedaHomEquiv_incl_comp, h₂]
  have hv' : (Opens.mayerVietorisSquare (p1AffineOpen 0) (p1AffineOpen 1)).shortComplex.f ≫ v =
      incl p1WPos_sup_p1WNeg.ge ≫ y := by
    have e := res _ J p1WPos_sup_p1WNeg.ge p1U01 p1U01 (𝟙 _) k (𝟙 _) rfl
      1 ((SC _).iCycles 1 w)
    rw [TopCat.singularCochainComplexMap_id, HomologicalComplex.id_f,
      ConcreteCategory.id_apply] at e
    exact hv.trans e.symm
  let a := freeYonedaTopUnit (X := X1) ≫ incl p1AffineOpen_sup.ge
  have ht : a ≫ t = freeYonedaTopUnit (X := X1) ≫
      Φ ⊤ X1 (TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X1) : Set X1)))
        2 ((SC X1).iCycles 2 z) := by
    have e := res ⊤ W p1AffineOpen_sup.ge X1 X1
      (TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X1) : Set X1)))
      j (𝟙 _) rfl 2 ((SC X1).iCycles 2 z)
    rw [TopCat.singularCochainComplexMap_id, HomologicalComplex.id_f,
      ConcreteCategory.id_apply] at e
    exact (Category.assoc _ _ _).trans (congrArg (freeYonedaTopUnit ≫ ·) e)
  obtain ⟨ha, heq⟩ := hglobal z
  rw [hz] at heq
  have hat : (a ≫ t) ≫ R.cocomplex.d 2 3 = 0 := by rw [ht]; exact ha
  refine heq.trans (Eq.trans ?_ (doubleBoundarySign
    (Opens.mayerVietorisSquare p1WPos p1WNeg).shortComplex_shortExact
    (Opens.mayerVietorisSquare (p1AffineOpen 0) (p1AffineOpen 1)).shortComplex_shortExact
    R p1Iota (incl p1WPos_sup_p1WNeg.ge) a _ (p1TopSection_retract W p1AffineOpen_sup.ge)
    jump _ p1Twist_exp_eq_iterated_mv u v y t hu' hdu hv' hdv hat))
  congr 1
  exact ht.symm


/-- The integral first Chern class of the twist equals `- ((cochainModelComparison ℤ X1 2).inv p1Alpha2)`. -/
private lemma integralFirstChernClass_twist_eq :
    integralFirstChernClass 1 P1 (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber =
      -(cochainModelComparison ℤ X1 2).inv p1Alpha2 := by
  set L := (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber
  set σ := SheafSingular.singularToConstantSheafCohomology 1 P1 2
  have hbij := SheafSingular.singularToConstantSheafCohomology_bijective 1 P1 2
  have h1 := singularToConstantSheafCohomology_integralFirstChernClass (n := 1) P1 L
  have h2 := p1SingularComparison
  -- Both sides lie in the HodgeConjecture model; apply the injective `σ`.
  have hleft : σ (integralFirstChernClass 1 P1 L) =
      (Abelian.Ext.mk₀ p1Iota).postcomp _ (add_zero 2) (exponentialChernClass 1 P1 L) := h1
  have hright : σ (-(cochainModelComparison ℤ X1 2).inv p1Alpha2) =
      (Abelian.Ext.mk₀ p1Iota).postcomp _ (add_zero 2) (exponentialChernClass 1 P1 L) := by
    rw [map_neg, h2, neg_neg]
  have key : σ (integralFirstChernClass 1 P1 L) =
      σ (-(cochainModelComparison ℤ X1 2).inv p1Alpha2) := hleft.trans hright.symm
  have hEq : integralFirstChernClass 1 P1 L =
      -(cochainModelComparison ℤ X1 2).inv p1Alpha2 :=
    (AddEquiv.ofBijective σ hbij).injective key
  exact hEq

/-- The exponential class of the two-chart twist has degree minus one in
the library's complex homological orientation. -/
@[blueprint "projective_line_twist_exponential_degree"]
theorem projectiveLineTwistExponentialDegree :
    let X := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
    let c := integralFirstChernClass 1 (Projectivization ℂ (Fin 2 → ℂ))
      (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber
    SymplecticGeometry.complexManifoldEvalFundamentalClass (Fin 1 → ℂ)
      (Projectivization ℂ (Fin 2 → ℂ)) (finrank_fin_fun ℂ)
      ((X.integralCohomologyEquiv 2).symm ((cochainModelComparison ℤ X 2).hom c)) = -1 := by
  change SymplecticGeometry.complexManifoldEvalFundamentalClass (Fin 1 → ℂ) P1 (finrank_fin_fun ℂ)
      ((X1.integralCohomologyEquiv 2).symm
        ((cochainModelComparison ℤ X1 2).hom
          (integralFirstChernClass 1 P1
            (Projectivization.twistCore (𝕜 := ℂ) (n := 1) 1).Fiber))) = -1
  rw [integralFirstChernClass_twist_eq]
  have hhom : (cochainModelComparison ℤ X1 2).hom
      (-(cochainModelComparison ℤ X1 2).inv p1Alpha2) = -p1Alpha2 := by
    rw [map_neg]
    exact congrArg Neg.neg (Iso.inv_hom_id_apply (cochainModelComparison ℤ X1 2) p1Alpha2)
  rw [hhom]
  have hneg : (X1.integralCohomologyEquiv 2).symm (-p1Alpha2) =
      - (X1.integralCohomologyEquiv 2).symm p1Alpha2 := by
    rw [map_neg]
  rw [hneg, SymplecticGeometry.complexManifoldEvalFundamentalClass_def, map_neg]
  rw [← SymplecticGeometry.complexManifoldEvalFundamentalClass_def]
  rw [p1_iterated_mv_eval]

end SheafSingularComparison

end

end HodgeAtoms
