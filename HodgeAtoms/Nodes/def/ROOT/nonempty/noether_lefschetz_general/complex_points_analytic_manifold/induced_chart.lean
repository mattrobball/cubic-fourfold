module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.analytic_manifold_and_embedding.local_holomorphic_zero_locus_chart
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian
public import Hironaka.Algebra.Proj.Dehomogenize
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.projectiveAffineCoords
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.CategoryTheory.Countable
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Data.Finsupp.Weight

@[expose] public section

open Set Topology HodgeAtoms
open scoped Manifold ContDiff

/-- At a point `p` with invertible last-coordinate derivative, the induced chart
projects to the four retained affine coordinates. Its source contains `p` and
is homeomorphic to the implicit-function graph. The inverse recovers all five
affine coordinates by undoing `s` on the graph of the implicit function. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.induced_chart"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.induced_chart»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (p : cubicFourfoldComplexPoints F hF hhom) (j : Fin 6) (_hj : p.1.rep j ≠ 0)
    (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) (i : Fin 5)
    (s : Fin 4 ⊕ Fin 1 ≃ Fin 5) (_hsi : s (Sum.inr 0) = i) :
    let f : MvPolynomial (Fin 5) ℂ :=
      MvPolynomial.rename e.symm (AlgebraicGeometry.Proj.dehomogenize ℂ j F)
    let P : Fin 1 → MvPolynomial (Fin 4 ⊕ Fin 1) ℂ :=
      fun _ => MvPolynomial.rename s.symm f
    let G : (Fin 4 → ℂ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
      fun q t => MvPolynomial.eval (Sum.elim q.1 q.2) (P t)
    let a : Fin 4 → ℂ := fun k => projectiveAffineCoords p.1 j (e (s (Sum.inl k))).1
    let b : Fin 1 → ℂ := fun k => projectiveAffineCoords p.1 j (e (s (Sum.inr k))).1
    ∀ (hab : G (a, b) = 0)
      (hinv : (fderiv ℂ (fun w => G (a, w)) b).IsInvertible),
    ∃ (c : OpenPartialHomeomorph (cubicFourfoldComplexPoints F hF hhom) (Fin 4 → ℂ)),
      let graph := HodgeAtoms.HolomorphicZeroLocusChart.ofPolynomial P G (fun _ => rfl) a b hab hinv
      let U := graph.U
      let V := graph.V
      let g := graph.g
      let graphChart := graph.graphChart
      p ∈ c.source ∧
      c.target = U ∧
      c.source = {q | q.1.rep j ≠ 0 ∧
        (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1) ∈ U ∧
        (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1) ∈ V} ∧
      ∃ k : c.source ≃ₜ
          {q : (Fin 4 → ℂ) × (Fin 1 → ℂ) // q ∈ U ×ˢ V ∧ G q = 0},
        (∀ q, (k q).1 =
          (fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inl t))).1,
           fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inr t))).1)) ∧
        (∀ q : c.source, c q.1 =
          fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inl t))).1) ∧
        (∀ q, c q.1 = (graphChart.symm (k q)).1) ∧
        ∀ z (_hz : z ∈ U), ∀ t : Fin 5,
          projectiveAffineCoords (c.symm z).1 j (e t).1 = Sum.elim z (g z) (s.symm t) := by
  classical
  intro f P G a b hab hinv
  let graph := HodgeAtoms.HolomorphicZeroLocusChart.ofPolynomial P G (fun _ => rfl) a b hab hinv
  let U := graph.U
  let V := graph.V
  let g := graph.g
  let graphChart := graph.graphChart
  have he1 := graph.graphChart_apply
  have hUo := graph.isOpen_U
  have haU := graph.mem_U
  have hVo := graph.isOpen_V
  have hbV := graph.mem_V
  have hmaps := graph.mapsTo
  have hgabc := graph.apply_center
  have hdiff := graph.differentiableOn
  have hiff := graph.zero_iff
  have hFv : ∀ q : cubicFourfoldComplexPoints F hF hhom, MvPolynomial.eval q.1.rep F = 0 := by
    intro q
    have hp : q.1 ∈ TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := q.2
    rw [TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom)] at hp
    exact hp 0
  have hf_eq : f = MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
      (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)) F := by
    show MvPolynomial.rename e.symm (AlgebraicGeometry.Proj.dehomogenize ℂ j F) = _
    simp only [AlgebraicGeometry.Proj.dehomogenize, MvPolynomial.rename_aeval, apply_dite,
      map_one, MvPolynomial.rename_X]
    rw [MvPolynomial.aeval_eq_eval₂Hom]
  have hchart0 : ∀ (q : cubicFourfoldComplexPoints F hF hhom) (_hqj : q.1.rep j ≠ 0),
      MvPolynomial.eval (fun t => projectiveAffineCoords q.1 j (e t).1) f = 0 := by
    intro q hqj
    have heq := («def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.chart_equation_at_point»
      F hF hhom q.1.rep (hFv q) j hqj e).2
    rw [hf_eq]
    exact heq
  have hscale : ∀ (c : ℂ) (x : Fin 6 → ℂ), MvPolynomial.eval (fun k => c * x k) F = c ^ 3 * MvPolynomial.eval x F := by
    intro c x
    have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
    conv_lhs => rw [F.as_sum, map_sum]
    conv_rhs => rw [F.as_sum, map_sum]
    simp only [MvPolynomial.eval_monomial]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdeg : (∑ i ∈ d.support, d i) = 3 := by
      have := hhomF.degree_eq_sum_deg_support hd
      omega
    simp only [Finsupp.prod]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, hdeg]
    ring
  have hfdef : f = MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
      (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)) F := hf_eq
  have hrep_iff : ∀ (v : {v : Fin 6 → ℂ // v ≠ 0}) (j' : Fin 6),
      (Projectivization.mk' ℂ v).rep j' ≠ 0 ↔ v.1 j' ≠ 0 := by
    intro v j'
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
    rw [Projectivization.mk'_eq_mk, ← ha]
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_ne_zero_iff]
    exact and_iff_right (Units.ne_zero a)
  have heval : ∀ x : Fin 5 → ℂ,
      MvPolynomial.eval x f =
        MvPolynomial.eval (fun k => if hk : k = j then 1 else x (e.symm ⟨k, hk⟩)) F := by
    intro x
    have hd : f = MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
        (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)) F := hf_eq
    rw [hd]
    change (MvPolynomial.eval₂Hom (RingHom.id ℂ) x)
      (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
        (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)) F) = _
    have hc : (MvPolynomial.eval₂Hom (RingHom.id ℂ) x).comp
        (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) = RingHom.id ℂ := by
      ext z
      simp
    have hg : (fun k => MvPolynomial.eval₂Hom (RingHom.id ℂ) x
        ((fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)) k)) =
        fun k => if hk : k = j then 1 else x (e.symm ⟨k, hk⟩) := by
      funext k
      by_cases hk : k = j <;> simp [hk]
    change ((MvPolynomial.eval₂Hom (RingHom.id ℂ) x).comp
      (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
        (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)))) F = _
    rw [MvPolynomial.comp_eval₂Hom, hc, hg]
    rfl
  have hcomp : ∀ (q : cubicFourfoldComplexPoints F hF hhom),
      (Sum.elim (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1)
        (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1)) ∘ s.symm =
        fun t => projectiveAffineCoords q.1 j (e t).1 := by
    intro q
    funext k
    simp only [Function.comp_apply]
    cases hs : s.symm k with
    | inl m =>
      rw [Sum.elim_inl]
      have hsk : s (Sum.inl m) = k := by
        rw [← hs]; exact Equiv.apply_symm_apply s k
      rw [hsk]
    | inr m =>
      rw [Sum.elim_inr]
      have hsk : s (Sum.inr m) = k := by
        rw [← hs]; exact Equiv.apply_symm_apply s k
      rw [hsk]
  have hpreP : Projectivization.mk' ℂ ⁻¹' {q : Projectivization ℂ (Fin 6 → ℂ) | q.rep j ≠ 0} =
      {v : {v : Fin 6 → ℂ // v ≠ 0} | v.1 j ≠ 0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    exact hrep_iff v j
  have hopenP : IsOpen {q : Projectivization ℂ (Fin 6 → ℂ) | q.rep j ≠ 0} := by
    refine (Projectivization.isQuotientMap_mk'.isCoinducing.isOpen_preimage).mp ?_
    rw [hpreP]
    have hset : {v : {v : Fin 6 → ℂ // v ≠ 0} | v.1 j ≠ 0} =
        (fun v => v.1 j) ⁻¹' {0}ᶜ := by ext v; simp
    rw [hset]
    exact isOpen_compl_singleton.preimage ((continuous_apply j).comp continuous_subtypeVal)
  have hratio : ∀ (v : {v : Fin 6 → ℂ // v ≠ 0}) (j' : Fin 6) (k : Fin 5),
      (Projectivization.mk' ℂ v).rep (j'.succAbove k) / (Projectivization.mk' ℂ v).rep j' =
        v.1 (j'.succAbove k) / v.1 j' := by
    intro v j' k
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
    rw [Projectivization.mk'_eq_mk, ← ha]
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    exact mul_div_mul_left _ _ (Units.ne_zero a)
  have hcompP : (fun q : Projectivization ℂ (Fin 6 → ℂ) => fun k => q.rep (j.succAbove k) / q.rep j) ∘
      Projectivization.mk' ℂ = fun v k => v.1 (j.succAbove k) / v.1 j := by
    funext v k
    exact hratio v j k
  have hcontOnP : ContinuousOn (fun q : Projectivization ℂ (Fin 6 → ℂ) =>
      fun k => q.rep (j.succAbove k) / q.rep j) {q | q.rep j ≠ 0} := by
    refine (Topology.IsQuotientMap.continuousOn_isOpen_iff Projectivization.isQuotientMap_mk' hopenP).mpr ?_
    rw [hcompP, hpreP]
    refine continuousOn_pi' (fun k => ?_)
    apply ContinuousOn.div _ _ (fun v hv => hv)
    · exact ((continuous_apply _).comp continuous_subtypeVal).continuousOn
    · exact ((continuous_apply j).comp continuous_subtypeVal).continuousOn
  have hcontOnX : ContinuousOn
      (fun q : cubicFourfoldComplexPoints F hF hhom => fun k => q.1.rep (j.succAbove k) / q.1.rep j)
      {q | q.1.rep j ≠ 0} := by
    have hv : Continuous (fun q : cubicFourfoldComplexPoints F hF hhom => (q.1 :
        Projectivization ℂ (Fin 6 → ℂ))) := continuous_subtypeVal
    have hS : {q : cubicFourfoldComplexPoints F hF hhom | q.1.rep j ≠ 0} =
        (fun q : cubicFourfoldComplexPoints F hF hhom => (q.1 : Projectivization ℂ (Fin 6 → ℂ))) ⁻¹'
          {q : Projectivization ℂ (Fin 6 → ℂ) | q.rep j ≠ 0} := rfl
    rw [hS]
    exact ContinuousOn.comp hcontOnP hv.continuousOn (fun q hq => hq)
  have hGzero : ∀ (q : cubicFourfoldComplexPoints F hF hhom) (_hqj : q.1.rep j ≠ 0),
      G ((fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1),
        (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1)) = 0 := by
    intro q hqj
    funext t
    show MvPolynomial.eval
      (Sum.elim (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1)
        (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1))
      (MvPolynomial.rename s.symm f) = 0
    rw [MvPolynomial.eval_rename, hcomp q]
    exact hchart0 q hqj
  let vec : (Fin 4 → ℂ) → (Fin 1 → ℂ) → (Fin 6 → ℂ) := fun z w i =>
    if hi : i = j then 1 else Sum.elim z w (s.symm (e.symm ⟨i, hi⟩))
  have hvec_j : ∀ (z : Fin 4 → ℂ) (w : Fin 1 → ℂ), vec z w j = 1 := by
    intro z w
    simp [vec]
  have hvec_e : ∀ (z : Fin 4 → ℂ) (w : Fin 1 → ℂ) (t : Fin 5),
      vec z w (e t).1 = Sum.elim z w (s.symm t) := by
    intro z w t
    have hsub : e.symm ⟨(e t).1, (e t).2⟩ = t := Equiv.symm_apply_apply e t
    simp only [vec, dif_neg (e t).2]
    rw [hsub]
  have hvec_ne : ∀ (z : Fin 4 → ℂ) (w : Fin 1 → ℂ), vec z w ≠ 0 := by
    intro z w h
    have h0 := congrFun h j
    simp [hvec_j] at h0
  have hvanish : ∀ (z : Fin 4 → ℂ) (w : Fin 1 → ℂ), G (z, w) = 0 →
      MvPolynomial.eval (vec z w) F = 0 := by
    intro z w hGw
    have h1 : MvPolynomial.eval (fun t => Sum.elim z w (s.symm t)) f = 0 := by
      have h2 : MvPolynomial.eval ((Sum.elim z w) ∘ s.symm) f = 0 := by
        rw [← MvPolynomial.eval_rename]
        exact congrFun hGw 0
      exact h2
    have h4 := heval (fun t => Sum.elim z w (s.symm t))
    have h5 : (fun k => if hk : k = j then 1 else
        (fun t => Sum.elim z w (s.symm t)) (e.symm ⟨k, hk⟩)) = vec z w := by
      funext k
      by_cases hk : k = j
      · simp [vec, hk]
      · simp [vec, hk]
    rw [h5] at h4
    rw [← h4]
    exact h1
  let pPoint : (Fin 4 → ℂ) × (Fin 1 → ℂ) → Projectivization ℂ (Fin 6 → ℂ) :=
    fun q => Projectivization.mk' ℂ ⟨vec q.1 q.2, hvec_ne q.1 q.2⟩
  have hmem : ∀ {z : Fin 4 → ℂ} {w : Fin 1 → ℂ}, G (z, w) = 0 →
      pPoint (z, w) ∈ TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := by
    intro z w hGw
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (vec z w) (hvec_ne z w)
    have hrepEq : (pPoint (z, w)).rep = a • vec z w := by
      show (Projectivization.mk' ℂ ⟨vec z w, hvec_ne z w⟩).rep = a • vec z w
      rw [Projectivization.mk'_eq_mk]
      exact ha.symm
    rw [TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom)]
    intro i
    rw [hrepEq]
    have hvk : MvPolynomial.eval (a • vec z w) F = (a : ℂ) ^ 3 * MvPolynomial.eval (vec z w) F := by
      have hsm : (fun k => (a : ℂ) * vec z w k) = (a : ℂ) • vec z w := by
        funext k
        simp [Pi.smul_apply, smul_eq_mul]
      rw [(show (a • vec z w) = (fun k => (a : ℂ) * vec z w k) from hsm.symm)]
      exact hscale (a : ℂ) (vec z w)
    rw [hvk, hvanish z w hGw, mul_zero]
  have hpointCont : Continuous pPoint := by
    apply Projectivization.continuous_mk'.comp
    apply Continuous.subtype_mk _ _
    · apply continuous_pi
      intro i
      by_cases hi : i = j
      · subst hi
        simp only [vec, dif_pos rfl]
        exact continuous_const
      · have hidx : (fun q : (Fin 4 → ℂ) × (Fin 1 → ℂ) => vec q.1 q.2 i) =
            fun q => Sum.elim q.1 q.2 (s.symm (e.symm ⟨i, hi⟩)) := by
          funext q
          simp [vec, hi]
        rw [hidx]
        cases hsub : s.symm (e.symm ⟨i, hi⟩) with
        | inl k =>
          exact (continuous_apply k).comp continuous_fst
        | inr k =>
          exact (continuous_apply k).comp continuous_snd
  have hpointrep : ∀ (z : Fin 4 → ℂ) (w : Fin 1 → ℂ), (pPoint (z, w)).rep j ≠ 0 := by
    intro z w
    exact (hrep_iff ⟨vec z w, hvec_ne z w⟩ j).mpr (by simp [hvec_j])
  have hpt : ∀ (z : Fin 4 → ℂ) (w : Fin 1 → ℂ) (t : Fin 5),
      projectiveAffineCoords (pPoint (z, w)) j (e t).1 = Sum.elim z w (s.symm t) := by
    intro z w t
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (vec z w) (hvec_ne z w)
    have hrepEq : (pPoint (z, w)).rep = a • vec z w := by
      show (Projectivization.mk' ℂ ⟨vec z w, hvec_ne z w⟩).rep = a • vec z w
      rw [Projectivization.mk'_eq_mk]
      exact ha.symm
    simp only [projectiveAffineCoords, hrepEq, Pi.smul_apply, Units.smul_def, smul_eq_mul,
      hvec_e, hvec_j]
    rw [mul_div_mul_left _ _ (Units.ne_zero a), div_one]
  let e' : Fin 5 ≃ {k : Fin 6 // k ≠ j} :=
    Equiv.ofBijective
      (fun k => ⟨j.succAbove k, Fin.succAbove_ne j k⟩)
      ⟨(fun a b hab => Fin.succAbove_right_injective (congrArg Subtype.val hab)),
        (fun k => by
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq k.property
          exact ⟨i, Subtype.ext hi⟩)⟩
  have hcontProj1 : ContinuousOn (fun q : cubicFourfoldComplexPoints F hF hhom =>
      fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1) {q | q.1.rep j ≠ 0} := by
    have hfun : (fun q : cubicFourfoldComplexPoints F hF hhom =>
        fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1) =
        (fun z k => z (e'.symm (e (s (Sum.inl k))))) ∘ (fun q : cubicFourfoldComplexPoints F hF hhom =>
          fun k => q.1.rep (j.succAbove k) / q.1.rep j) := by
      funext q k
      simp only [projectiveAffineCoords, Function.comp_apply]
      rw [(congrArg Subtype.val (Equiv.apply_symm_apply e' (e (s (Sum.inl k))))).symm]
      rfl
    rw [hfun]
    exact ContinuousOn.comp (t := Set.univ)
      (continuous_pi (fun k => continuous_apply _)).continuousOn hcontOnX (Set.mapsTo_univ _ _)
  have hcontProj2 : ContinuousOn (fun q : cubicFourfoldComplexPoints F hF hhom =>
      fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1) {q | q.1.rep j ≠ 0} := by
    have hfun : (fun q : cubicFourfoldComplexPoints F hF hhom =>
        fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1) =
        (fun z k => z (e'.symm (e (s (Sum.inr k))))) ∘ (fun q : cubicFourfoldComplexPoints F hF hhom =>
          fun k => q.1.rep (j.succAbove k) / q.1.rep j) := by
      funext q k
      simp only [projectiveAffineCoords, Function.comp_apply]
      rw [(congrArg Subtype.val (Equiv.apply_symm_apply e' (e (s (Sum.inr k))))).symm]
      rfl
    rw [hfun]
    exact ContinuousOn.comp (t := Set.univ)
      (continuous_pi (fun k => continuous_apply _)).continuousOn hcontOnX (Set.mapsTo_univ _ _)
  set Ssrc : Set (cubicFourfoldComplexPoints F hF hhom) := {q | q.1.rep j ≠ 0 ∧
    (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1) ∈ U ∧
    (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1) ∈ V} with hSsrc
  set Tset : Set (cubicFourfoldComplexPoints F hF hhom) := {q | q.1.rep j ≠ 0} with hTset
  have hTsub : Ssrc ⊆ Tset := fun q hq => hq.1
  have hTopen : IsOpen Tset := hopenP.preimage continuous_subtypeVal
  have hproj1 : ∀ (z : Fin 4 → ℂ) (hz : z ∈ U),
      (fun k => projectiveAffineCoords
        (⟨pPoint (z, g z), hmem ((hiff z hz (g z) (hmaps hz)).mpr rfl)⟩ :
          cubicFourfoldComplexPoints F hF hhom).1 j (e (s (Sum.inl k))).1) = z := by
    intro z hz
    funext k
    show projectiveAffineCoords (pPoint (z, g z)) j (e (s (Sum.inl k))).1 = z k
    rw [hpt z (g z)]
    simpa only [Equiv.symm_apply_apply, Sum.elim_inl]
  have hproj2 : ∀ (z : Fin 4 → ℂ) (hz : z ∈ U),
      (fun k => projectiveAffineCoords
        (⟨pPoint (z, g z), hmem ((hiff z hz (g z) (hmaps hz)).mpr rfl)⟩ :
          cubicFourfoldComplexPoints F hF hhom).1 j (e (s (Sum.inr k))).1) = g z := by
    intro z hz
    funext k
    show projectiveAffineCoords (pPoint (z, g z)) j (e (s (Sum.inr k))).1 = g z k
    rw [hpt z (g z)]
    simpa only [Equiv.symm_apply_apply, Sum.elim_inr]
  let invPt : (Fin 4 → ℂ) → (cubicFourfoldComplexPoints F hF hhom) := fun z =>
    if hz : z ∈ U then ⟨pPoint (z, g z), hmem ((hiff z hz (g z) (hmaps hz)).mpr rfl)⟩ else p
  have hgraphCont : Continuous (fun z : U => (z.1, g z.1)) :=
    (continuous_subtypeVal.prodMk (continuousOn_iff_continuous_domRestrict.mp hdiff.continuousOn))
  have hptCont : ContinuousOn (fun z : Fin 4 → ℂ => pPoint (z, g z)) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hpointCont.comp hgraphCont
  have hptContSub : ContinuousOn invPt U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hC : Continuous (fun z : U => (⟨pPoint (z.1, g z.1),
        hmem ((hiff z.1 z.2 (g z.1) (hmaps z.2)).mpr rfl)⟩ :
        cubicFourfoldComplexPoints F hF hhom)) :=
      Continuous.subtype_mk (p := fun q : Projectivization ℂ (Fin 6 → ℂ) =>
        q ∈ TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F))
        (f := fun z : U => pPoint (z.1, g z.1)) (hpointCont.comp hgraphCont)
        (fun z => hmem ((hiff z.1 z.2 (g z.1) (hmaps z.2)).mpr rfl))
    refine hC.congr (fun z => ?_)
    show (⟨pPoint (z.1, g z.1), hmem ((hiff z.1 z.2 (g z.1) (hmaps z.2)).mpr rfl)⟩ :
      cubicFourfoldComplexPoints F hF hhom) = U.domRestrict invPt z
    simp only [Set.domRestrict_apply]
    simp [invPt, z.2]
  have hpt1 : ∀ (z : Fin 4 → ℂ) (hz : z ∈ U),
      (fun k => projectiveAffineCoords (invPt z).1 j (e (s (Sum.inl k))).1) = z := by
    intro z hz
    have hzi : invPt z = ⟨pPoint (z, g z), hmem ((hiff z hz (g z) (hmaps hz)).mpr rfl)⟩ := by
      simp [invPt, hz]
      rfl
    rw [hzi]
    exact hproj1 z hz
  have hpt2 : ∀ (z : Fin 4 → ℂ) (hz : z ∈ U),
      (fun k => projectiveAffineCoords (invPt z).1 j (e (s (Sum.inr k))).1) = g z := by
    intro z hz
    have hzi : invPt z = ⟨pPoint (z, g z), hmem ((hiff z hz (g z) (hmaps hz)).mpr rfl)⟩ := by
      simp [invPt, hz]
      rfl
    rw [hzi]
    exact hproj2 z hz
  have hSopen : IsOpen Ssrc := by
    have hSeq : Ssrc = Tset ∩
        ((fun q : cubicFourfoldComplexPoints F hF hhom =>
          ((fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1),
          (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1))) ⁻¹' (U ×ˢ V)) := by
      ext q
      simp only [hSsrc, hTset, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_prod]
    rw [hSeq]
    exact ContinuousOn.isOpen_inter_preimage
      (hcontProj1.prodMk hcontProj2) hTopen (hUo.prod hVo)
  let c : OpenPartialHomeomorph (cubicFourfoldComplexPoints F hF hhom) (Fin 4 → ℂ) :=
    { toFun := fun q k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1
      invFun := invPt
      source := Ssrc
      target := U
      map_source' := by
        intro q hq
        exact hq.2.1
      map_target' := by
        intro z hz
        have hzi : invPt z = (⟨pPoint (z, g z), hmem ((hiff z hz (g z) (hmaps hz)).mpr rfl)⟩ :
          cubicFourfoldComplexPoints F hF hhom) := by
          simp [invPt, hz]
          rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hzi]
          exact hpointrep z (g z)
        · rw [hzi, hproj1 z hz]
          exact hz
        · rw [hzi, hproj2 z hz]
          exact hmaps hz
      continuousOn_toFun := hcontProj1.mono hTsub
      continuousOn_invFun := hptContSub
      left_inv' := by
        intro q hq
        let z : Fin 4 → ℂ := fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1
        let w : Fin 1 → ℂ := fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1
        have hz : z ∈ U := hq.2.1
        have hw : w ∈ V := hq.2.2
        have hgraph : G (z, w) = 0 := by
          simpa [z, w] using hGzero q hq.1
        have hwg : w = g z := (hiff z hz w hw).mp hgraph
        change invPt z = q
        have hzi : invPt z = (⟨pPoint (z, g z),
            hmem ((hiff z hz (g z) (hmaps hz)).mpr rfl)⟩ : cubicFourfoldComplexPoints F hF hhom) := by
          simp [invPt, hz]
          rfl
        rw [hzi]
        apply Subtype.ext
        have hpoint : pPoint (z, g z) = q.1 := by
          rw [← Projectivization.mk_rep (pPoint (z, g z)), ← Projectivization.mk_rep q.1]
          symm
          apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
          refine ⟨q.1.rep j / (pPoint (z, g z)).rep j, ?_⟩
          funext i
          simp only [Pi.smul_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst i
            field_simp [hpointrep z (g z)]
          · let t : Fin 5 := e.symm ⟨i, hij⟩
            have ht : (e t).1 = i :=
              congrArg Subtype.val (Equiv.apply_symm_apply e ⟨i, hij⟩)
            have hqcoord : projectiveAffineCoords q.1 j i =
                Sum.elim z w (s.symm t) := by
              cases hs : s.symm t with
              | inl k =>
                have hst : s (Sum.inl k) = t := by
                  rw [← hs]
                  exact Equiv.apply_symm_apply s t
                simpa [z, w, hs, hst, ht]
              | inr k =>
                have hst : s (Sum.inr k) = t := by
                  rw [← hs]
                  exact Equiv.apply_symm_apply s t
                simpa [z, w, hs, hst, ht]
            have hpcoord : projectiveAffineCoords (pPoint (z, g z)) j i =
                Sum.elim z (g z) (s.symm t) := by
              simpa [ht] using hpt z (g z) t
            have hcoord : projectiveAffineCoords q.1 j i =
                projectiveAffineCoords (pPoint (z, g z)) j i := by
              calc
                projectiveAffineCoords q.1 j i = Sum.elim z w (s.symm t) := hqcoord
                _ = Sum.elim z (g z) (s.symm t) := by rw [hwg]
                _ = projectiveAffineCoords (pPoint (z, g z)) j i := hpcoord.symm
            have hratio : q.1.rep i / q.1.rep j =
                (pPoint (z, g z)).rep i / (pPoint (z, g z)).rep j := by
              change projectiveAffineCoords q.1 j i =
                projectiveAffineCoords (pPoint (z, g z)) j i
              exact hcoord
            have hpj : (pPoint (z, g z)).rep j ≠ 0 := hpointrep z (g z)
            field_simp [hq.1, hpj] at hratio ⊢
            exact hratio.symm
        exact hpoint
      right_inv' := by
        intro z hz
        exact hpt1 z hz
      open_source := hSopen
      open_target := hUo }
  have htof : ∀ (q : cubicFourfoldComplexPoints F hF hhom), q ∈ Ssrc →
      ((fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1),
        (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1)) ∈
        U ×ˢ V ∧
          G ((fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1),
            (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1)) = 0 := by
    intro q hq
    have hq1 : (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inl k))).1) ∈ U := hq.2.1
    have hq2 : (fun k => projectiveAffineCoords q.1 j (e (s (Sum.inr k))).1) ∈ V := hq.2.2
    exact ⟨⟨hq1, hq2⟩, hGzero q hq.1⟩
  let k : c.source ≃ₜ
      {q : (Fin 4 → ℂ) × (Fin 1 → ℂ) // q ∈ U ×ˢ V ∧ G q = 0} :=
    c.toHomeomorphSourceTarget.trans graphChart
  have hkpair : ∀ q : c.source,
      (k q).1 =
        (fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inl t))).1,
         fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inr t))).1) := by
    intro q
    let z : Fin 4 → ℂ := fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inl t))).1
    let w : Fin 1 → ℂ := fun t => projectiveAffineCoords q.1.1 j (e (s (Sum.inr t))).1
    have hzw := htof q.1 q.2
    have hwg : w = g z := (hiff z hzw.1.1 w hzw.1.2).mp hzw.2
    have hc : (c.toHomeomorphSourceTarget q).1 = z := rfl
    change graphChart (c.toHomeomorphSourceTarget q) = (z, w)
    rw [he1 (c.toHomeomorphSourceTarget q), hc]
    exact Prod.ext rfl hwg.symm
  have hcSymm (z : Fin 4 → ℂ) : c.symm z = invPt z := by
    rw [← OpenPartialHomeomorph.coe_toPartialEquiv_symm]
    rfl
  refine ⟨c, ?_⟩
  constructor
  · change p ∈ Ssrc
    simpa [Ssrc, a, b] using (show p.1.rep j ≠ 0 ∧ a ∈ U ∧ b ∈ V from ⟨_hj, haU, hbV⟩)
  · constructor
    · rfl
    · constructor
      · rfl
      · refine ⟨k, ?_⟩
        constructor
        · exact hkpair
        · constructor
          · intro q
            rfl
          · constructor
            · intro q
              change c q.1 = (graphChart.symm (graphChart (c.toHomeomorphSourceTarget q))).1
              exact (congrArg Subtype.val
                (graphChart.symm_apply_apply (c.toHomeomorphSourceTarget q))).symm
            · intro z hz t
              cases hs : s.symm t with
              | inl m =>
                have hst : s (Sum.inl m) = t := by
                  rw [← hs]
                  exact Equiv.apply_symm_apply s t
                rw [← hst]
                rw [hcSymm]
                simpa only [Equiv.symm_apply_apply, Sum.elim_inl] using congrFun (hpt1 z hz) m
              | inr m =>
                have hst : s (Sum.inr m) = t := by
                  rw [← hs]
                  exact Equiv.apply_symm_apply s t
                rw [← hst]
                rw [hcSymm]
                simpa only [Equiv.symm_apply_apply, Sum.elim_inr] using congrFun (hpt2 z hz) m
