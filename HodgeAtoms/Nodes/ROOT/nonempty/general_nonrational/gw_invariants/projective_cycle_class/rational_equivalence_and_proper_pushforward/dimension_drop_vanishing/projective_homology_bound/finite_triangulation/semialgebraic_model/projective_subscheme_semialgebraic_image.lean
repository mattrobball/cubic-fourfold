module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_semialgebraic_image.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.hermitian_projective_embedding

@[expose] public section

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace HodgeAtoms

/-- The Hermitian coordinate image of the complex points of a reduced projective scheme is
semialgebraic; its real dimension is bounded by twice the scheme dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_semialgebraic_image"]
theorem projective_subscheme_semialgebraic_image (n : ℕ) (W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsReduced W.left] [IsProjective W.hom] (j : W ⟶
      Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))))
    [IsClosedImmersion j.left] :
  let e : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ≃
      (Fin (n + 1) × Fin (n + 1) × Bool) := Fintype.equivFin _ |>.symm
  let A : Set (EuclideanSpace ℝ
      (Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)))) :=
    Set.range (fun x : AlgebraicGeometry.Point ℂ W =>
      WithLp.toLp 2 (fun i => hermitianProjectiveEmbedding n (Point.map j x) (e i)))
  TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A) := by
  obtain ⟨s, hs_hom, h_image, h_iff⟩ :=
    projective_subscheme_finite_homogeneous_zero_locus n W j
  show TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' Set.range
    (fun x : AlgebraicGeometry.Point ℂ W =>
      WithLp.toLp 2 (fun i => hermitianProjectiveEmbedding n (Point.map j x)
        ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) i))))
  have hB : WithLp.toLp 2 ⁻¹' (Set.range
      (fun x : AlgebraicGeometry.Point ℂ W =>
        WithLp.toLp 2 (fun i => hermitianProjectiveEmbedding n (Point.map j x)
          ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) i)))) =
      Set.range (fun (x : AlgebraicGeometry.Point ℂ W)
        (i : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool))) =>
        hermitianProjectiveEmbedding n (Point.map j x)
          ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) i)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by simpa using congrArg WithLp.ofLp hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  have hMain : TauCeti.IsSemialgebraic (Set.range
      (fun (x : AlgebraicGeometry.Point ℂ W)
        (i : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool))) =>
        hermitianProjectiveEmbedding n (Point.map j x)
          ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) i))) := by
    classical
    have hRe : ∀ P : MvPolynomial (Fin (n + 1) × Bool) ℂ,
        ∃ Q : MvPolynomial (Fin (n + 1) × Bool) ℝ,
          ∀ w : Fin (n + 1) × Bool → ℝ,
            MvPolynomial.eval w Q =
              (MvPolynomial.eval (fun t => ((w t : ℝ) : ℂ)) P).re := by
      intro P
      refine ⟨∑ m ∈ P.support, MvPolynomial.C (P.coeff m).re *
        MvPolynomial.monomial m 1, fun w => ?_⟩
      rw [map_sum (MvPolynomial.eval w), MvPolynomial.eval_eq]
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial,
        one_mul]
      show _ = Complex.reAddGroupHom _
      rw [map_sum Complex.reAddGroupHom]
      apply Finset.sum_congr rfl
      intro m hm
      show (P.coeff m).re * (∏ i ∈ m.support, w i ^ m i) =
        (P.coeff m * ∏ x ∈ m.support, ((w x : ℝ) : ℂ) ^ m x).re
      have h : (∏ x ∈ m.support, ((w x : ℝ) : ℂ) ^ m x) =
          ((∏ x ∈ m.support, w x ^ m x : ℝ) : ℂ) := by push_cast; ring
      rw [h]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hIm : ∀ P : MvPolynomial (Fin (n + 1) × Bool) ℂ,
        ∃ Q : MvPolynomial (Fin (n + 1) × Bool) ℝ,
          ∀ w : Fin (n + 1) × Bool → ℝ,
            MvPolynomial.eval w Q =
              (MvPolynomial.eval (fun t => ((w t : ℝ) : ℂ)) P).im := by
      intro P
      refine ⟨∑ m ∈ P.support, MvPolynomial.C (P.coeff m).im *
        MvPolynomial.monomial m 1, fun w => ?_⟩
      rw [map_sum (MvPolynomial.eval w), MvPolynomial.eval_eq]
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial,
        one_mul]
      show _ = Complex.imAddGroupHom _
      rw [map_sum Complex.imAddGroupHom]
      apply Finset.sum_congr rfl
      intro m hm
      show (P.coeff m).im * (∏ i ∈ m.support, w i ^ m i) =
        (P.coeff m * ∏ x ∈ m.support, ((w x : ℝ) : ℂ) ^ m x).im
      have h : (∏ x ∈ m.support, ((w x : ℝ) : ℂ) ^ m x) =
          ((∏ x ∈ m.support, w x ^ m x : ℝ) : ℂ) := by push_cast; ring
      rw [h]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have hBridge : ∀ (f : MvPolynomial (Fin (n + 1)) ℂ) (a b : Fin (n + 1) → ℝ),
        MvPolynomial.eval
            (fun t : Fin (n + 1) × Bool =>
              ((if t.2 then b t.1 else a t.1 : ℝ) : ℂ))
            (MvPolynomial.aeval (fun k : Fin (n + 1) =>
              MvPolynomial.X (k, false) +
                MvPolynomial.C Complex.I * MvPolynomial.X (k, true)) f) =
          MvPolynomial.eval
            (fun k => ((a k : ℝ) : ℂ) + ((b k : ℝ) : ℂ) * Complex.I) f := by
      intro f a b
      induction f using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p k hp =>
        rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp]
        congr 1
        simp
        ring
    have hQ : ∀ f : MvPolynomial (Fin (n + 1)) ℂ,
        ∃ Q0 Q1 : MvPolynomial (Fin (n + 1) × Bool) ℝ,
          (∀ (a b : Fin (n + 1) → ℝ),
            MvPolynomial.eval (fun t => if t.2 then b t.1 else a t.1) Q0 =
              (MvPolynomial.eval
                (fun k => ((a k : ℝ) : ℂ) + ((b k : ℝ) : ℂ) * Complex.I) f).re) ∧
          (∀ (a b : Fin (n + 1) → ℝ),
            MvPolynomial.eval (fun t => if t.2 then b t.1 else a t.1) Q1 =
              (MvPolynomial.eval
                (fun k => ((a k : ℝ) : ℂ) + ((b k : ℝ) : ℂ) * Complex.I) f).im) := by
      intro f
      obtain ⟨Q0, hQ0⟩ := hRe
        (MvPolynomial.aeval (fun k : Fin (n + 1) =>
          MvPolynomial.X (k, false) +
            MvPolynomial.C Complex.I * MvPolynomial.X (k, true)) f)
      obtain ⟨Q1, hQ1⟩ := hIm
        (MvPolynomial.aeval (fun k : Fin (n + 1) =>
          MvPolynomial.X (k, false) +
            MvPolynomial.C Complex.I * MvPolynomial.X (k, true)) f)
      refine ⟨Q0, Q1, fun a b => ?_, fun a b => ?_⟩
      · rw [hQ0 (fun t => if t.2 then b t.1 else a t.1), hBridge f a b]
      · rw [hQ1 (fun t => if t.2 then b t.1 else a t.1), hBridge f a b]
    choose Q0 Q1 hQ01 using hQ
    set Dpoly : MvPolynomial
        (Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕ (Fin (n + 1) × Bool)) ℝ :=
      (∑ k : Fin (n + 1), (MvPolynomial.X (Sum.inr (k, false)) ^ 2 +
        MvPolynomial.X (Sum.inr (k, true)) ^ 2)) with hDdef
    set Peq : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) →
        MvPolynomial
          (Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕ (Fin (n + 1) × Bool)) ℝ :=
      fun idx => MvPolynomial.X (Sum.inl idx) * Dpoly -
        (if ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).2.2 then
          MvPolynomial.X (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).1, true)) *
            MvPolynomial.X (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).2.1, false)) -
            MvPolynomial.X (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).1, false)) *
              MvPolynomial.X (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).2.1, true))
        else
          MvPolynomial.X (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).1, false)) *
            MvPolynomial.X (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).2.1, false)) +
            MvPolynomial.X (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).1, true)) *
              MvPolynomial.X (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).2.1, true))) with hPeqdef
    set S : Set (Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕
        (Fin (n + 1) × Bool) → ℝ) :=
      {W | MvPolynomial.eval W Dpoly ≠ 0 ∧ (∀ idx, MvPolynomial.eval W (Peq idx) = 0) ∧
        ∀ f ∈ s, MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q0 f)) = 0 ∧
          MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q1 f)) = 0} with hSdef
    have hSemialgLift : TauCeti.IsSemialgebraic S := by
      rw [hSdef]
      have hD : TauCeti.IsSemialgebraic
          {W : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕ (Fin (n + 1) × Bool) → ℝ |
            MvPolynomial.eval W Dpoly ≠ 0} :=
        TauCeti.isSemialgebraic_eval_ne_zero Dpoly
      have hEqs : TauCeti.IsSemialgebraic
          {W : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕ (Fin (n + 1) × Bool) → ℝ |
            ∀ idx, MvPolynomial.eval W (Peq idx) = 0} := by
        have : {W : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕ (Fin (n + 1) × Bool) → ℝ |
            ∀ idx, MvPolynomial.eval W (Peq idx) = 0} =
          ⋂ idx ∈ (↑(Finset.univ : Finset (Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)))) : Set _),
            {W | MvPolynomial.eval W (Peq idx) = 0} := by
          ext W
          simp [Set.mem_iInter]
        rw [this]
        exact TauCeti.IsSemialgebraic.biInter
          (Finset.finite_toSet Finset.univ)
          fun idx _ => TauCeti.isSemialgebraic_eval_eq_zero (Peq idx)
      have hFs : TauCeti.IsSemialgebraic
          {W : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕ (Fin (n + 1) × Bool) → ℝ |
            ∀ f ∈ s,
              MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q0 f)) = 0 ∧
                MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q1 f)) = 0} := by
        have : {W : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕ (Fin (n + 1) × Bool) → ℝ |
            ∀ f ∈ s,
              MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q0 f)) = 0 ∧
                MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q1 f)) = 0} =
          ⋂ f ∈ (s : Set (MvPolynomial (Fin (n + 1)) ℂ)),
            ({W | MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q0 f)) = 0} ∩
              {W | MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q1 f)) = 0}) := by
          ext W
          simp [Set.mem_iInter]
        rw [this]
        exact TauCeti.IsSemialgebraic.biInter (Finset.finite_toSet s)
          fun f _ => (TauCeti.isSemialgebraic_eval_eq_zero _).inter
            (TauCeti.isSemialgebraic_eval_eq_zero _)
      have hset : {W : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕ (Fin (n + 1) × Bool) → ℝ |
          MvPolynomial.eval W Dpoly ≠ 0 ∧ (∀ idx, MvPolynomial.eval W (Peq idx) = 0) ∧
            ∀ f ∈ s,
              MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q0 f)) = 0 ∧
                MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q1 f)) = 0} =
        {W | MvPolynomial.eval W Dpoly ≠ 0} ∩
          {W | ∀ idx, MvPolynomial.eval W (Peq idx) = 0} ∩
            {W | ∀ f ∈ s,
              MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q0 f)) = 0 ∧
                MvPolynomial.eval W (MvPolynomial.rename Sum.inr (Q1 f)) = 0} := by
        ext W
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
        tauto
      rw [hset]
      exact (hD.inter hEqs).inter hFs
    have hDeval : ∀ W : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕
        (Fin (n + 1) × Bool) → ℝ,
        MvPolynomial.eval W Dpoly =
          ∑ k : Fin (n + 1),
            ((W (Sum.inr (k, false))) ^ 2 + (W (Sum.inr (k, true))) ^ 2) := by
      intro W
      rw [hDdef]
      simp [map_sum]
    have hPeqval : ∀ (W : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕
        (Fin (n + 1) × Bool) → ℝ)
        (idx : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool))),
        MvPolynomial.eval W (Peq idx) =
          W (Sum.inl idx) * MvPolynomial.eval W Dpoly -
            (if ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).2.2 then
              W (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).1, true)) *
                W (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).2.1, false)) -
              W (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).1, false)) *
                W (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).2.1, true))
            else
              W (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).1, false)) *
                W (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).2.1, false)) +
              W (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).1, true)) *
                W (Sum.inr (((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx).2.1, true))) := by
      intro W idx
      rw [hPeqdef]
      split_ifs with h <;> simp [h]
    have hHerm : ∀ (p : AlgebraicGeometry.ComplexPoint
        (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))))
        (q : Fin (n + 1) × Fin (n + 1) × Bool),
        hermitianProjectiveEmbedding n p q =
          (let v := Function.surjInv
            (AlgebraicGeometry.ComplexProjectiveSpace.surjective_vectorToComplexPoint
              (n := n)) p
          if q.2.2 then
            (v.1 q.1 * star (v.1 q.2.1) /
              (((∑ k : Fin (n + 1), Complex.normSq (v.1 k) : ℝ) : ℂ))).im
          else
            (v.1 q.1 * star (v.1 q.2.1) /
              (((∑ k : Fin (n + 1), Complex.normSq (v.1 k) : ℝ) : ℂ))).re) := by
      intro p q
      rfl
    have hDevalW : ∀ (y : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) → ℝ)
        (u : Fin (n + 1) → ℂ),
        MvPolynomial.eval (Sum.elim y
          (fun t : Fin (n + 1) × Bool => if t.2 then (u t.1).im else (u t.1).re)) Dpoly =
          ∑ k : Fin (n + 1), Complex.normSq (u k) := by
      intro y u
      rw [hDeval]
      apply Finset.sum_congr rfl
      intro k _
      simp
      rw [Complex.normSq_apply]
      ring
    have hDpos : ∀ v : Fin (n + 1) → ℂ, v ≠ 0 → 0 < ∑ k, Complex.normSq (v k) := by
      intro v hv
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
      apply Finset.sum_pos'
      · intro i _
        exact Complex.normSq_nonneg _
      · exact ⟨k, Finset.mem_univ k, Complex.normSq_pos.mpr hk⟩
    have hDivre : ∀ (w : ℂ) (D : ℝ), D ≠ 0 → (w / ((D : ℝ) : ℂ)).re * D = w.re := by
      intro w D hD
      rw [Complex.div_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
      field_simp
      ring
    have hDivim : ∀ (w : ℂ) (D : ℝ), D ≠ 0 → (w / ((D : ℝ) : ℂ)).im * D = w.im := by
      intro w D hD
      rw [Complex.div_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
      field_simp
      ring
    have hReProd : ∀ u v : ℂ, (u * star v).re = u.re * v.re + u.im * v.im := by
      intro u v
      simp only [Complex.star_def]
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hImProd : ∀ u v : ℂ, (u * star v).im = u.im * v.re - u.re * v.im := by
      intro u v
      simp only [Complex.star_def]
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hScale : ∀ (c : ℂ) (hc : c ≠ 0) (v : Fin (n + 1) → ℂ)
        (q : Fin (n + 1) × Fin (n + 1) × Bool),
        (if q.2.2 then ((c • v) q.1 * star ((c • v) q.2.1) /
          (((∑ k : Fin (n + 1), Complex.normSq ((c • v) k) : ℝ) : ℂ))).im
        else ((c • v) q.1 * star ((c • v) q.2.1) /
          (((∑ k : Fin (n + 1), Complex.normSq ((c • v) k) : ℝ) : ℂ))).re) =
        (if q.2.2 then (v q.1 * star (v q.2.1) /
          (((∑ k : Fin (n + 1), Complex.normSq (v k) : ℝ) : ℂ))).im
        else (v q.1 * star (v q.2.1) /
          (((∑ k : Fin (n + 1), Complex.normSq (v k) : ℝ) : ℂ))).re) := by
      intro c hc v q
      have hDc : (∑ k : Fin (n + 1), Complex.normSq ((c • v) k)) =
          Complex.normSq c * (∑ k : Fin (n + 1), Complex.normSq (v k)) := by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]
      have hNum : ∀ i j : Fin (n + 1),
          ((c • v) i) * star ((c • v) j) =
            ((Complex.normSq c : ℝ) : ℂ) * (v i * star (v j)) := by
        intro i j
        simp only [Pi.smul_apply, smul_eq_mul, Complex.star_def]
        rw [map_mul]
        have h : c * (starRingEnd ℂ) c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
        calc (c * v i) * ((starRingEnd ℂ) c * (starRingEnd ℂ) (v j))
            = (c * (starRingEnd ℂ) c) * (v i * (starRingEnd ℂ) (v j)) := by ring
          _ = ((Complex.normSq c : ℝ) : ℂ) * (v i * (starRingEnd ℂ) (v j)) := by rw [h]
          _ = ((Complex.normSq c : ℝ) : ℂ) * (v i * star (v j)) := by
            simp only [Complex.star_def]
      have hr : ((Complex.normSq c : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Complex.normSq_pos.mpr hc)
      have hcomplex : ∀ i j : Fin (n + 1),
          (((c • v) i) * star ((c • v) j) /
            (((∑ k : Fin (n + 1), Complex.normSq ((c • v) k) : ℝ) : ℂ))) =
          ((v i) * star (v j) /
            (((∑ k : Fin (n + 1), Complex.normSq (v k) : ℝ) : ℂ))) := by
        intro i j
        rw [hNum i j, hDc, Complex.ofReal_mul]
        exact mul_div_mul_left _ _ hr
      split_ifs with h
      · rw [hcomplex q.1 q.2.1]
      · rw [hcomplex q.1 q.2.1]
    have hHerm2 : ∀ (v : AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace n)
        (hv : v ≠ 0) (q : Fin (n + 1) × Fin (n + 1) × Bool),
        hermitianProjectiveEmbedding n
            (AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint v hv) q =
          (if q.2.2 then (v q.1 * star (v q.2.1) /
            (((∑ k : Fin (n + 1), Complex.normSq (v k) : ℝ) : ℂ))).im
          else (v q.1 * star (v q.2.1) /
            (((∑ k : Fin (n + 1), Complex.normSq (v k) : ℝ) : ℂ))).re) := by
      intro v hv q
      rw [hHerm (AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint v hv) q]
      dsimp only
      set w' := Function.surjInv
        (AlgebraicGeometry.ComplexProjectiveSpace.surjective_vectorToComplexPoint (n := n))
        (AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint v hv) with hw'def
      have hw' : AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint w'.1 w'.2 =
          AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint v hv :=
        Function.surjInv_eq
          (f := fun v : {v : AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace n //
            v ≠ 0} => AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint v.1 v.2) _ _
      have hmk : Projectivization.mk ℂ w'.1 w'.2 = Projectivization.mk ℂ v hv :=
        projectivization_injective n (by
          rw [AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint_mk,
            AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint_mk, hw'])
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ w'.1 v w'.2 hv).mp hmk
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp at hc
        exact w'.2 hc.symm
      have hsc := hScale c hc0 v q
      rw [hc] at hsc
      exact hsc
    have hEq : Set.range
        (fun (x : AlgebraicGeometry.Point ℂ W)
          (i : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool))) =>
          hermitianProjectiveEmbedding n (Point.map j x)
            ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) i)) =
        (fun (W' : Fin (Fintype.card (Fin (n + 1) × Fin (n + 1) × Bool)) ⊕ (Fin (n + 1) × Bool) → ℝ) =>
          W' ∘ Sum.inl) '' S := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨w, hw⟩ := AlgebraicGeometry.ComplexProjectiveSpace.surjective_vectorToComplexPoint
          (Point.map j x)
        refine ⟨Sum.elim (fun i => hermitianProjectiveEmbedding n (Point.map j x)
          ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) i))
          (fun t => if t.2 then (w.1 t.1).im else (w.1 t.1).re), ?_, ?_⟩
        · rw [hSdef]
          refine ⟨?_, ?_, ?_⟩
          · rw [hDevalW]
            exact ne_of_gt (hDpos w.1 w.2)
          · intro idx
            rw [hPeqval]
            set q := ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx) with hqdef
            have hDv : (∑ k : Fin (n + 1), Complex.normSq (w.1 k)) ≠ 0 :=
              ne_of_gt (hDpos w.1 w.2)
            rw [hDevalW]
            simp
            have hHermIdx : hermitianProjectiveEmbedding n (Point.map j x) q =
                (if q.2.2 then (w.1 q.1 * star (w.1 q.2.1) /
                    (((∑ k : Fin (n + 1), Complex.normSq (w.1 k) : ℝ) : ℂ))).im
                else (w.1 q.1 * star (w.1 q.2.1) /
                    (((∑ k : Fin (n + 1), Complex.normSq (w.1 k) : ℝ) : ℂ))).re) := by
              rw [hqdef, ← hw]
              exact hHerm2 w.1 w.2 q
            rw [hHermIdx]
            split_ifs with h
            · have h1 := hDivim (w.1 q.1 * star (w.1 q.2.1)) _ hDv
              have h2 := hImProd (w.1 q.1) (w.1 q.2.1)
              rw [h2] at h1
              exact sub_eq_zero.mpr h1
            · have h1 := hDivre (w.1 q.1 * star (w.1 q.2.1)) _ hDv
              have h2 := hReProd (w.1 q.1) (w.1 q.2.1)
              rw [h2] at h1
              exact sub_eq_zero.mpr h1
          · intro f hf
            have hEvalW : ∀ Q : MvPolynomial (Fin (n + 1) × Bool) ℝ,
                MvPolynomial.eval (Sum.elim (fun i => hermitianProjectiveEmbedding n
                    (Point.map j x) ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) i))
                    (fun t => if t.2 then (w.1 t.1).im else (w.1 t.1).re))
                  (MvPolynomial.rename Sum.inr Q) =
                  MvPolynomial.eval (fun t : Fin (n + 1) × Bool =>
                    if t.2 then (w.1 t.1).im else (w.1 t.1).re) Q := by
              intro Q
              rw [MvPolynomial.eval_rename]
              congr 1
            have hmem : AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint w.1 w.2 ∈
                Set.range (Point.map j) := ⟨x, hw.symm⟩
            have hEvalRe : MvPolynomial.eval w.1 f = 0 :=
              (h_iff w.1 w.2).mpr hmem f hf
            constructor
            · rw [hEvalW, (hQ01 f).1 (fun k => (w.1 k).re) (fun k => (w.1 k).im)]
              have hfun : (fun k => ((w.1 k).re : ℂ) + ((w.1 k).im : ℂ) * Complex.I) = w.1 :=
                funext fun k => Complex.re_add_im _
              rw [hfun]
              rw [hEvalRe]
              simp
            · rw [hEvalW, (hQ01 f).2 (fun k => (w.1 k).re) (fun k => (w.1 k).im)]
              have hfun : (fun k => ((w.1 k).re : ℂ) + ((w.1 k).im : ℂ) * Complex.I) = w.1 :=
                funext fun k => Complex.re_add_im _
              rw [hfun]
              rw [hEvalRe]
              simp
        · funext i
          simp
      · rintro ⟨W', hW', rfl⟩
        rw [hSdef] at hW'
        obtain ⟨hD, hEqs, hFs⟩ := hW'
        set v : Fin (n + 1) → ℂ := fun k =>
          ((W' (Sum.inr (k, false)) : ℝ) : ℂ) + ((W' (Sum.inr (k, true)) : ℝ) : ℂ) * Complex.I with hvdef
        have hre : ∀ k, (v k).re = W' (Sum.inr (k, false)) := fun k => by simp [hvdef]
        have him : ∀ k, (v k).im = W' (Sum.inr (k, true)) := fun k => by simp [hvdef]
        have hDeq : MvPolynomial.eval W' Dpoly = ∑ k, Complex.normSq (v k) := by
          rw [hDeval]
          apply Finset.sum_congr rfl
          intro k _
          rw [Complex.normSq_apply, hre, him]
          ring
        have hv : v ≠ 0 := fun hv0 => hD (by rw [hDeq, hv0]; simp)
        have hz : W' ∘ Sum.inr = (fun t : Fin (n + 1) × Bool => if t.2 then
            W' (Sum.inr (t.1, true)) else W' (Sum.inr (t.1, false))) := by
          funext t
          obtain ⟨k, hb⟩ := t
          cases hb <;> simp
        have hZ : ∀ Q : MvPolynomial (Fin (n + 1) × Bool) ℝ,
            MvPolynomial.eval W' (MvPolynomial.rename Sum.inr Q) =
              MvPolynomial.eval (fun t : Fin (n + 1) × Bool => if t.2 then
                W' (Sum.inr (t.1, true)) else W' (Sum.inr (t.1, false))) Q := by
          intro Q
          rw [MvPolynomial.eval_rename, hz]
        have hEvalV : ∀ f ∈ s, MvPolynomial.eval v f = 0 := by
          intro f hf
          obtain ⟨h0, h1⟩ := hFs f hf
          have hRe0 : (MvPolynomial.eval v f).re = 0 := by
            show (MvPolynomial.eval (fun k => ((W' (Sum.inr (k, false)) : ℝ) : ℂ) +
              ((W' (Sum.inr (k, true)) : ℝ) : ℂ) * Complex.I) f).re = 0
            rw [← (hQ01 f).1 (fun k => W' (Sum.inr (k, false)))
              (fun k => W' (Sum.inr (k, true))), ← hZ]
            exact h0
          have hIm0 : (MvPolynomial.eval v f).im = 0 := by
            show (MvPolynomial.eval (fun k => ((W' (Sum.inr (k, false)) : ℝ) : ℂ) +
              ((W' (Sum.inr (k, true)) : ℝ) : ℂ) * Complex.I) f).im = 0
            rw [← (hQ01 f).2 (fun k => W' (Sum.inr (k, false)))
              (fun k => W' (Sum.inr (k, true))), ← hZ]
            exact h1
          exact Complex.ext (by simpa using hRe0) (by simpa using hIm0)
        obtain ⟨x, hx⟩ := (h_iff v hv).mp hEvalV
        refine ⟨x, ?_⟩
        funext idx
        set q := ((Fintype.equivFin (Fin (n + 1) × Fin (n + 1) × Bool) |>.symm) idx) with hqdef
        have hDv : (∑ k : Fin (n + 1), Complex.normSq (v k)) ≠ 0 :=
          ne_of_gt (hDpos v hv)
        have hPeq : MvPolynomial.eval W' (Peq idx) = 0 := hEqs idx
        rw [hPeqval, hDeq] at hPeq
        rw [← hqdef] at hPeq
        have hHermIdx : hermitianProjectiveEmbedding n (Point.map j x) q =
            (if q.2.2 then (v q.1 * star (v q.2.1) /
                (((∑ k : Fin (n + 1), Complex.normSq (v k) : ℝ) : ℂ))).im
            else (v q.1 * star (v q.2.1) /
                (((∑ k : Fin (n + 1), Complex.normSq (v k) : ℝ) : ℂ))).re) := by
          rw [hqdef, hx]
          exact hHerm2 v hv q
        have hGoal : hermitianProjectiveEmbedding n (Point.map j x) q =
            W' (Sum.inl idx) := by
          rw [hHermIdx]
          split_ifs with h
          · have h1 := hDivim (v q.1 * star (v q.2.1)) _ hDv
            have h2 := hImProd (v q.1) (v q.2.1)
            rw [h2] at h1
            rw [if_pos h] at hPeq
            simp only [← hre, ← him] at hPeq
            have h := sub_eq_zero.mp hPeq
            rw [← h1] at h
            exact (mul_right_cancel₀ hDv h).symm
          · have h1 := hDivre (v q.1 * star (v q.2.1)) _ hDv
            have h2 := hReProd (v q.1) (v q.2.1)
            rw [h2] at h1
            rw [if_neg h] at hPeq
            simp only [← hre, ← him] at hPeq
            have h := sub_eq_zero.mp hPeq
            rw [← h1] at h
            exact (mul_right_cancel₀ hDv h).symm
        exact hGoal
    rw [hEq]
    let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ := FirstOrder.Language.orderStructure ℝ
    exact (hSemialgLift.definable.image_comp Sum.inl).isSemialgebraic
  rw [hB]
  exact hMain

end HodgeAtoms
