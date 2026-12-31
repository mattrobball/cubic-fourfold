module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.affine_hypersurface_jacobian
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Smooth.Locus

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart
public section

open MvPolynomial

/-! The two chart facts below isolate the standard Proj chart calculation and the restriction of
the smooth structure morphism to that chart.  The chart coordinates are indexed by the five
coordinates other than `j`, using an explicit equivalence with `Fin 5`. -/

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.chart_equation_at_point"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.chart_equation_at_point»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (v : Fin 6 → ℂ) (hFv : eval v F = 0)
    (j : Fin 6) (hvj : v j ≠ 0)
    (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) :
    let f : MvPolynomial (Fin 5) ℂ :=
      MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
        (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
          else MvPolynomial.X (e.symm ⟨k, hk⟩)) F
    let a : Fin 5 → ℂ := fun i => v (e i).1 / v j
    f ≠ 0 ∧ eval a f = 0 := by
  classical
  dsimp only
  constructor
  · -- If the chart polynomial vanished, F would vanish wherever x_j is nonzero.
    -- Apply the homogeneous evaluation theorem to X_j * F to choose a point
    -- where both x_j and F are nonzero.
    have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
    have hhomProd : (MvPolynomial.X j * F).IsHomogeneous 4 := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ j).mul hhomF
    have hex : ∃ r : Fin 6 → ℂ, eval r (MvPolynomial.X j * F) ≠ 0 := by
      by_contra hn
      push Not at hn
      have hz := MvPolynomial.IsHomogeneous.eq_zero_of_forall_eval_eq_zero hhomProd hn
      exact (mul_ne_zero (MvPolynomial.X_ne_zero j) hF) hz
    obtain ⟨r, hr⟩ := hex
    have hrj : r j ≠ 0 := by
      intro hj
      apply hr
      simp [eval_mul, hj]
    have hrF : eval r F ≠ 0 := by
      intro h
      apply hr
      simp [eval_mul, h]
    let b : Fin 5 → ℂ := fun i => r (e i).1 / r j
    let g : Fin 6 → MvPolynomial (Fin 5) ℂ := fun k =>
      if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)
    have heval (x : Fin 5 → ℂ) :
        eval x (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g F) =
          eval (fun k => if hk : k = j then 1 else x (e.symm ⟨k, hk⟩)) F := by
      change (MvPolynomial.eval₂Hom (RingHom.id ℂ) x)
        (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g F) = _
      have hc : (MvPolynomial.eval₂Hom (RingHom.id ℂ) x).comp
          (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) = RingHom.id ℂ := by
        ext z
        simp
      have hg : (fun k => MvPolynomial.eval₂Hom (RingHom.id ℂ) x (g k)) =
          fun k => if hk : k = j then 1 else x (e.symm ⟨k, hk⟩) := by
        funext k
        by_cases hk : k = j <;> simp [g, hk]
      change ((MvPolynomial.eval₂Hom (RingHom.id ℂ) x).comp
        (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g)) F = _
      rw [MvPolynomial.comp_eval₂Hom, hc, hg]
      rfl
    have hscale (c : ℂ) (x : Fin 6 → ℂ) :
        eval (fun k => c * x k) F = c ^ 3 * eval x F := by
      conv_lhs => rw [F.as_sum, map_sum]
      conv_rhs => rw [F.as_sum, map_sum]
      simp only [eval_monomial]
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

    let b0 : Fin 6 → ℂ := fun k => if hk : k = j then 1 else b (e.symm ⟨k, hk⟩)
    have hbval : eval b (MvPolynomial.eval₂Hom
        (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g F) = eval b0 F := by
      simpa [b0] using heval b
    have hrel : eval r F = (r j) ^ 3 * eval b0 F := by
      have hp : (fun k => r j * b0 k) = r := by
        funext k
        by_cases hk : k = j
        · subst k
          simp [b0]
        · simp [b0, hk, b, div_eq_mul_inv]
          field_simp [hrj]
      calc
        eval r F = eval (fun k => r j * b0 k) F :=
          congrArg (fun z : Fin 6 → ℂ => eval z F) hp.symm
        _ = (r j) ^ 3 * eval b0 F := hscale (r j) b0
    have hbne : eval b0 F ≠ 0 := by
      intro hz
      apply hrF
      rw [hrel, hz]
      simp
    by_contra hf
    have hzero : eval b (MvPolynomial.eval₂Hom
        (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g F) = 0 := by
      rw [hf]
      simp
    exact hbne (hbval ▸ hzero)
  · -- Homogeneity makes setting x_j to 1 equal to dividing F(v) by v_j^3.
    have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
    let b : Fin 5 → ℂ := fun i => v (e i).1 / v j
    let g : Fin 6 → MvPolynomial (Fin 5) ℂ := fun k =>
      if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)
    let b0 : Fin 6 → ℂ := fun k => if hk : k = j then 1 else b (e.symm ⟨k, hk⟩)
    have heval (x : Fin 5 → ℂ) :
        eval x (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g F) =
          eval (fun k => if hk : k = j then 1 else x (e.symm ⟨k, hk⟩)) F := by
      change (MvPolynomial.eval₂Hom (RingHom.id ℂ) x)
        (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g F) = _
      have hc : (MvPolynomial.eval₂Hom (RingHom.id ℂ) x).comp
          (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) = RingHom.id ℂ := by
        ext z
        simp
      have hg : (fun k => MvPolynomial.eval₂Hom (RingHom.id ℂ) x (g k)) =
          fun k => if hk : k = j then 1 else x (e.symm ⟨k, hk⟩) := by
        funext k
        by_cases hk : k = j <;> simp [g, hk]
      change ((MvPolynomial.eval₂Hom (RingHom.id ℂ) x).comp
        (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g)) F = _
      rw [MvPolynomial.comp_eval₂Hom, hc, hg]
      rfl
    have hscale (c : ℂ) (x : Fin 6 → ℂ) :
        eval (fun k => c * x k) F = c ^ 3 * eval x F := by
      conv_lhs => rw [F.as_sum, map_sum]
      conv_rhs => rw [F.as_sum, map_sum]
      simp only [eval_monomial]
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
    have hbval : eval b (MvPolynomial.eval₂Hom
        (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g F) = eval b0 F := by
      simpa [b0] using heval b
    have hp : (fun k => v j * b0 k) = v := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [b0]
      · simp [b0, hk, b, div_eq_mul_inv]
        field_simp [hvj]
    have hrel : eval v F = (v j) ^ 3 * eval b0 F := by
      calc
        eval v F = eval (fun k => v j * b0 k) F :=
          congrArg (fun z : Fin 6 → ℂ => eval z F) hp.symm
        _ = (v j) ^ 3 * eval b0 F := hscale (v j) b0
    rw [hbval]
    have hmul : (v j) ^ 3 * eval b0 F = 0 := by
      rw [← hrel, hFv]
    rcases mul_eq_zero.mp hmul with hpow | hvanish
    · exact False.elim ((pow_ne_zero 3 hvj) hpow)
    · exact hvanish


@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (v : Fin 6 → ℂ) (hv : v ≠ 0) (hFv : eval v F = 0) :
    ∃ (j : Fin 6) (_hvj : v j ≠ 0)
      (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) (i : Fin 5),
      eval (fun k => v (e k).1 / v j)
        (pderiv i (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
          (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
            else MvPolynomial.X (e.symm ⟨k, hk⟩)) F)) ≠ 0 := by
  classical
  have hjexists : ∃ j : Fin 6, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j, hvj⟩ := hjexists
  let e : Fin 5 ≃ {k : Fin 6 // k ≠ j} :=
    Equiv.ofBijective
      (fun k => ⟨j.succAbove k, Fin.succAbove_ne j k⟩)
      ⟨(fun a b hab => Fin.succAbove_right_injective (congrArg Subtype.val hab)),
        (fun k => by
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq k.property
          exact ⟨i, Subtype.ext hi⟩)⟩
  let f : MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
      (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
        else MvPolynomial.X (e.symm ⟨k, hk⟩)) F
  let a : Fin 5 → ℂ := fun i => v (e i).1 / v j
  have hchart :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.chart_equation_at_point»
      F hF hhom v hFv j hvj e
  change f ≠ 0 ∧ eval a f = 0 at hchart
  rcases hchart with ⟨hf, ha⟩
  have hsmooth :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart»
      F hF hhom hX v hFv j hvj e ha
  obtain ⟨i, hi⟩ :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.affine_hypersurface_jacobian»
      f hf a ha hsmooth
  exact ⟨j, hvj, e, i, hi⟩

end
