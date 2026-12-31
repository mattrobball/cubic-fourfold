module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.zero_set
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

public section

open MvPolynomial TauCeti Projectivization AlgebraicGeometry
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

/-- The sum of the squares of the norms of the coordinates of a nonzero vector is not zero. -/
theorem sum_norm_sq_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : z ≠ 0) : (∑ j, ‖z j‖ ^ 2 : ℝ) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
  exact (Finset.sum_pos' (f := fun j => ‖z j‖ ^ 2) (fun _ _ => sq_nonneg _)
    ⟨j, Finset.mem_univ j, pow_pos (norm_pos_iff.2 hj) 2⟩).ne'

/-- The third power of `conj (z i) / |z| ^ 2` is a smooth function of a nonzero vector `z`. -/
theorem contDiffAt_star_mul_inv_norm_sq {n : ℕ} (i : Fin n) {z : Fin n → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Fin n → ℂ =>
      (star (y i) * ((∑ j, ‖y j‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ 3) z := by
  have hsum : ContDiff ℝ ∞ (fun y : Fin n → ℂ => (∑ j, ‖y j‖ ^ 2 : ℝ)) :=
    ContDiff.sum fun j _ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).contDiff.norm_sq ℝ
  have hstar : ContDiff ℝ ∞ (fun y : Fin n → ℂ => star (y i)) :=
    Complex.conjCLE.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).contDiff
  exact (hstar.contDiffAt.mul ((Complex.ofRealCLM.contDiff.comp hsum).contDiffAt.inv
    (Complex.ofReal_ne_zero.2 (sum_norm_sq_ne_zero hz)))).pow 3

/-- For a homogeneous cubic polynomial `F` and an index `i` there is a smooth function on projective
space which at the point `[z]` is `F z` times the third power of `conj (z i) / |z| ^ 2`. -/
theorem exists_smooth_section_of_cubic {n : ℕ} {F : MvPolynomial (Fin (n + 1)) ℂ}
    (hF : F.IsHomogeneous 3) (i : Fin (n + 1)) :
    ∃ g : ℙ ℂ (Fin (n + 1) → ℂ) → ℂ, ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ g ∧
      ∀ z : puncturedSpace (Fin (n + 1) → ℂ), g (mkNonzero ℂ n z) =
        eval (z : Fin (n + 1) → ℂ) F *
          (star ((z : Fin (n + 1) → ℂ) i) * ((∑ j, ‖(z : Fin (n + 1) → ℂ) j‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ 3 := by
  let G : (Fin (n + 1) → ℂ) → ℂ := fun z =>
    eval z F * (star (z i) * ((∑ j, ‖z j‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ 3
  have hG : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : puncturedSpace (Fin (n + 1) → ℂ) => G z) := by
    intro z
    have hz : (z : Fin (n + 1) → ℂ) ≠ 0 := mem_puncturedSpace.1 z.2
    have h : ContDiffAt ℝ ∞ G z :=
      (contDiff_eval_real F).contDiffAt.mul (contDiffAt_star_mul_inv_norm_sq i hz)
    exact ContMDiffAt.comp z h.contMDiffAt (contMDiff_subtypeVal z)
  have hfac : Function.FactorsThrough
      (fun z : puncturedSpace (Fin (n + 1) → ℂ) => G z) (mkNonzero ℂ n) := by
    intro z w hzw
    rw [mkNonzero_apply, mkNonzero_apply] at hzw
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℂ _ _ _ _).mp hzw
    have hc' : (z : Fin (n + 1) → ℂ) = (c : ℂ) • (w : Fin (n + 1) → ℂ) := hc.symm
    have hcn : ((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 c.ne_zero))
    have hs : (∑ j, ‖((c : ℂ) • (w : Fin (n + 1) → ℂ)) j‖ ^ 2 : ℝ) =
        ‖(c : ℂ)‖ ^ 2 * ∑ j, ‖(w : Fin (n + 1) → ℂ) j‖ ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
    have hcc : (c : ℂ) * star (c : ℂ) = ((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change G z = G w
    simp only [G]
    rw [hc', hF.eval_smul, hs, Pi.smul_apply, smul_eq_mul, star_mul', Complex.ofReal_mul, mul_inv,
      mul_right_comm, ← mul_pow, mul_comm (eval _ _), ← hcc]
    rw [← hcc] at hcn
    congr 2
    field_simp
  obtain ⟨g, ⟨hg, hgf⟩, -⟩ := (isSubmersion_mkNonzero ℂ n).existsUnique_contMDiff_comp_eq
    (surjective_mkNonzero ℂ n) le_rfl hG hfac
  exact ⟨g, hg, fun z => congrFun hgf z⟩

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The value of the equation at homogeneous coordinates of a point of the fourfold is zero. -/
theorem eval_form_eq_zero (p : F.Points) (x : puncturedSpace (Fin (5 + 1) → ℂ))
    (hx : mkNonzero ℂ 5 x = F.toProjective p) : eval (x : Fin (5 + 1) → ℂ) F.form = 0 := by
  have h : F.toProjective p ∈ Set.range F.toProjective := ⟨p, rfl⟩
  rw [F.range_toProjective, ← hx, mkNonzero_apply] at h
  exact (complexProjectiveZeroLocus_mk_iff (d := fun _ => 3) (fun _ => F.mem_homogeneous) _ _).1 h 0

/-- **Tangent vectors of the fourfold.** Let `x` be homogeneous coordinates of a point `p` of a smooth
cubic fourfold with equation `F` and let `v` be a vector whose image in the tangent space of projective
space is the image of a tangent vector of the fourfold at `p`. Then the derivative of `F` at `x` in the
direction `v` is zero. -/
@[blueprint "nl_tangent_vector_cubic"]
theorem sum_pderiv_eq_zero_of_tangent (p : F.Points) (x : puncturedSpace (Fin (5 + 1) → ℂ))
    (hx : mkNonzero ℂ 5 x = F.toProjective p) (u : Fin 4 → ℂ) (v : Fin (5 + 1) → ℂ)
    (h : mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) x v =
      mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p u) :
    ∑ i, eval (x : Fin (5 + 1) → ℂ) (pderiv i F.form) * v i = 0 := by
  have hx0 : (x : Fin (5 + 1) → ℂ) ≠ 0 := mem_puncturedSpace.1 x.2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
  obtain ⟨g, hg, hgx⟩ := exists_smooth_section_of_cubic (n := 5) (F := F.form) F.mem_homogeneous i
  let K : (Fin (5 + 1) → ℂ) → ℂ := fun z => (star (z i) * ((∑ j, ‖z j‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ 3
  have hK0 : K x ≠ 0 :=
    pow_ne_zero 3 (mul_ne_zero (star_ne_zero.2 hi) (inv_ne_zero (Complex.ofReal_ne_zero.2
      (sum_norm_sq_ne_zero hx0))))
  have hKd : DifferentiableAt ℝ K x :=
    (contDiffAt_star_mul_inv_norm_sq i hx0).differentiableAt (by simp)
  -- the function vanishes along the fourfold
  have hzero : g ∘ F.toProjective = fun _ => 0 := by
    funext q
    obtain ⟨y, hy⟩ := surjective_mkNonzero ℂ 5 (F.toProjective q)
    rw [Function.comp_apply, ← hy, hgx, F.eval_form_eq_zero q y hy, zero_mul]
  have hgd (q : ℙ ℂ (Fin (5 + 1) → ℂ)) : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℂ) 𝓘(ℝ, ℂ) g q :=
    (hg q).mdifferentiableAt (by simp)
  have h1 : (mfderiv 𝓘(ℝ, Fin 5 → ℂ) 𝓘(ℝ, ℂ) g (F.toProjective p) : (Fin 5 → ℂ) →L[ℝ] ℂ)
      (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p u) = 0 := by
    have hc := mfderiv_comp p (hgd (F.toProjective p))
      ((F.contMDiff_toProjective p).mdifferentiableAt (by simp))
    rw [hzero, mfderiv_const] at hc
    exact (congrArg (fun L : (Fin 4 → ℂ) →L[ℝ] ℂ => L u) hc).symm
  have h2 : (mfderiv 𝓘(ℝ, Fin 5 → ℂ) 𝓘(ℝ, ℂ) g (mkNonzero ℂ 5 x) : (Fin 5 → ℂ) →L[ℝ] ℂ)
      (mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) x v) = 0 := by
    refine (congrArg (mfderiv 𝓘(ℝ, Fin 5 → ℂ) 𝓘(ℝ, ℂ) g (mkNonzero ℂ 5 x) :
      (Fin 5 → ℂ) →L[ℝ] ℂ) h).trans (Eq.trans ?_ h1)
    exact congrArg (fun q => (mfderiv 𝓘(ℝ, Fin 5 → ℂ) 𝓘(ℝ, ℂ) g q : (Fin 5 → ℂ) →L[ℝ] ℂ)
      (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p u)) hx
  let G : (Fin (5 + 1) → ℂ) → ℂ := fun z => eval z F.form * K z
  have hGd : DifferentiableAt ℝ G x :=
    ((contDiff_eval_real (m := ∞) F.form).differentiable (by simp) _).mul hKd
  have h3 : fderiv ℝ G x v = 0 := by
    have hc := mfderiv_comp x (hgd (mkNonzero ℂ 5 x))
      ((contMDiff_mkNonzero ℂ 5 ∞ x).mdifferentiableAt (by simp))
    have hGv : g ∘ mkNonzero ℂ 5 =
        G ∘ (Subtype.val : puncturedSpace (Fin (5 + 1) → ℂ) → Fin (5 + 1) → ℂ) := funext hgx
    have hc' := mfderiv_comp x (I' := 𝓘(ℝ, Fin (5 + 1) → ℂ)) hGd.mdifferentiableAt
      ((contMDiff_subtypeVal (n := ∞) x).mdifferentiableAt (by simp))
    rw [hGv] at hc
    have e := (congrArg (fun L : (Fin (5 + 1) → ℂ) →L[ℝ] ℂ => L v) (hc'.symm.trans hc)).trans h2
    refine (congrArg (fun L : (Fin (5 + 1) → ℂ) →L[ℝ] ℂ => L v)
      hGd.hasFDerivAt.hasMFDerivAt.mfderiv).symm.trans (Eq.trans ?_ e)
    exact (congrArg (mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, ℂ) G x : (Fin (5 + 1) → ℂ) →L[ℝ] ℂ)
      (TauCeti.Manifold.mfderiv_subtype_val_apply x v)).symm
  have hγ : HasDerivAt (fun t : ℝ => (x : Fin (5 + 1) → ℂ) + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x : Fin (5 + 1) → ℂ)
  have hγ0 : (x : Fin (5 + 1) → ℂ) + (0 : ℝ) • v = x := by simp
  have hE := hasDerivAt_eval_curve F.form hγ
  have hKγ : HasDerivAt (fun t : ℝ => K ((x : Fin (5 + 1) → ℂ) + t • v)) (fderiv ℝ K x v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hKd.hasFDerivAt hγ hγ0.symm
  have hGγ : HasDerivAt (fun t : ℝ => G ((x : Fin (5 + 1) → ℂ) + t • v)) (fderiv ℝ G x v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hGd.hasFDerivAt hγ hγ0.symm
  have hu := hGγ.unique (hE.mul hKγ)
  rw [h3, hγ0, F.eval_form_eq_zero p x hx, zero_mul, add_zero] at hu
  exact (mul_eq_zero.1 hu.symm).resolve_right hK0

end SmoothCubicEquation

end HodgeAtoms
