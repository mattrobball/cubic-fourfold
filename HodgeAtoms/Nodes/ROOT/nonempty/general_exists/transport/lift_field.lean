module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.opens_section
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Projectivization.MFDeriv

public section

open MvPolynomial TauCeti Projectivization
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

namespace HodgeAtoms

variable {J : Type*} [Fintype J] {n d : ℕ}

/-- The image in the tangent space of projective space of the vector `-(G x) N (x)`, where `N` is
the dual vector of `F`, does not change when `x` is multiplied by a scalar. -/
theorem mfderivMk_smul_dualVector {F G : MvPolynomial (Fin (n + 1)) ℂ}
    (hF : F.IsHomogeneous (d + 1)) (hG : G.IsHomogeneous (d + 1)) {x y : Fin (n + 1) → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : mk ℂ x hx = mk ℂ y hy) :
    mfderivMk x (-(eval x G) • dualVector F x) = mfderivMk y (-(eval y G) • dualVector F y) := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ x y hx hy).mp hxy
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hx (by rw [← hc, zero_smul])
  have h : -(eval x G) • dualVector F x = c • (-(eval y G) • dualVector F y) := by
    rw [← hc, hG.eval_smul, dualVector_smul hF hc0, smul_smul, smul_smul]
    congr 1
    field_simp
    ring
  rw [h, ← hc, mfderivMk_smul_smul hy hc0]

/-- **The field of lifts.** Let `P j` be finitely many homogeneous polynomials of the same degree
`d + 1` in `n + 1` variables, put `F a = ∑ a j • P j`, and let `χ` be a smooth function of the
coefficients that vanishes near every `a` for which the gradient of `F a` has a zero other than the
origin. There are real linear maps `A (a, p)` from the space of coefficients to the tangent space of
projective space at `p`, smooth in `(a, p)`, such that `A (a, [x]) v` is `χ a` times the image of the
vector `-(F v x) N (x)`, where `N` is the dual vector of `F a`. -/
@[blueprint "nl_lift_field"]
theorem exists_lift_field (P : J → MvPolynomial (Fin (n + 1)) ℂ)
    (hP : ∀ j, (P j).IsHomogeneous (d + 1)) (χ : (J → ℂ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ a ∈ tsupport χ, ∀ x : Fin (n + 1) → ℂ, x ≠ 0 →
      ∃ i, eval x (pderiv i (∑ j, a j • P j)) ≠ 0) :
    ∃ A : (q : (J → ℂ) × ℙ ℂ (Fin (n + 1) → ℂ)) →
        (J → ℂ) →ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) q.2,
      (∀ v : J → ℂ, ContMDiff (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ).tangent ∞
        (fun q : (J → ℂ) × ℙ ℂ (Fin (n + 1) → ℂ) =>
          (⟨q.2, A q v⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))))) ∧
      ∀ (a v : J → ℂ) (x : puncturedSpace (Fin (n + 1) → ℂ)),
        A (a, mkNonzero ℂ n x) v =
          mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) x
            (χ a • -(eval (x : Fin (n + 1) → ℂ) (∑ j, v j • P j)) •
              dualVector (∑ j, a j • P j) (x : Fin (n + 1) → ℂ)) := by
  have hhom (a : J → ℂ) : (∑ j, a j • P j).IsHomogeneous (d + 1) :=
    IsHomogeneous.sum _ _ _ fun j _ => by
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin (n + 1)) (a j)).mul (hP j)
  -- the vector field upstairs
  let w (v : J → ℂ) (q : (J → ℂ) × (Fin (n + 1) → ℂ)) : Fin (n + 1) → ℂ :=
    χ q.1 • -(eval q.2 (∑ j, v j • P j)) • dualVector (∑ j, q.1 j • P j) q.2
  have hreal {m : ℕ} (c : ℝ) (z : Fin m → ℂ) : (c : ℂ) • z = c • z := by
    funext i
    simp
  have hadd (v v' : J → ℂ) (q : (J → ℂ) × (Fin (n + 1) → ℂ)) :
      w (v + v') q = w v q + w v' q := by
    simp only [w, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, neg_add, smul_add]
  have hsmul (c : ℝ) (v : J → ℂ) (q : (J → ℂ) × (Fin (n + 1) → ℂ)) :
      w (c • v) q = (c : ℂ) • w v q := by
    funext i
    simp only [w, map_sum, smul_eval, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  choose r hr using surjective_mkNonzero ℂ n
  let A (q : (J → ℂ) × ℙ ℂ (Fin (n + 1) → ℂ)) :
      (J → ℂ) →ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) q.2 :=
    { toFun := fun v => mfderivMk (r q.2 : Fin (n + 1) → ℂ) (w v (q.1, (r q.2 : Fin (n + 1) → ℂ)))
      map_add' := fun v v' => (congrArg (mfderivMk (r q.2 : Fin (n + 1) → ℂ))
        (hadd v v' _)).trans (map_add _ _ _)
      map_smul' := fun c v => ((congrArg (mfderivMk (r q.2 : Fin (n + 1) → ℂ))
        (hsmul c v _)).trans (map_smul _ _ _)).trans (hreal c _) }
  have hval (a v : J → ℂ) (x : puncturedSpace (Fin (n + 1) → ℂ)) :
      A (a, mkNonzero ℂ n x) v = mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (mkNonzero ℂ n) x (w v (a, (x : Fin (n + 1) → ℂ))) := by
    have hx := mem_puncturedSpace.1 x.2
    have hy := mem_puncturedSpace.1 (r (mkNonzero ℂ n x)).2
    have h := mfderivMk_smul_dualVector (hhom a) (hhom v) hy hx (by
      rw [← mkNonzero_apply, ← mkNonzero_apply]
      exact hr (mkNonzero ℂ n x))
    refine Eq.trans ?_ (mfderiv_mkNonzero_apply x _).symm
    change mfderivMk (r (mkNonzero ℂ n x) : Fin (n + 1) → ℂ)
      (w v (a, (r (mkNonzero ℂ n x) : Fin (n + 1) → ℂ))) = _
    simp only [w]
    rw [← hreal, ← hreal]
    refine (map_smul _ _ _).trans (Eq.trans ?_ (map_smul _ _ _).symm)
    rw [h]
  refine ⟨A, fun v => ?_, hval⟩
  -- smoothness upstairs
  have hwsmooth (q : (J → ℂ) × (Fin (n + 1) → ℂ)) (hq : q.2 ≠ 0) : ContDiffAt ℝ ∞ (w v) q := by
    by_cases ha : q.1 ∈ tsupport χ
    · have h1 : ContDiffAt ℝ ∞ (fun q : (J → ℂ) × (Fin (n + 1) → ℂ) => χ q.1) q :=
        hχ.contDiffAt.comp q contDiffAt_fst
      have h2 : ContDiffAt ℝ ∞ (fun q : (J → ℂ) × (Fin (n + 1) → ℂ) =>
          -(eval q.2 (∑ j, v j • P j))) q :=
        ((contDiff_eval_real (∑ j, v j • P j)).contDiffAt.comp q contDiffAt_snd).neg
      have h3 := contDiffAt_dualVector_param (m := ∞) (fun a : J → ℂ => ∑ j, a j • P j) q
        (fun i => (contDiff_eval_pderiv_sum P i).contDiffAt) (hs q.1 ha q.2 hq)
      exact h1.smul (h2.smul h3)
    · have h0 : χ =ᶠ[𝓝 q.1] 0 := notMem_tsupport_iff_eventuallyEq.mp ha
      have h1 : w v =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [continuousAt_fst.eventually h0] with q' hq'
        change χ q'.1 • _ = (0 : Fin (n + 1) → ℂ)
        rw [show χ q'.1 = 0 from hq', zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hup : ContMDiff (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (n + 1) → ℂ)) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞
      (fun q : (J → ℂ) × puncturedSpace (Fin (n + 1) → ℂ) =>
        w v (q.1, (q.2 : Fin (n + 1) → ℂ))) := by
    intro q
    have h := (hwsmooth (q.1, (q.2 : Fin (n + 1) → ℂ)) (mem_puncturedSpace.1 q.2.2)).contMDiffAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h.comp q (contMDiffAt_fst.prodMk (contMDiff_subtypeVal.contMDiffAt.comp q contMDiffAt_snd))
  have hsec := contMDiff_tangentBundle_opens_mk (n := ∞)
    (g := fun q : (J → ℂ) × puncturedSpace (Fin (n + 1) → ℂ) => q.2)
    (contMDiff_subtypeVal.comp contMDiff_snd) hup
  have hcomp := ((contMDiff_mkNonzero ℂ n ∞).contMDiff_tangentMap (m := ∞) (by simp)).comp hsec
  have hsub : Manifold.IsSubmersion (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (n + 1) → ℂ))
      (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) ∞
      (Prod.map (id : (J → ℂ) → (J → ℂ)) (mkNonzero ℂ n)) := by
    refine Manifold.IsSubmersion.prodMap ?_ (isSubmersion_mkNonzero ℂ n)
    exact Manifold.IsSubmersion.id
  refine (hsub.contMDiff_comp_iff
    (Function.surjective_id.prodMap (surjective_mkNonzero ℂ n)) le_rfl).mp ?_
  convert hcomp using 1
  funext q
  exact congrArg (Bundle.TotalSpace.mk (mkNonzero ℂ n q.2)) (hval q.1 v q.2)

end HodgeAtoms
