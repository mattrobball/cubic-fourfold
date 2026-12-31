module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hypersurface.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

public section

open CategoryTheory AlgebraicGeometry MvPolynomial Projectivization TauCeti

namespace HodgeAtoms

/-- The smooth projective hypersurface in `P^5(C)` associated with a smooth cubic fourfold. -/
noncomputable def cubicSmoothHypersurface
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    SymplecticGeometry.SmoothProjectiveHypersurface 4 3 := by
  have hhom' : F.IsHomogeneous 3 := (mem_homogeneousSubmodule 3 F).mp hhom
  have hjac : ∀ L ∈ complexProjectiveZeroLocus (fun _ : Unit ↦ F),
      ∃ i, eval L.rep (pderiv i F) ≠ 0 := by
    intro L hL
    have hFv : eval L.rep F = 0 :=
      ((mem_complexProjectiveZeroLocus_iff_eval_rep
        (p := fun _ : Unit ↦ F) (d := fun _ => 3) (fun _ => hhom') L).mp hL) ()
    obtain ⟨b, hvb, e, i, hi⟩ :=
      _root_.«def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian»
        F hF hhom hsmooth L.rep L.rep_ne_zero hFv
    let a : Fin 5 → ℂ := fun k => L.rep (e k).1 / L.rep b
    let g : Fin 6 → MvPolynomial (Fin 5) ℂ :=
      fun k => if hk : k = b then C 1 else X (e.symm ⟨k, hk⟩)
    let w : Fin 6 → ℂ := fun k => if hk : k = b then 1 else a (e.symm ⟨k, hk⟩)
    let idx : Fin 6 := (e i).1
    have hidx_ne : idx ≠ b := (e i).property
    have hwg (k : Fin 6) : eval a (g k) = w k := by
      by_cases hk : k = b
      · rw [hk]
        have hg1 : g b = C 1 := by simp [g]
        simp [w, hg1]
      · have hgk : g k = X (e.symm ⟨k, hk⟩) := by simp [g, hk]
        simp [w, hk, hgk]
    have hcomp (p : MvPolynomial (Fin 6) ℂ) :
        eval a (eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g p) = eval w p := by
      rw [coe_eval₂Hom, eval_eval₂]
      have hid : (eval a).comp (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) = RingHom.id ℂ := by
        ext r
        simp [algebraMap_eq]
      have hfun : (fun s => eval a (g s)) = w := funext hwg
      rw [hid, hfun, eval₂_id]
    have hdg (q : Fin 6) :
        eval a (pderiv i (g q)) = eval w (pderiv idx (X q)) := by
      by_cases hq : q = b
      · rw [hq]
        have hg1 : g b = C 1 := by simp [g]
        rw [hg1, pderiv_C, pderiv_X_of_ne hidx_ne.symm]
        simp
      · have hgq : g q = X (e.symm ⟨q, hq⟩) := by simp [g, hq]
        rw [hgq]
        by_cases hiq : i = e.symm ⟨q, hq⟩
        · have hqidx : idx = q := by
            have heq : e i = ⟨q, hq⟩ := by
              rw [hiq]
              exact e.apply_symm_apply ⟨q, hq⟩
            exact congrArg Subtype.val heq
          rw [hiq, pderiv_X_self, hqidx, pderiv_X_self]
          simp
        · have hqidx : idx ≠ q := by
            intro hidx
            have heq : e i = ⟨q, hq⟩ := Subtype.ext hidx
            have : i = e.symm ⟨q, hq⟩ := by
              simpa [Equiv.symm_apply_apply] using congrArg e.symm heq
            exact hiq this
          rw [pderiv_X_of_ne (Ne.symm hiq), pderiv_X_of_ne (Ne.symm hqidx)]
          simp
    have hchain (p : MvPolynomial (Fin 6) ℂ) :
        eval a (pderiv i (eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g p)) =
          eval w (pderiv idx p) := by
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p q hp =>
        have hmul :
            eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g (p * X q) =
              eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g p * g q := by
          simp
        rw [hmul, pderiv_mul, eval_add, eval_mul, eval_mul, hp, hwg q, hcomp p, hdg q]
        conv_rhs => rw [pderiv_mul, eval_add, eval_mul, eval_mul, eval_X]
    have hnz : eval w (pderiv idx F) ≠ 0 := by
      rw [← hchain F]
      simpa [a, g] using hi
    have hwv : w = (L.rep b)⁻¹ • L.rep := by
      funext k
      by_cases hk : k = b
      · rw [hk]
        simp [w, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hvb]
      · simp only [w, dite_eq_right hk, a, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
          div_eq_mul_inv, mul_comm]
    refine ⟨idx, ?_⟩
    intro hzero
    apply hnz
    rw [hwv, (hhom'.pderiv (i := idx)).eval_smul ((L.rep b)⁻¹) L.rep, hzero]
    simp
  exact
    { poly := F
      isHomogeneous := hhom'
      smooth := hjac }

/-- The carrier of `cubicSmoothHypersurface` is the projective zero locus of `F`. -/
theorem cubicSmoothHypersurface_carrier
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    (cubicSmoothHypersurface F hF hhom hsmooth).carrier =
      TauCeti.complexProjectiveZeroLocus (fun _ : Unit => F) := by
  rw [SymplecticGeometry.SmoothProjectiveHypersurface.carrier_def]
  have hpoly : (cubicSmoothHypersurface F hF hhom hsmooth).poly = F := rfl
  rw [hpoly]

end HodgeAtoms
