module

public meta import HodgeAtoms.Blueprint.Attr

public import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Tactic.Algebraize

public section

noncomputable section

open CategoryTheory SymmetricAlgebra HomogeneousLocalization
  AlgebraicGeometry AlgebraicGeometry.affineProjectiveBundle MvPolynomial

namespace HodgeAtoms.Stack

universe u

/-- The structure morphism `Proj(Sym_R M) ⟶ Spec R` is flat when `M` is a finite free `R`-module.
Each standard chart `(Sym M)_(ι bᵢ)` is the polynomial ring on the complementary basis vectors. -/
@[blueprint "HodgeAtoms.Stack.affineProjectiveBundle_isFlat_of_finiteFree"]
theorem affineProjectiveBundle_isFlat_of_finiteFree
    (R : Type u) (M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] :
    Flat (affineProjectiveBundle.π R M) := by
  classical
  let b := Module.Free.chooseBasis R M
  have toAway_flat (i₀ : Module.Free.ChooseBasisIndex R M) :
      (toAway (ι R M (b i₀))).Flat := by
    let e : SymmetricAlgebra R M := ι R M (b i₀)
    let A := Away (grading R M) e
    algebraize [toAway e]
    have hAlg : algebraMap R A = toAway e := RingHom.algebraMap_toAlgebra (toAway e)
    let κ := {j : Module.Free.ChooseBasisIndex R M // j ≠ i₀}
    let family : Module.Free.ChooseBasisIndex R M → MvPolynomial κ R := fun j =>
      if h : j = i₀ then 1 else X ⟨j, h⟩
    let g : M →ₗ[R] MvPolynomial κ R := b.constr R family
    have hg : ∀ (r : R) (x : M),
        g.toAddMonoidHom (r • x) =
          algebraMap R (MvPolynomial κ R) r * g.toAddMonoidHom x := by
      intro r x
      change g (r • x) = algebraMap R (MvPolynomial κ R) r * g x
      rw [LinearMap.map_smul, Algebra.smul_def]
    have h₀ : g.toAddMonoidHom (b i₀) = 1 := by
      change g (b i₀) = 1
      rw [b.constr_basis R family]
      simp [family]
    let φRing : A →+* MvPolynomial κ R :=
      awayLift e (b i₀) rfl (algebraMap R (MvPolynomial κ R)) g.toAddMonoidHom hg h₀
    let φ : A →ₐ[R] MvPolynomial κ R :=
      AlgHom.mk' φRing fun c x => by
        rw [Algebra.smul_def, map_mul, hAlg, awayLift_toAway e (b i₀) rfl
          (algebraMap R (MvPolynomial κ R)) g.toAddMonoidHom hg h₀ c, Algebra.smul_def]
    let ψ : MvPolynomial κ R →ₐ[R] A :=
      aeval fun j : κ => frac e (b i₀) rfl (b j.1)
    let fracL : M →ₗ[R] A :=
      { toFun := frac e (b i₀) rfl
        map_add' := fun x y => by
          rw [← dehom_ι e (b i₀) rfl x, ← dehom_ι e (b i₀) rfl y,
            ← dehom_ι e (b i₀) rfl (x + y), map_add (ι R M) x y,
            map_add (dehom e (b i₀) rfl)]
        map_smul' := fun r x => by
          rw [← dehom_ι e (b i₀) rfl (r • x), ← dehom_ι e (b i₀) rfl x,
            LinearMap.map_smul (ι R M) r x, Algebra.smul_def, map_mul,
            dehom_algebraMap e (b i₀) rfl r, ← hAlg]
          rfl }
    have hlin : ψ.toLinearMap.comp g = fracL := by
      refine b.ext fun i => ?_
      by_cases hi : i = i₀
      · subst hi
        rw [LinearMap.comp_apply, b.constr_basis R family]
        have hfam : family i = (1 : MvPolynomial κ R) := by simp [family]
        rw [hfam, AlgHom.toLinearMap_apply, map_one]
        rw [show fracL (b i) = frac e (b i) rfl (b i) from rfl, ← dehom_ι e (b i) rfl (b i)]
        exact (dehom_e e (b i) rfl).symm
      · rw [LinearMap.comp_apply, b.constr_basis R family]
        have hfam : family i = X ⟨i, hi⟩ := by simp [family, hi]
        rw [hfam, AlgHom.toLinearMap_apply, aeval_X]
        rfl
    have hleft : φ.comp ψ = AlgHom.id R (MvPolynomial κ R) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
      have hφ : φ (frac e (b i₀) rfl (b j.1)) = g (b j.1) := by
        rw [← dehom_ι e (b i₀) rfl (b j.1)]
        exact awayLift_frac e (b i₀) rfl (algebraMap R (MvPolynomial κ R))
          g.toAddMonoidHom hg h₀ (b j.1)
      rw [hφ, b.constr_basis R family]
      have hj : ¬ j.1 = i₀ := j.2
      simp [family, hj]
    have hright : ψ.comp φ = AlgHom.id R A := by
      have hring : (ψ.comp φ).toRingHom = RingHom.id A := by
        refine away_ringHom_ext e (b i₀) rfl (fun r => ?_) (fun x => ?_)
        · change ψ (φ (toAway e r)) = toAway e r
          have hφr : φ (toAway e r) = algebraMap R (MvPolynomial κ R) r :=
            awayLift_toAway e (b i₀) rfl (algebraMap R (MvPolynomial κ R))
              g.toAddMonoidHom hg h₀ r
          rw [hφr, ψ.commutes, hAlg]
        · change ψ (φ (dehom e (b i₀) rfl (ι R M x))) = dehom e (b i₀) rfl (ι R M x)
          have hφx : φ (dehom e (b i₀) rfl (ι R M x)) = g x :=
            awayLift_frac e (b i₀) rfl (algebraMap R (MvPolynomial κ R))
              g.toAddMonoidHom hg h₀ x
          rw [hφx]
          have hx : (ψ.toLinearMap.comp g) x = fracL x :=
            congrFun (congrArg DFunLike.coe hlin) x
          have hx' : ψ (g x) = frac e (b i₀) rfl x := by
            simpa [LinearMap.comp_apply, fracL] using hx
          rw [hx', dehom_ι]
      apply AlgHom.ext
      intro a
      exact RingHom.congr_fun hring a
    let eLin : A ≃ₗ[R] MvPolynomial κ R :=
      LinearEquiv.ofLinearMap φ.toLinearMap ψ.toLinearMap
        (LinearMap.ext fun x => AlgHom.congr_fun hleft x)
        (LinearMap.ext fun x => AlgHom.congr_fun hright x)
    rw [RingHom.Flat]
    exact Module.Flat.of_linearEquiv eLin
  have hf : (HomogeneousIdeal.irrelevant (grading R M)).toIdeal ≤
      Ideal.span (Set.range fun i => ι R M (b i)) := by
    refine irrelevant_le_span_ι.trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  let cov := Proj.affineOpenCoverOfIrrelevantLESpan (grading R M)
    (fun i => ι R M (b i)) (m := fun _ => 1)
    (fun i => SymmetricAlgebra.ι_mem_grading_one (b i)) (fun _ => one_pos) hf
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat.{u})
  set_option backward.isDefEq.respectTransparency false in
  refine IsZariskiLocalAtSource.of_openCover cov.openCover fun i => ?_
  rw [show cov.openCover.f i = Proj.awayι (grading R M) (ι R M (b i))
        (SymmetricAlgebra.ι_mem_grading_one (b i)) one_pos from rfl,
      awayι_π (ι R M (b i)) (SymmetricAlgebra.ι_mem_grading_one (b i)), Flat.SpecMap_iff,
      CommRingCat.hom_ofHom]
  exact toAway_flat i

end HodgeAtoms.Stack
