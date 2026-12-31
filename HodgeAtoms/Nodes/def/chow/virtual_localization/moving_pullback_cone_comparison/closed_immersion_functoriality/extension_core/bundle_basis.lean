module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_test
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
import Mathlib.LinearAlgebra.Dual.Basis

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- In a free frame the total space has polynomial coordinates, with
the signed coordinate formula and an independent frame after pullback. -/
theorem coneSpecialization_bundleBasis {X : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule X) (z : X.toSchPseudofunctor.CoGrothendieck)
    [IsAffine z.base] {R σ : Type} [CommRing R] [Fintype σ]
    (k : R ≃+* Γ(z.base, ⊤))
    (b : Module.Basis σ Γ(z.base, ⊤) (L.carrier.val.obj (op z))) :
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj
      ((totalSpaceScheme z.base).obj (L.pullback z))
    letI := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
    ∃ e : MvPolynomial σ R ≃ₐ[R] Γ(Y.left, ⊤),
      ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ z) [IsAffine x.base],
        let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x)
        let F := fun u : σ → Γ(x.base, ⊤) => ∑ i, (show O from u i) •
          (show L.carrier.val.obj (op x) from L.carrier.val.map a.op (b i))
        Function.Injective F ∧ ∀ φ : Over.mk a.base ⟶ Y,
          bundleChartSection L a φ = -F (fun i => φ.left.appTop (e (MvPolynomial.X i))) := by
  classical
  intro Y
  let := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
  let A := σ → Γ(z.base, ⊤)
  let B : Module.Basis σ Γ(z.base, ⊤) A := Pi.basisFun _ _
  let l := b.equiv B.dualBasis (Equiv.refl σ)
  let := Module.compHom A k.toRingHom
  let B' : Module.Basis σ R A := B.mapCoeffs k.symm (by
    intro r v
    change k (k.symm r) • v = r • v
    rw [k.apply_symm_apply])
  obtain ⟨e, he⟩ := regularSpecialization_bundleTest L z k l
  let E := (SymmetricAlgebra.equivMvPolynomial B').symm.trans e
  refine ⟨E, ?_⟩
  intro x a hx O F
  let := (a.base.appTop.hom.comp k.toRingHom).toAlgebra
  obtain ⟨D, -, -, hD⟩ := regularSpecialization_testArrow (𝟙 L.carrier) a l l id
    (fun _ _ => rfl) k
  have hF (u : σ → Γ(x.base, ⊤)) (i : σ) : D (F u) (B' i) = u i := by
    unfold F
    rw [map_sum, LinearMap.sum_apply]
    refine (Finset.sum_eq_single i ?_ ?_).trans ?_
    · intro j _ hj
      rw [hD, show B' i = B i from Module.Basis.mapCoeffs_apply _ _ _ _]
      change u j * a.base.appTop (l (b j) (B i)) = 0
      simp [l, hj]
    · simp
    · rw [hD, show B' i = B i from Module.Basis.mapCoeffs_apply _ _ _ _]
      change u i * a.base.appTop (l (b i) (B i)) = u i
      simp [l]
  constructor
  · intro u v h
    ext i
    rw [← hF u i, h, hF]
  · intro φ
    apply D.injective
    apply B'.ext
    intro i
    rw [map_neg, LinearMap.neg_apply, hF]
    have hi : E (MvPolynomial.X i) = e (SymmetricAlgebra.ι R A (B' i)) := by
      change e ((SymmetricAlgebra.equivMvPolynomial B').symm _) = _
      rw [← SymmetricAlgebra.equivMvPolynomial_ι_apply B', AlgEquiv.symm_apply_apply]
    rw [hi, ← he a φ D hD, neg_neg]
end HodgeAtoms.Stack
