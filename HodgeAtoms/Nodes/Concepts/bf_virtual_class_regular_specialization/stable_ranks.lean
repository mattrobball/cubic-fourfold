module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.basis_rank
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.polynomial_dimension
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rank_transfer
import StacksFrontier.AlgebraicGeometry.RegularImmersion.ConormalLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- Choose free stabilization coordinates, retaining the dimension of the
ambient spectrum and the relative rank used by the smooth chart. -/
theorem regularSpecialization_stableRanks {X : StackInGroupoids.{0}}
    (M : StackFiniteLocallyFreeModule X) (x : X.toSchPseudofunctor.CoGrothendieck)
    [IsAffine x.base] (z : x.base) {B : Type} [AddCommGroup B] [Module Γ(x.base, ⊤) B]
    (j : M.carrier.val.obj (op x) ≃ₗ[Γ(x.base, ⊤)] Module.Dual Γ(x.base, ⊤) B)
    {q : ℕ} (hr : (M.pullback x).rank z = q)
    (hf : ∀ (R : Type) [CommRing R] (k : R ≃+* Γ(x.base, ⊤)),
      let _ := Module.compHom B k.toRingHom
      ∃ n : ℕ, Nonempty (Module.Basis (Fin n) R B))
    {R : Type} [CommRing R] (k : R ≃+* Γ(x.base, ⊤)) (V : FiniteLocallyFreeSheaf x.base)
    {K : Type} [Field K] {P : Scheme.{0}} [IsAffine P] [IsIntegral P]
    (p : P ⟶ Spec (.of K)) [Smooth p] {n : ℕ} (y : P)
    (hy : TauCeti.topologicalKrullDimAt P y = ↑(n : ℕ∞))
    {b d : ℤ} (hb : ∀ u, (n : ℤ) - V.rank u = b) (hd : d = b + q) (hd₀ : 0 ≤ d) :
    let _ := Module.compHom B k.toRingHom
    let _ := Module.compHom Γ(V.obj, ⊤) k.toRingHom
    let _ : Algebra K Γ(P, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
    Nonempty (Module.Basis (Fin q) R B) ∧
      Module.Finite R Γ(V.obj, ⊤) ∧ Module.Projective R Γ(V.obj, ⊤) ∧
      (∀ a : PrimeSpectrum R, Module.rankAtStalk Γ(V.obj, ⊤) a = V.rank z) ∧
      TauCeti.IsPureDimensional (d.toNat + V.rank z) (PrimeSpectrum (MvPolynomial (Fin q) Γ(P, ⊤))) ∧
      Algebra.FiniteType K (MvPolynomial (Fin q) Γ(P, ⊤)) := by
  obtain ⟨m, ⟨c⟩⟩ := hf _ (RingEquiv.refl _)
  have hm := (regularSpecialization_basisRank M x z j c).trans hr
  subst m
  obtain ⟨h₁,h₂⟩ := V.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp V.property ⊤
    (isAffineOpen_top x.base)
  intro modB modV alg
  obtain ⟨h₃,h₄⟩ := Stacks.finite_projective_of_ringEquiv k.symm (AddEquiv.refl Γ(V.obj, ⊤))
    (by intro a v; change a • v = k (k.symm a) • v; rw [k.apply_symm_apply]) h₁ h₂
  obtain ⟨h₅,h₆⟩ := regularSpecialization_polynomialDimension p y hy q
  refine ⟨⟨c.mapCoeffs k.symm ?_⟩,h₃,h₄,regularSpecialization_rankTransfer V k _ ?_,?_,h₆⟩
  · intro a v
    change k (k.symm a) • v = a • v
    rw [k.apply_symm_apply]
  · intro u
    have := hb u
    have := hb z
    omega
  · have := hb z
    rw [show d.toNat + V.rank z = n + q by omega]
    exact h₅
end HodgeAtoms.Stack
