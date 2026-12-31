module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tensor_generator

public section
open CategoryTheory AlgebraicGeometry TauCeti TensorProduct
namespace HodgeAtoms

/-- For two universal vectors of the branches of a node, disjointness on
infinitesimal tests and the axis property on fields imply that the mixed
derivative trivializes the product of the cotangent lines. -/
theorem bigJFixed_branch_basis {R B L M : Type} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup L] [Module R L] [Module (MulOpposite R) L] [IsCentralScalar R L]
    [AddCommGroup M] [Module R M] [Module (MulOpposite R) M] [IsCentralScalar R M]
    [Module.Invertible R L] [Module.Invertible R M]
    (x y : B) (hxy : x * y = algebraMap R B 0)
    (he : Etale (Spec.map (CommRingCat.ofHom (NodeAlgebra.lift (0 : R) x y hxy).toRingHom)))
    (ρ : B →+* TrivSqZeroExt R L) (τ : B →+* TrivSqZeroExt R M)
    (hred : ∀ z, (ρ z).fst = (τ z).fst)
    (hρ : ∀ r, ρ (algebraMap R B r) = TrivSqZeroExt.inl r)
    (hτ : ∀ r, τ (algebraMap R B r) = TrivSqZeroExt.inl r)
    (hsep : ∀ (N : Type) [AddCommGroup N] [Module R N]
        (f : L →ₗ[R] N) (g : M →ₗ[R] N),
      letI : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
      letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
      (TrivSqZeroExt.map f).toRingHom.comp ρ = (TrivSqZeroExt.map g).toRingHom.comp τ →
        f = 0 ∧ g = 0)
    (haxis : ∀ (I : Ideal R) [I.IsMaximal] (f : L →ₗ[R] R),
      Ideal.Quotient.mk I (f (ρ x).snd) * Ideal.Quotient.mk I (f (ρ y).snd) = 0) :
    ∃ e : R ≃ₗ[R] (L ⊗[R] M),
      e 1 = (ρ x).snd ⊗ₜ[R] (τ y).snd + (ρ y).snd ⊗ₜ[R] (τ x).snd := by
  apply bigJFixed_tensor_generator
  intro I hm f g hf hg
  refine ⟨haxis I f, ?_⟩
  intro a b hx hy
  let _ := Ideal.Quotient.field I
  let F := a • (Ideal.Quotient.mkₐ R I).toLinearMap.comp f
  let G := b • (Ideal.Quotient.mkₐ R I).toLinearMap.comp g
  have aux (N : Type) [AddCommGroup N] [Module R N] (f : L →ₗ[R] N) (g : M →ₗ[R] N)
      (h₁ : f (ρ x).snd = g (τ x).snd) (h₂ : f (ρ y).snd = g (τ y).snd) :
      f = 0 ∧ g = 0 := by
    let _ : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    let _ : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    apply hsep N f g
    apply bigJFixed_branch_ext x y hxy he
    · intro z
      exact (TrivSqZeroExt.fst_map f (ρ z)).trans
        ((hred z).trans (TrivSqZeroExt.fst_map g (τ z)).symm)
    · intro r
      simp [hρ, hτ]
    · exact (TrivSqZeroExt.snd_map f (ρ x)).trans
        (h₁.trans (TrivSqZeroExt.snd_map g (τ x)).symm)
    · exact (TrivSqZeroExt.snd_map f (ρ y)).trans
        (h₂.trans (TrivSqZeroExt.snd_map g (τ y)).symm)
  obtain ⟨hF,hG⟩ := aux (R ⧸ I) F G hx hy
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨(mul_eq_zero.mp (show a * Ideal.Quotient.mk I (f u) = 0 from
    DFunLike.congr_fun hF u)).resolve_right (mt Ideal.Quotient.eq_zero_iff_mem.mp hu),
    (mul_eq_zero.mp (show b * Ideal.Quotient.mk I (g v) = 0 from
    DFunLike.congr_fun hG v)).resolve_right (mt Ideal.Quotient.eq_zero_iff_mem.mp hv)⟩
end HodgeAtoms
