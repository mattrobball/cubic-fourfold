module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tensor_scalar
public section
open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf tensorProduct)
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency true

open scoped TensorProduct

/-- In simultaneous local frames, a mixed tensor generating the algebraic
tensor product also gives a frame of the tensor sheaf. -/
theorem bigJFixed_mixed_frame
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (M N : SheafOfModules (ringCatSheaf R)) (V : C)
    {A L K : Type*} [CommRing A] [AddCommGroup L] [AddCommGroup K] [Module A L] [Module A K]
    (φ : A →+* R.obj.obj (op V)) (f : L ≃+ M.val.obj (op V)) (g : K ≃+ N.val.obj (op V))
    (hf : ∀ r x, f (r • x) = φ r • f x) (hg : ∀ r x, g (r • x) = φ r • g x)
    (x y : L) (z w : K)
    (h : ∀ v : L ⊗[A] K, ∃ r : A, v = r • (x ⊗ₜ[A] w + y ⊗ₜ[A] z))
    (m : M.val.obj (op V)) (n : N.val.obj (op V))
    (hm : ∀ (D : C) (i : D ⟶ V), Function.Bijective
      (fun r : R.obj.obj (op D) => r • M.val.restrictₛₗ i.op m))
    (hn : ∀ (D : C) (i : D ⟶ V), Function.Bijective
      (fun r : R.obj.obj (op D) => r • N.val.restrictₛₗ i.op n)) :
    Function.Bijective (fun r : R.obj.obj (op V) =>
      r • (tensorSectionValue R M N (op V) (f x) (g w) +
        tensorSectionValue R M N (op V) (f y) (g z))) := by
  obtain ⟨l,rfl⟩ := f.surjective m
  obtain ⟨k,rfl⟩ := g.surjective n
  have hb := tensorSectionValue_generator_bijective R M N V (f l) (g k) hm hn
  obtain ⟨r,hr⟩ := h (l ⊗ₜ[A] k + (0 : L) ⊗ₜ[A] k)
  have he := bigJFixed_tensor_scalar R M N (op V) φ f g hf hg x y l 0 z w k k r hr
  obtain ⟨p,hp⟩ := bigJFixed_tensor_linear R M N (op V)
  rw [map_zero, ← hp 0, TensorProduct.zero_tmul, map_zero, add_zero] at he
  rw [he] at hb
  constructor
  · intro a b hab
    apply hb.injective
    exact (smul_comm a (φ r) _).trans ((congrArg (fun t => φ r • t) hab).trans
      (smul_comm b (φ r) _).symm)
  · intro t
    obtain ⟨a,ha⟩ := hb.surjective t
    exact ⟨a * φ r, (mul_smul a (φ r) _).trans ha⟩
end HodgeAtoms.Stack
