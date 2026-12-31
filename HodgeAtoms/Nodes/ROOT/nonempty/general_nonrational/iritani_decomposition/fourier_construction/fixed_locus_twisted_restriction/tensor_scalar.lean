module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tensor_linear
public section
open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf tensorProduct)
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency true

open scoped TensorProduct

/-- Semilinear maps preserve a scalar relation on two sums of pure tensors. -/
theorem bigJFixed_tensor_transport {S X Y : Type*} [CommRing S] [AddCommGroup X] [AddCommGroup Y]
    [Module S X] [Module S Y]
    {A L K : Type*} [CommRing A] [AddCommGroup L] [AddCommGroup K] [Module A L] [Module A K]
    (φ : A →+* S) (f : L ≃+ X) (g : K ≃+ Y)
    (hf : ∀ r x, f (r • x) = φ r • f x) (hg : ∀ r x, g (r • x) = φ r • g x)
    (x y x' y' : L) (z w z' w' : K) (r : A)
    (h : x' ⊗ₜ[A] w' + y' ⊗ₜ[A] z' = r • (x ⊗ₜ[A] w + y ⊗ₜ[A] z)) :
    f x' ⊗ₜ[S] g w' + f y' ⊗ₜ[S] g z' = φ r • (f x ⊗ₜ[S] g w + f y ⊗ₜ[S] g z) := by
  let T := TensorProduct S X Y
  let _ : Module A T := Module.compHom T φ
  let b : L →ₗ[A] K →ₗ[A] T := LinearMap.mk₂ A
    (fun x y => f x ⊗ₜ[S] g y)
    (fun x y z => by rw [map_add,TensorProduct.add_tmul])
    (fun a x y => by rw [hf,← TensorProduct.smul_tmul']; rfl)
    (fun x y z => by rw [map_add,TensorProduct.tmul_add])
    (fun a x y => by rw [hg,TensorProduct.tmul_smul]; rfl)
  have he := congrArg (TensorProduct.lift b) h
  rw [map_add,map_smul,map_add,TensorProduct.lift.tmul,TensorProduct.lift.tmul,
    TensorProduct.lift.tmul,TensorProduct.lift.tmul] at he
  exact he

/-- A relation between mixed tensors on an affine test is preserved
on passing to the étale tensor sheaf. -/
theorem bigJFixed_tensor_scalar
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (M N : SheafOfModules (ringCatSheaf R)) (U : Cᵒᵖ)
    {A L K : Type*} [CommRing A] [AddCommGroup L] [AddCommGroup K] [Module A L] [Module A K]
    (φ : A →+* R.obj.obj U) (f : L ≃+ M.val.obj U) (g : K ≃+ N.val.obj U)
    (hf : ∀ r x, f (r • x) = φ r • f x) (hg : ∀ r x, g (r • x) = φ r • g x)
    (x y x' y' : L) (z w z' w' : K) (r : A)
    (h : x' ⊗ₜ[A] w' + y' ⊗ₜ[A] z' = r • (x ⊗ₜ[A] w + y ⊗ₜ[A] z)) :
    tensorSectionValue R M N U (f x') (g w') + tensorSectionValue R M N U (f y') (g z') =
      φ r • (tensorSectionValue R M N U (f x) (g w) + tensorSectionValue R M N U (f y) (g z)) := by
  obtain ⟨p,hp⟩ := bigJFixed_tensor_linear R M N U
  have he := bigJFixed_tensor_transport φ f g hf hg x y x' y' z w z' w' r h
  have e := congrArg p he
  rw [map_add,map_smul,map_add,hp,hp,hp,hp] at e
  exact e
end HodgeAtoms.Stack
