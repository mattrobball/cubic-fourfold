module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_equation

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_frameContraction {X : StackInGroupoids.{0}}
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    {x z : X.toSchPseudofunctor.CoGrothendieck} (r : x ⟶ z) [IsAffine x.base] [IsAffine z.base]
    {A B J : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup J]
    [Module Γ(z.base, ⊤) A] [Module Γ(z.base, ⊤) B] [Module Γ(z.base, ⊤) J]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) B] [Module.Projective Γ(z.base, ⊤) B]
    (e : N.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A)
    (l : N₀.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) B)
    (d : A →ₗ[Γ(z.base, ⊤)] B) (hd : ∀ b a, e (δ.val.app (op z) b) a = l b (d a))
    (f g : A →ₗ[Γ(z.base, ⊤)] J) (k : B →ₗ[Γ(z.base, ⊤)] J)
    (h : ∀ a, f a - g a = k (d a)) (u : J →ₛₗ[r.base.appTop.hom] Γ(x.base, ⊤))
    {n m : ℕ} (s : Fin n → N.carrier.val.obj (op z)) (t : Fin m → N.carrier.val.obj (op z))
    (v : Fin n → A) (w : Fin m → A)
    (hv : ∀ y, ∑ i, e (s i) y • v i = y) (hw : ∀ y, ∑ i, e (t i) y • w i = y) :
    let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x)
    ∃ y : N₀.carrier.val.obj (op x), δ.val.app (op x) y =
      (∑ i, (show O from u (f (v i))) • (show N.carrier.val.obj (op x) from N.carrier.val.map r.op (s i))) -
      (∑ i, (show O from u (g (w i))) • (show N.carrier.val.obj (op x) from N.carrier.val.map r.op (t i))) := by
  intro O
  let R := Γ(z.base, ⊤)
  let S := Γ(x.base, ⊤)
  let _ := r.base.appTop.hom.toAlgebra
  let U : J →ₗ[R] S :=
    { toFun := u
      map_add' := map_add u
      map_smul' := fun a b => by rw [map_smulₛₗ, RingHom.id_apply, Algebra.smul_def]; rfl }
  obtain ⟨E, F, hδ, he⟩ := regularSpecialization_testArrow δ r e l d hd (RingEquiv.refl R)
  have sum {q : ℕ} (a : Fin q → A) (b : Fin q → N.carrier.val.obj (op z))
      (ha : ∀ y, ∑ i, e (b i) y • a i = y) (p : A →ₗ[R] J) :
      E (∑ i, (show O from u (p (a i))) • (show N.carrier.val.obj (op x) from N.carrier.val.map r.op (b i))) =
        U.comp p := by
    exact regularSpecialization_frameSum (R := R) (L := S) a (fun i => e (b i)) ha
      (fun i c => (show O from c) • (show N.carrier.val.obj (op x) from N.carrier.val.map r.op (b i)))
      E.toAddMonoidHom (fun i => he (b i)) (U.comp p)
  refine ⟨F.symm (U.comp k), E.injective ?_⟩
  rw [map_sub, sum v s hv f, sum w t hw g]
  ext a
  rw [hδ, F.apply_symm_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub, h]

end HodgeAtoms.Stack
