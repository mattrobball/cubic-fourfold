module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.dual_extension

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates specified on multiples of chart sections are natural under
restriction to any affine test. -/
theorem regularSpecialization_chartNaturality
    {X : StackInGroupoids.{0}} (L : StackFiniteLocallyFreeModule X)
    {z x y : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ z) (f : y ⟶ x)
    [IsAffine z.base] [IsAffine x.base]
    {A R : Type} [AddCommGroup A] [Module Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [CommRing R] [Module R A] [Algebra R Γ(x.base, ⊤)] [Algebra R Γ(y.base, ⊤)]
    (l : L.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A)
    (E : L.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)))
    (D : L.carrier.val.obj (op y) ≃+ (A →ₗ[R] Γ(y.base, ⊤)))
    (hE : ∀ (m : L.carrier.val.obj (op z)) (r : Γ(x.base, ⊤)) a,
      E (r • (show L.carrier.val.obj (op x) from L.carrier.val.map φ.op m)) a =
        r * φ.base.appTop (l m a))
    (hD : ∀ (m : L.carrier.val.obj (op z)) (r : Γ(y.base, ⊤)) a,
      D (r • (show L.carrier.val.obj (op y) from L.carrier.val.map (f ≫ φ).op m)) a =
        r * (f ≫ φ).base.appTop (l m a))
    (m : L.carrier.val.obj (op x)) (a : A) :
    D (L.carrier.val.map f.op m) a = f.base.appTop (E m a) := by
  refine (regularSpecialization_testCarrier L φ l).1
    (fun t => D (L.carrier.val.map f.op t) a = f.base.appTop (E t a)) ?_ ?_ m
  · intro t r
    rw [hE, map_mul, PresheafOfModules.map_smul, ← PresheafOfModules.map_comp_apply, ← op_comp]
    refine (hD t (f.base.appTop r) a).trans ?_
    change _ * (f.base ≫ φ.base).appTop (l t a) = _
    rw [Scheme.Hom.comp_appTop]
    rfl
  · intro u v hu hv
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, hu, hv]

end HodgeAtoms.Stack
