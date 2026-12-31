module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.dual_extension

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Replacing the source ring by an isomorphic presentation preserves forms
and all their values. -/
theorem regularSpecialization_formRestriction {R S T A : Type*} [CommRing R] [CommRing S]
    [CommRing T] [AddCommGroup A] [Module S A] (k : R ≃+* S) (g : S →+* T) :
    letI := Module.compHom A k.toRingHom
    letI := g.toAlgebra
    letI := (g.comp k.toRingHom).toAlgebra
    ∃ l : (A →ₗ[S] T) ≃+ (A →ₗ[R] T), ∀ m a, l m a = m a := by
  let ma := Module.compHom A k.toRingHom
  let gs := g.toAlgebra
  let gr := (g.comp k.toRingHom).toAlgebra
  let l : (A →ₗ[S] T) →+ (A →ₗ[R] T) :=
    { toFun := fun m => { m.toAddMonoidHom with map_smul' := fun r a => m.map_smul (k r) a }
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hb : Function.Bijective l := by
    constructor
    · intro x y h
      exact LinearMap.ext fun a => DFunLike.congr_fun h a
    · intro m
      refine ⟨{ m.toAddMonoidHom with map_smul' := ?_ }, rfl⟩
      intro s a
      obtain ⟨r, rfl⟩ := k.surjective s
      exact m.map_smul r a
  exact ⟨AddEquiv.ofBijective l hb, fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The comparison with dual coordinates on a chart transports the bundle
map on arbitrary affine tests to precomposition, in quotient coordinates. -/
theorem regularSpecialization_testArrow {X : StackInGroupoids.{0}}
    {L₀ L : StackFiniteLocallyFreeModule X} (δ : L₀.carrier ⟶ L.carrier)
    {w z : X.toSchPseudofunctor.CoGrothendieck}
    (t : w ⟶ z) [IsAffine w.base] [IsAffine z.base]
    {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Γ(z.base, ⊤) A] [Module Γ(z.base, ⊤) B]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) B] [Module.Projective Γ(z.base, ⊤) B]
    (e : L.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A)
    (f : L₀.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) B)
    (d : A → B) (hd : ∀ b a, e (δ.val.app (op z) b) a = f b (d a))
    {R : Type} [CommRing R] (k : R ≃+* Γ(z.base, ⊤)) :
    letI := Module.compHom A k.toRingHom
    letI := Module.compHom B k.toRingHom
    letI := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
    ∃ (E : L.carrier.val.obj (op w) ≃+ (A →ₗ[R] Γ(w.base, ⊤)))
      (F : L₀.carrier.val.obj (op w) ≃+ (B →ₗ[R] Γ(w.base, ⊤))),
      (∀ b a, E (δ.val.app (op w) b) a = F b (d a)) ∧
      ∀ (m : L.carrier.val.obj (op z)) (r : Γ(w.base, ⊤)) (a : A),
        E (r • (show L.carrier.val.obj (op w) from L.carrier.val.map t.op m)) a =
          r * t.base.appTop (e m a) := by
  let ma := Module.compHom A k.toRingHom
  let mb := Module.compHom B k.toRingHom
  let gs := t.base.appTop.hom.toAlgebra
  let gr := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
  obtain ⟨-, E, he⟩ := regularSpecialization_testCarrier L t e
  obtain ⟨gen, F, hf⟩ := regularSpecialization_testCarrier L₀ t f
  obtain ⟨l, hl⟩ := regularSpecialization_formRestriction (A := A) k t.base.appTop.hom
  obtain ⟨q, hq⟩ := regularSpecialization_formRestriction (A := B) k t.base.appTop.hom
  refine ⟨E.trans l, F.trans q, ?_, fun m r a => (hl _ _).trans (he m r a)⟩
  intro b a
  simp only [AddEquiv.trans_apply, hl, hq]
  refine gen (fun b => E (δ.val.app (op w) b) a = F b (d a)) ?_ ?_ b
  · intro m r
    have h : δ.val.app (op w) (L₀.carrier.val.map t.op m) =
        L.carrier.val.map t.op (δ.val.app (op z) m) :=
      congrArg (fun g => g.hom m) (δ.val.naturality t.op)
    rw [map_smul, h, he, hf, hd]
  · intro x y hx hy
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]

end HodgeAtoms.Stack
