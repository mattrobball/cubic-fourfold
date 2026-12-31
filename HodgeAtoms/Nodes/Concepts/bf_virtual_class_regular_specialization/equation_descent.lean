module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_naturality
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_factor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Restriction of a symmetric algebra evaluation with auxiliary coordinate zero. -/
theorem regularSpecialization_symmetricRestriction
    {R A D S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup A] [Module R A] [AddCommGroup D] [Module R D]
    [Algebra R S] [Algebra R T] (f : S →+* T)
    (hf : ∀ r, f (algebraMap R S r) = algebraMap R T r)
    (u : A →ₗ[R] S) (v : A →ₗ[R] T) (h : ∀ a, v a = f (u a))
    (t : SymmetricAlgebra R (A × D)) :
    SymmetricAlgebra.lift ((-v).coprod (0 : D →ₗ[R] T)) t =
      f (SymmetricAlgebra.lift ((-u).coprod (0 : D →ₗ[R] S)) t) := by
  let g : S →ₐ[R] T := { f with commutes' := hf }
  have he : SymmetricAlgebra.lift ((-v).coprod (0 : D →ₗ[R] T)) =
      g.comp (SymmetricAlgebra.lift ((-u).coprod (0 : D →ₗ[R] S))) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι R _ x) =
      g (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι R _ x))
    simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.coprod_apply, LinearMap.zero_apply,
      add_zero, LinearMap.neg_apply, map_neg, h]
    rfl
  exact DFunLike.congr_fun he t

set_option backward.isDefEq.respectTransparency false in
/-- With an affine test presentation by a surjection of symmetric algebras,
the point equation along a fixed lift descends from an fppf covering sieve. -/
theorem regularSpecialization_equationDescent
    {X B : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    (c : RelativeConeEmbeddingChart p) [IsAffine c.U] {n : ℕ}
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point))
    {A R D Z : Type} [AddCommGroup A] [Module Γ(c.U, ⊤) A]
    [Module.Finite Γ(c.U, ⊤) A] [Module.Projective Γ(c.U, ⊤) A]
    [CommRing R] [Module R A] [AddCommGroup D] [Module R D] [CommRing Z] [Algebra R Z]
    (l : N.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) A)
    (k : R ≃+* Γ(c.U, ⊤)) (F : SymmetricAlgebra R (A × D) →ₐ[R] Z)
    (hF : Function.Surjective F)
    (test : ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point) [IsAffine x.base],
      letI := (φ.base.appTop.hom.comp k.toRingHom).toAlgebra
      ∃ E : N.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
        (∀ (m : N.carrier.val.obj (op c.point)) (r : Γ(x.base, ⊤)) y,
          E (r • (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op m)) y =
            r * φ.base.appTop (l m y)) ∧
        ∀ (m : N.carrier.val.obj (op x)) (q : D →ₗ[R] Γ(x.base, ⊤)),
          ConePointEquationAt c w δ s φ m ↔
          ∃ h : Z →ₐ[R] Γ(x.base, ⊤), h.comp F = SymmetricAlgebra.lift ((-E m).coprod q))
    {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point) [IsAffine x.base]
    (m : N.carrier.val.obj (op x)) (S : Sieve x.base) (hS : S ∈ Scheme.fppfTopology x.base)
    (h : ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), S f →
      ConePointEquationAt c w δ s (restrictPointMap x f ≫ φ)
        (N.carrier.val.map (restrictPointMap x f).op m)) :
    ConePointEquationAt c w δ s φ m := by
  letI := (φ.base.appTop.hom.comp k.toRingHom).toAlgebra
  obtain ⟨E, hE, he⟩ := test φ
  apply (he m 0).mpr
  refine regularSpecialization_affineFactor F hF _ S hS ?_
  intro T f hf hT
  let r := restrictPointMap x f
  letI := ((r ≫ φ).base.appTop.hom.comp k.toRingHom).toAlgebra
  obtain ⟨E', hE', he'⟩ := test (r ≫ φ)
  obtain ⟨v, hv⟩ := (he' (N.carrier.val.map r.op m) 0).mp (h f hf)
  refine ⟨v.toRingHom, fun a => (DFunLike.congr_fun hv a).trans ?_⟩
  refine regularSpecialization_symmetricRestriction f.appTop.hom ?_ _ _
    (regularSpecialization_chartNaturality N φ r l E E' hE hE' m) a
  intro b
  change f.appTop (φ.base.appTop (k b)) = (f ≫ φ.base).appTop (k b)
  rw [Scheme.Hom.comp_appTop]
  rfl

end HodgeAtoms.Stack
