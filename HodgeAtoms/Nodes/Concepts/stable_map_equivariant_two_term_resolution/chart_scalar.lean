module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.base_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.chart_pullback_scalars

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- The semilinear universal property and the scalar formula on pure tensors
can be checked after identifying the two rings with rings of chart functions. -/
theorem bijectiveOfChartScalars {R S M P A N : Type 1} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module S P]
    [AddCommGroup A] [Module R A] [AddCommGroup N]
    {R₀ S₀ : Type 1} [CommRing R₀] [CommRing S₀]
    (r : R₀ ≃+* R) (s : S₀ ≃+* S) (c : R₀ →+* S₀) (j : M → P)
    (hj : ∀ x y, j (x + y) = j x + j y)
    (hs : ∀ (a : R₀) x, j (r a • x) = s (c a) • j x)
    (h : ∀ (Q : Type 1) [AddCommGroup Q] [Module S₀ Q] (g : M → Q),
      (∀ x y, g (x + y) = g x + g y) → (∀ a x, g (r a • x) = c a • g x) →
        ∃! f : P → Q, (∀ x y, f (x + y) = f x + f y) ∧
          (∀ a z, f (s a • z) = a • f z) ∧ ∀ x, f (j x) = g x)
    (e : A ≃+ S) (he : ∀ a x, e (r a • x) = s (c a) * e x) (v : N ≃+ P)
    (m : A ⊗[R] M → N) (hm : ∀ x y, m (x + y) = m x + m y)
    (ht : ∀ a x, v (m (a ⊗ₜ[R] x)) = e a • j x) :
    Function.Bijective m := by
  let d := s.toRingHom.comp (c.comp r.symm.toRingHom)
  have hd (a) : d (r a) = s (c a) := by change s (c (r.symm (r a))) = _; rw [r.symm_apply_apply]
  refine bijectiveOfExtensionTensor d j hj ?_ ?_ e ?_ v m hm ht
  · intro a x
    obtain ⟨a,rfl⟩ := r.surjective a
    rw [hd, hs]
  · intro Q g hadd hg
    let _ : Module S₀ Q := Module.compHom Q s.toRingHom
    obtain ⟨f,⟨hf,hlin,heq⟩,hu⟩ := h Q g hadd (fun a x => by
      rw [hg, hd]; rfl)
    let l : P →ₗ[S] Q := {
      toFun := f
      map_add' := hf
      map_smul' := fun a x => by
        obtain ⟨a,rfl⟩ := s.surjective a
        exact hlin a x }
    refine ⟨ModuleCat.ofHom l, heq, fun y hye => ?_⟩
    have hh := hu y.hom ⟨y.hom.map_add, fun a x => y.hom.map_smul (s a) x, hye⟩
    exact ModuleCat.hom_ext (LinearMap.ext (congrFun hh))
  · intro a x
    obtain ⟨a,rfl⟩ := r.surjective a
    rw [hd, he]

set_option backward.isDefEq.respectTransparency false in
/-- Chart functions identify with sections of the structure sheaf as rings. -/
theorem affineChartRingEquiv (X : StackInGroupoids.{0})
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∃ e : globalFunctions V.V.obj ≃+* (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V),
      ∀ g, e g = chartRingSection X V g := by
  let f : globalFunctions V.V.obj →+* (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V) :=
    ((toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).app (op V)).hom
  have hf : ∀ g, f g = chartRingSection X V g := fun g => (chartRingSection_eq X V g).symm
  have hb : Function.Bijective f :=
    (congrArg Function.Bijective (funext hf)).mpr (chartRingSection_bijective X V)
  exact ⟨RingEquiv.ofBijective f hb,hf⟩

end HodgeAtoms
