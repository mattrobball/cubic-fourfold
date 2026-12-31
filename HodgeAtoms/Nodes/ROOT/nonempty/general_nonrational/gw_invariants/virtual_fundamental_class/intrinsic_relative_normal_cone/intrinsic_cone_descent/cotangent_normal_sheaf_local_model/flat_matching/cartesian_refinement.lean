module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.quasi_inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
public section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
universe u

set_option backward.isDefEq.respectTransparency false in
theorem isTwoCartesian_lift_over_scheme
    {A B C D : StackInGroupoids.{u}}
    {t : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {l : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {r : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor} {b : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (hs : IsTwoCartesian t l r b) {V : Scheme.{u}}
    (x : (schemeStack V).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (y : (schemeStack V).toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (c : x ≫ r ≅ y ≫ b) :
    ∃ z : (schemeStack V).toSchPseudofunctor ⟶ A.toSchPseudofunctor, Nonempty (z ≫ t ≅ x) ∧
      Nonempty (z ≫ l ≅ y) := by
  obtain ⟨e, he⟩ := hs.exists_lift_isEquivalence
  let F : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r b := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} r b t l e
  let G : (schemeStack V).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r b := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} r b x y c
  have : ∀ a, (F.app a).toFunctor.IsEquivalence := fun a => he a.as
  obtain ⟨i, -, ⟨k⟩⟩ := existsStrongTransQuasiInverse_of_app_isEquivalence F
  let j : (G ≫ i) ≫ F ≅ G := (α_ G i F) ≪≫ Bicategory.whiskerLeftIso G k ≪≫ (ρ_ G)
  let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r b
  let σ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r b
  exact ⟨G ≫ i,
    ⟨Bicategory.whiskerLeftIso (G ≫ i) (TauCeti.Stack.twoFiberProduct.liftCompFst r b t l e).symm ≪≫
      (α_ (G ≫ i) F π).symm ≪≫ Bicategory.whiskerRightIso j π ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst r b x y c⟩,
    ⟨Bicategory.whiskerLeftIso (G ≫ i) (TauCeti.Stack.twoFiberProduct.liftCompSnd r b t l e).symm ≪≫
      (α_ (G ≫ i) F σ).symm ≪≫ Bicategory.whiskerRightIso j σ ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd r b x y c⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_cartesian_lift_of_outer {X P U : Scheme.{u}} {Z E : StackInGroupoids.{u}}
    (g : X ⟶ P) (π : Z.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (ρ : E.toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) (φ : Z.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (h : IsTwoCartesian π φ (schemeStackMap g) ρ)
    (r : (schemeStack U).toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor)
    (e : r ≫ ρ ≅ a)
    (he : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) r)
    {V : Scheme.{u}}
    (x : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (k : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (h₁ : IsTwoCartesian (A := schemeStack V) (B := schemeStack X)
      (C := schemeStack U) (D := schemeStack P) x k (schemeStackMap g) (r ≫ ρ)) :
    ∃ (s : (schemeStack V).toSchPseudofunctor ⟶ Z.toSchPseudofunctor),
      Nonempty (k ≫ r ≅ s ≫ φ) ∧
      IsRepresentableWith (HoldsViaSome @Etale) s ∧
      IsRepresentableWith (HoldsViaSome @Surjective) s ∧
      IsTwoCartesian (A := schemeStack V) (B := schemeStack X) (C := schemeStack U)
        (D := schemeStack P) (s ≫ π) k (schemeStackMap g) a := by
  obtain ⟨c, -⟩ := h₁.exists_lift_isEquivalence
  obtain ⟨s, ⟨j⟩, ⟨i⟩⟩ := isTwoCartesian_lift_over_scheme h x (k ≫ r)
    (c ≪≫ (α_ k r ρ).symm)
  have h₂ := isTwoCartesian_of_iso_top_bot j.symm (Iso.refl (r ≫ ρ)) h₁
  have h₃ := isTwoCartesian_paste_cancel_scheme P (topL := s) (botL := r) rfl rfl h h₂ i
  exact ⟨s, ⟨i.symm⟩, isRepresentableWith_fst_of_isTwoCartesian h₃ he,
    isRepresentableWith_fst_of_isTwoCartesian h₃ hs,
    isTwoCartesian_of_iso_top_bot (Iso.refl _) e h₂⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_cartesian_scheme_refinement {X P U : Scheme.{u}} {Z E : StackInGroupoids.{u}}
    (g : X ⟶ P) (π : Z.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (ρ : E.toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) (φ : Z.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (h : IsTwoCartesian π φ (schemeStackMap g) ρ)
    (r : (schemeStack U).toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor)
    (e : r ≫ ρ ≅ a)
    (he : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) r) :
    ∃ (V : Scheme.{u}) (k : V ⟶ U) (s : (schemeStack V).toSchPseudofunctor ⟶ Z.toSchPseudofunctor),
      Nonempty (schemeStackMap k ≫ r ≅ s ≫ φ) ∧
      IsRepresentableWith (HoldsViaSome @Etale) s ∧
      IsRepresentableWith (HoldsViaSome @Surjective) s ∧
      IsTwoCartesian (A := schemeStack V) (B := schemeStack X) (C := schemeStack U) (D := schemeStack P) (s ≫ π) (schemeStackMap k) (schemeStackMap g) a := by
  let f : U ⟶ P := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj P) a)
  have hf : schemeStackMap f = a := schemeStackMap_preimage_homOfStrongTrans a
  let k := pullback.snd g f
  let x : (schemeStack (pullback g f)).toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor := schemeStackMap (pullback.fst g f)
  have h₀ := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback g f)
  have h₁ := isTwoCartesian_of_iso_top_bot (Iso.refl x) (eqToIso hf ≪≫ e.symm) h₀
  exact ⟨_, k, exists_cartesian_lift_of_outer g π ρ φ h r a e he hs x (schemeStackMap k) h₁⟩

end HodgeAtoms.Stack
