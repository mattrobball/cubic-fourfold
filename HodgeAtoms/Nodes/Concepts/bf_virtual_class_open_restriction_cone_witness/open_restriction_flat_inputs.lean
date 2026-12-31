module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The identity morphism of a stack in groupoids is representable by algebraic spaces with
flat projections. -/
theorem identity_isRepresentableWith_flat {X : StackInGroupoids.{u}} :
    IsRepresentableWith (HoldsViaSome @Flat) (𝟙 X.toSchPseudofunctor) := by
  refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 X)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id _) _ ?_
  intro T
  refine ⟨⟨T, 𝟙 (yoneda.obj T), TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩
  have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by
    simp
  rw [hid]
  exact inferInstanceAs (Flat (𝟙 T))

/-- For a representable open immersion `j : U → X` over a stack `B`, the lift of `j` to the
two-fibre product of `p : X → B` with the identity of `B` is representable by algebraic spaces
with étale projections. -/
theorem openRestriction_twoFiberProduct_lift_isRepresentableWith_etale
    {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X B) (pU : StackOver.Hom U B) (j : StackOver.Hom U X)
    (openImmersion : representableOpenImmersion X.X.toSchPseudofunctor
      U.X.toSchPseudofunctor j.left)
    (e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X)) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p.left
        (𝟙 B.X : StackInGroupoids.Hom B.X B.X) j.left pU.left e) := by
  have hj_etale : IsRepresentableWith (HoldsViaSome @Etale) j.left := by
    refine ⟨openImmersion.1, openImmersion.2.1, fun T t => ?_⟩
    obtain ⟨R, U₀, eU, hOpen⟩ := openImmersion.2.2 T t
    refine ⟨R, ⟨U₀, eU.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso eU.inv⟩, ?_⟩
    have : IsOpenImmersion (yoneda.preimage (eU.inv ≫ R.toBase)) := hOpen
    change Etale (yoneda.preimage (eU.inv ≫ R.toBase))
    infer_instance
  let β : (StackOver.toOver B).left.toSchPseudofunctor ⟶
      (StackOver.toOver B).left.toSchPseudofunctor :=
    (𝟙 B.X : StackInGroupoids.Hom B.X B.X)
  let lift := TauCeti.Stack.twoFiberProduct.lift.{1, 0} p.left β j.left pU.left e
  let fst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p.left β
  have hβ (b : Scheme.{0}ᵒᵖ) : (β.app ⟨b⟩).toFunctor.IsEquivalence := by
    change (Pseudofunctor.StrongTrans.id
      (StackOver.toOver B).left.toSchPseudofunctor).app ⟨b⟩ |>.toFunctor.IsEquivalence
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff
      (Pseudofunctor.StrongTrans.id
        (StackOver.toOver B).left.toSchPseudofunctor)).mp
        (StackInGroupoids.Hom.isFiberwiseEquiv_id (StackOver.toOver B).left) b.unop
  have hfst (a : LocallyDiscrete Scheme.{0}ᵒᵖ) : (fst.app a).toFunctor.IsEquivalence := by
    rcases a with ⟨b⟩
    letI hinst : (β.app ⟨b⟩).toFunctor.IsEquivalence := hβ b
    dsimp only [fst]
    rw [TauCeti.Stack.twoFiberProduct.fst_app_toFunctor]
    exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_π₁ _ _
  let eEquiv : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{1, 0} p.left β) X.X.toSchPseudofunctor :=
    @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ fst hfst
  have hliftfst : IsRepresentableWith (HoldsViaSome @Etale) (lift.vcomp fst) := by
    refine isRepresentableWith_of_iso ?_ hj_etale
    exact (TauCeti.Stack.twoFiberProduct.liftCompFst p.left β j.left pU.left e).symm
  have htarget : IsRepresentableWith (HoldsViaSome @Etale) (lift.vcomp eEquiv.hom) := by
    have hh : eEquiv.hom = fst := rfl
    rw [hh]
    exact hliftfst
  exact (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale) eEquiv lift).mpr
    htarget

end HodgeAtoms.Stack
