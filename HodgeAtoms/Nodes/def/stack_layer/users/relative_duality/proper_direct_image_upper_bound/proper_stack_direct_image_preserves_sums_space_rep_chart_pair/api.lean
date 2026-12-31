module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A space representation `R` of `X ×_S h_T` gives an étale chart of `X` on the representing
space with a cartesian section pair over the chart of `S` defined by `t`, whose space map is
`R.toBase` and whose 2-cell at a point is the inverse of the structure isomorphism of the
represented object. -/
@[blueprint "stack_proper_direct_image_space_rep_chart_pair_explicit"]
theorem stackProperDirectImageSpaceRepChartPair_explicit {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t) :
    ∃ (v : (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor.StrongTrans
        X.toSchPseudofunctor)
      (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
      (c : @Iso ((ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor ⟶
            S.toSchPseudofunctor)
          (Pseudofunctor.StrongTrans.homCategory
            (F := (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor)
            (G := S.toSchPseudofunctor))
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom R.toBase) t)
          (Pseudofunctor.StrongTrans.vcomp v f)),
      (∀ (B : Scheme.{u}ᵒᵖ) (y : R.space.obj B),
        ∃ (e₁ : (R.objOf y).snd =
              ((HodgeAtoms.Stack.ofPresheafHom R.toBase).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk y)))
          (e₂ : (R.objOf y).fst = (v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))),
          (c.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
            (t.app ⟨B⟩).toFunctor.map (eqToHom e₁.symm) ≫ (R.objOf y).iso.inv ≫
              (f.app ⟨B⟩).toFunctor.map (eqToHom e₂)) ∧
      ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        Function.Bijective
          (fun a : W ⟶ ⟨⟨R.space, R.isAlgebraicSpace⟩, v, hv⟩ =>
            (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj T, t, ht⟩ hS hX).map a.op
              ⟨ObjectProperty.homMk R.toBase, c⟩) := by
  refine ⟨_, (spaceRepChartObj f t ht R).isEtale, (spaceRepChartPair hX hS f t ht R).2,
    fun B y => ?_, spaceRepChartPair_cartesian hX hS f t ht R⟩
  have e₁ : (R.objOf y).snd =
      ((HodgeAtoms.Stack.ofPresheafHom R.toBase).app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk y)) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) B).injective
    rw [R.objOf_snd, objEquiv_schemePt]
    rfl
  have e₂ : (R.objOf y).fst =
      ((spaceRepChartObj f t ht R).v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y)) := by
    rfl
  refine ⟨e₁, e₂, ?_⟩
  rw [spaceRepChartPair_snd]
  have h₁ : (t.app ⟨B⟩).toFunctor.map (eqToHom e₁.symm) =
      (t.app ⟨B⟩).toFunctor.map (𝟙 ((R.objOf y).snd)) := by
    exact congrArg _ Discrete.hom_eq
  have h₂ : (f.app ⟨B⟩).toFunctor.map (eqToHom e₂) = 𝟙 _ := (f.app ⟨B⟩).toFunctor.map_id _
  rw [h₁, h₂]
  erw [(t.app ⟨B⟩).toFunctor.map_id, Category.id_comp, Category.comp_id]

/-- The chart of `X` given by a space representation is the first projection of the 2-fibre
product, and it carries a cartesian section pair over the chart of `S`. -/
theorem stackProperDirectImageSpaceRepChartPair_projection {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t) :
    ∃ (hv : IsRepresentableWith (HoldsViaSome @Etale)
        (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t) :
          (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor.StrongTrans
            X.toSchPseudofunctor))
      (c : @Iso ((ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor ⟶
            S.toSchPseudofunctor)
          (Pseudofunctor.StrongTrans.homCategory
            (F := (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor)
            (G := S.toSchPseudofunctor))
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom R.toBase) t)
          (Pseudofunctor.StrongTrans.vcomp
            (R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) f)),
      ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        Function.Bijective
          (fun a : W ⟶ ⟨⟨R.space, R.isAlgebraicSpace⟩,
              R.bicategoricalEquivalence.hom.vcomp
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t), hv⟩ =>
            (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj T, t, ht⟩ hS hX).map a.op
              ⟨ObjectProperty.homMk R.toBase, c⟩) :=
  ⟨(spaceRepChartObj f t ht R).isEtale, (spaceRepChartPair hX hS f t ht R).2,
    spaceRepChartPair_cartesian hX hS f t ht R⟩

end HodgeAtoms.Stack
