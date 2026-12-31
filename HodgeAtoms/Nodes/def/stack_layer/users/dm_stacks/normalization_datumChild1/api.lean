module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `normalizationFieldPullback`: the predicate is the
conjunction of `sourceWhole` being whole, `birationalOpenMap` being a
representable open immersion of separated finite-type Deligne-Mumford stacks
(`dmStackOpenImmersion`), a dense-range continuous map of point spaces induced
by `birationalOpenMap` and compatible with scheme-valued points, the second
projection being a fibrewise equivalence, and the complete compatible etale
atlas datum: representable etale and surjective via some presentation
`U`-to-fibre-product morphism, representable etale `T`-morphisms, the four
modification compatibilities with both fibre-product projections and both
selected coarse-space maps, and the field-isomorphism pullback equation. -/
theorem normalizationFieldPullback_eq {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X)
    (source : StackOver B) (sourceWhole : IntegralClosedSubstack source)
    (nu : StackOver.Hom source (W.W.toStackOver X))
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (fieldIso : substackFunctionField X W ≃+* substackFunctionField source sourceWhole) :
    normalizationFieldPullback X W source sourceWhole nu birationalOpen birationalOpenMap
        fieldIso =
      (let AW := selectedCoarseDenseAffineOpen X W
      let AS := selectedCoarseDenseAffineOpen source sourceWhole
      letI : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
      letI : AlgebraicGeometry.IsIntegral AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties source sourceWhole).2.2
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
        dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      sourceWhole.W.objects.prop = ⊤ ∧
        dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap ∧
        (∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
            dmFiniteTypeProperStacks.points W.W.toStack,
          Continuous f ∧
            (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
              f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
                dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                  (t.vcomp birationalOpenMap.left) s) ∧
            DenseRange f) ∧
        StackInGroupoids.Hom.IsFiberwiseEquiv
          (X := twoFibreProductStack nu.left birationalOpenMap.left)
          (Y := birationalOpen.X)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nu.left birationalOpenMap.left) ∧
        ∃ (U T : Scheme.{u}) (a : T ⟶ U) (i : T ⟶ AS.2.2.1) (g : T ⟶ AW.2.2.1)
        (_hT : AlgebraicGeometry.IsIntegral T) (_hiDom : IsDominant i) (_hgDom : IsDominant g)
        (tProd : (schemeStack U).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} nu.left birationalOpenMap.left))
        (_hEt : IsRepresentableWith (HoldsViaSome @Etale) tProd)
        (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) tProd)
        (tOpen : StackInGroupoids.Hom (schemeStack T) birationalOpen.X)
        (tS : StackInGroupoids.Hom (schemeStack T) sourceWhole.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) tOpen ∧
            IsRepresentableWith (HoldsViaSome @Etale) tS ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
              ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
                (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nu.left birationalOpenMap.left))) tOpen) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
              (tS.vcomp (ClosedSubstack.inclusionOver source sourceWhole.W).left)
              ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
                (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} nu.left birationalOpenMap.left)))) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
              (tOpen.vcomp (birationalOpenMap.left.vcomp AW.2.1.left))
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g ≫ AW.2.2.2.1))) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
              (tS.vcomp AS.2.1.left)
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i ≫ AS.2.2.2.1))) ∧
          ∀ x : AW.2.2.1.functionField,
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (fieldIso x) =
              (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) x) := by
  unfold normalizationFieldPullback
  rfl

end HodgeAtoms.Stack.IntegralSubstack
