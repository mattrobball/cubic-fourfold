module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_automorphism
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia_public.quotientLabelledInertia_exists
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition_public.smoothDerivedRestrictionComposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.EquivariantQcohDerivedCategory
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import Mathlib.GroupTheory.Complement
public import TauCeti.CategoryTheory.Comma.Over

public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

namespace HodgeAtoms

universe u




set_option warn.classDefReducibility false in

set_option backward.isDefEq.respectTransparency true in
/-- The functor from D_qc([Y/T]) to D(Y), given by inclusion into D([Y/T]) followed by
derived pullback along the representable smooth quotient atlas Y ⟶ [Y/T]. -/
def splitTorusQuotientPullback {S : Scheme.{u}} (r : ℕ)
    {Y : FppfSliceStack S}
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (Q : CoherentStackActionQuotient A)
    (hQ : IsAlgebraicStack
      (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth)
      (coherentStackQuotientAtlas (splitTorusOver S (ULift.{u} (Fin r))) Q).left) :
    EquivariantQcohDerivedCategory (splitTorusOver S (ULift.{u} (Fin r))) Q hQ ⥤
      DerivedCategory.{u + 1}
        (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :=
  let X := (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
  let Z := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
  let q := (coherentStackQuotientAtlas (splitTorusOver S (ULift.{u} (Fin r))) Q).left
  (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).ι ⋙
    @smoothAtlasDerivedRestriction X Z q hq hY (smallEtaleHasDerivedCategory X)

/-- The projection-to-action descent maps are conjugate to the quotient-labelled action
via the comparison with restriction along the composite. -/
def QuotientDescentMatchesLabel {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A)
    (hQ : IsAlgebraicStack
      (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth)
      (coherentStackQuotientAtlas (splitTorusOver S (ULift.{u} (Fin r))) Q).left)
    (pullback : EquivariantQcohDerivedCategory (splitTorusOver S (ULift.{u} (Fin r))) Q hQ ⥤
      DerivedCategory.{u + 1}
        (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (pullback_eq : pullback = splitTorusQuotientPullback r hY Q hQ hq) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let X := YOver.X
    let Z := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
    let P := (groupSchemeActionProduct T.X YOver).X
    let hP := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := (coherentStackQuotientAtlas T Q).left
    let p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor T.X YOver
    let Lp := dmStackDerivedPullback p hY hP
    let La := dmStackDerivedPullback (trivialDmStackGroupAction T Y).smul hY hP
    IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q) →
      (∀ E : EquivariantQcohDerivedCategory T Q hQ,
        Lp.obj (pullback.obj E) ≅ La.obj (pullback.obj E)) → Prop :=
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let X := YOver.X
    let Z := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
    let P := (groupSchemeActionProduct T.X YOver).X
    let hP := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := (coherentStackQuotientAtlas T Q).left
    let p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor T.X YOver
    fun hpq descentIso =>
      let label := (quotientLabelledInertia_exists T triv Q).choose_spec.choose_spec.choose
      let θ := smoothDerivedRestrictionAutomorphism hpq hP label
      let κ := smoothDerivedRestrictionComposition p q hq hpq hY hP
      let Lp := dmStackDerivedPullback p hY hP
      let a := (trivialDmStackGroupAction T Y).smul
      let e : a = p := private_decl% (trivialDmStackGroupAction_smul_eq_proj T Y)
      ∀ E : EquivariantQcohDerivedCategory T Q hQ,
        let K := pullback.obj E
        let α := descentIso E ≪≫
          dmStackDerivedPullbackEqualityAppIso a p e hY hP K
        let cmp := eqToHom (congrArg (fun F => Lp.obj (F.obj E)) pullback_eq) ≫
          κ.app E.obj
        IsIso cmp ∧ α.hom ≫ cmp = cmp ≫ θ.hom.app E.obj



end HodgeAtoms
