module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.groupSchemeActionTriple_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.splitTorusQuotientPullback

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

namespace HodgeAtoms

universe u






set_option backward.isDefEq.respectTransparency true in
/-- For a split torus `T` over `S`, a Deligne–Mumford stack `Y` over `S` with coherent action
`A`, a coherent trivialization `triv` of that action, and an algebraic quotient `Q`, the smooth
derived pullback from `D_qc(Q)` to `D(Y)` together with action-groupoid descent data on `Y`.
Under the atlas restriction comparison the descent agrees with the labelled automorphism
of the quotient groupoid determined by `triv`. -/
structure QuotientDerivedPullbackDescentData {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A)
    (hQ : IsAlgebraicStack
      (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X) where
  /-- The quotient map `Y ⟶ [Y/T]` is representable smooth, so every étale chart of `Y`
  composes with it to a smooth chart of `[Y/T]`. -/
  quotientMap_isSmooth :
    IsRepresentableWith (HoldsViaSome @Smooth) (coherentStackQuotientAtlas (splitTorusOver S (ULift.{u} (Fin r))) Q).left
  /-- The composite `T ×_S Y ⟶ Y ⟶ Q` is representable smooth. -/
  projectionQuotientMap_isSmooth :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let X := YOver.X
    let Z := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
    let P := (groupSchemeActionProduct T.X YOver).X
    let q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := (coherentStackQuotientAtlas T Q).left
    let p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor T.X YOver
    IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q)
  /-- The derived pullback functor `Lq^* : D_qc([Y/T]) ⥤ D(Y)`. -/
  pullback :
    EquivariantQcohDerivedCategory (splitTorusOver S (ULift.{u} (Fin r))) Q hQ ⥤
      DerivedCategory.{u + 1}
        (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
  /-- Pullback is restriction along the quotient atlas, on the quasi-coherent full subcategory. -/
  pullback_eq : pullback = splitTorusQuotientPullback r hY Q hQ quotientMap_isSmooth
  /-- For each `E`, its pullback carries an isomorphism from pullback along the projection
  `T ×_S Y ⟶ Y` to pullback along the action map for the trivial action on `Y`. The isomorphism
  satisfies the unit diagram on `Y` and the cocycle diagram on `(T ×_S T) ×_S Y`, with the
  multiplication pullback equal to the two successive group-projection pullbacks. -/
  descent :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hProd := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hDerivedProd := smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X YOver).X
    let hTriple := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let hDerivedTriple := smallEtaleHasDerivedCategory (tripDom (S := S) (G := T.X) YOver.toBase)
    ∀ E : EquivariantQcohDerivedCategory T Q hQ,
      EquivariantActionGroupoidDescent S T.X hY (trivialDmStackGroupAction T Y)
        (pullback.obj E) hProd hDerivedProd hTriple hDerivedTriple
  /-- These descent isomorphisms are natural in `E`: every morphism in `D_qc(Q)` commutes with
  the projection/action comparison. -/
  descent_natural :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    ∀ {E₁ E₂ : EquivariantQcohDerivedCategory T Q hQ} (f : E₁ ⟶ E₂),
      IsEquivariantDerivedHom hY (trivialDmStackGroupAction T Y) (descent E₁) (descent E₂)
        (pullback.map f)
  /-- Under the invertible restriction comparison, descent is the action of the quotient
  automorphism labelled by the coherent trivialization. -/
  descent_compatibility :
    QuotientDescentMatchesLabel r Y hY triv Q hQ quotientMap_isSmooth pullback pullback_eq
      projectionQuotientMap_isSmooth (fun E => (descent E).descentIso)


end HodgeAtoms
