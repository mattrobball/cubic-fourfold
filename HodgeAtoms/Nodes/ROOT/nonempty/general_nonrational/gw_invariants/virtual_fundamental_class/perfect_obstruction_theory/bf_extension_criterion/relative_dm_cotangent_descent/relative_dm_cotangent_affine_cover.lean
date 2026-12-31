module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "schMap" => HodgeAtoms.Stack.ofPresheafHom

/-- Over every affine open of the target atlas take an affine étale covering of the
base change of `A`. The two lifts use the same projections and the same square.
The composites to `A` are a smooth jointly surjective family. -/
@[blueprint "relative_dm_cotangent_affine_cover"]
structure RelativeDmCotangentAffineCover
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) {A : Scheme.{u}}
    (a : (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor) where
  /-- Index set over each affine open of the target atlas. -/
  I : {V : P.base.U.Opens // IsAffineOpen V} → Type (u + 1)
  /-- Affine source schemes. -/
  W : ∀ V, I V → Scheme.{u}
  affine : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : I V), IsAffine (W V j)
  p : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : I V), W V j ⟶ A
  t : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : I V), W V j ⟶ V.val.toScheme
  square : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : I V),
    (schMap (yoneda.map (p V j)) ≫ a) ≫ f ≅
      schMap (yoneda.map (t V j)) ≫ (schMap (yoneda.map V.val.ι) ≫ P.base.map)
  smoothBase : ∀ V : {V : P.base.U.Opens // IsAffineOpen V},
    IsRepresentableWith (HoldsViaSome @Smooth) (schMap (yoneda.map V.val.ι) ≫ P.base.map)
  /-- The map into the 2-fibre product over the chosen affine representative. -/
  etale : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : I V), IsRepresentableWith (HoldsViaSome @Etale)
    (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (a ≫ f) (schMap (yoneda.map V.val.ι) ≫ P.base.map)
      (schMap (yoneda.map (p V j))) (schMap (yoneda.map (t V j)))
      ((Bicategory.associator (schMap (yoneda.map (p V j))) a f).symm ≪≫ square V j))
  /-- Every test map to the fibre product factors locally through one of the charts. -/
  cover : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (T : Scheme.{u})
    (b : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (a ≫ f)
        (schMap (yoneda.map V.val.ι) ≫ P.base.map)) (x : T),
    ∃ (j : I V) (D : Scheme.{u}) (d : D ⟶ T) (y : D) (w : D ⟶ W V j),
      Etale d ∧ d y = x ∧ Nonempty (schMap (yoneda.map d) ≫ b ≅
        schMap (yoneda.map w) ≫
          TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (a ≫ f) (schMap (yoneda.map V.val.ι) ≫ P.base.map)
            (schMap (yoneda.map (p V j))) (schMap (yoneda.map (t V j)))
            ((Bicategory.associator (schMap (yoneda.map (p V j))) a f).symm ≪≫ square V j))
  /-- The chart into the base change of `X` used for the cotangent comparison. -/
  etaleX : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : I V), IsRepresentableWith (HoldsViaSome @Etale)
    (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (schMap (yoneda.map V.val.ι) ≫ P.base.map)
      (schMap (yoneda.map (p V j)) ≫ a) (schMap (yoneda.map (t V j))) (square V j))
  smooth : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : I V), Smooth (p V j)
  jointlySurjective : ∀ x : A,
    ∃ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : I V) (y : W V j), p V j y = x

end HodgeAtoms.Stack
