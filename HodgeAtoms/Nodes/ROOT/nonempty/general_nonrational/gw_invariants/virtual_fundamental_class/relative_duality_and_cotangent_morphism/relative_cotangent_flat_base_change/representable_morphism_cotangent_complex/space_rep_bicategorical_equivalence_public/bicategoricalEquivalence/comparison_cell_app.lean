module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The component at a point `x` over a test scheme `b` of the comparison 2-cell of a space
representation `R` of `F' ×_G h_T` along composites `a ≫ f` and `b ≫ g` (the associator,
the forward transformation of the bicategorical equivalence of `R` whiskered with the
commutation modification, and the inverse associator) is the structure isomorphism of the
object `R` attaches to `x`. -/
@[blueprint "space_rep_comparison_cell_app"]
theorem SpaceRep.comparisonCell_app {F' F G Z : SchPseudofunctor.{u}}
    (a : F' ⟶ F) (f : F ⟶ G) {T : Scheme.{u}} (b : (schemeStack T).toSchPseudofunctor ⟶ Z)
    (g : Z ⟶ G) (R : SpaceRep (a.vcomp f) (b.vcomp g)) (c : Scheme.{u}ᵒᵖ)
    (x : ULift.{u + 1} (Discrete (R.space.obj c))) :
    (((α_ R.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a) f) ≪≫
        Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
          ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g)) a f) ≪≫
            twoFibreProductComm.{u, u + 1} (a.vcomp f) (b.vcomp g) ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g))
                b g).symm) ≪≫
        (α_ R.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b)
            g).symm).hom.as.app ⟨c⟩).toNatTrans.app x =
      ((R.equiv c).obj x).iso.hom := by
  change 𝟙 _ ≫ (𝟙 _ ≫ ((R.equiv c).obj x).iso.hom ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
