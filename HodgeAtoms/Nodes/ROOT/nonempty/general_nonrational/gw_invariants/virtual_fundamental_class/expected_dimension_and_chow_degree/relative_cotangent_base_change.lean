module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas.is_algebraic_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.def.stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:arg =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The second projection `p_U : X ×_B U ⟶ U` of the 2-fibre product of a morphism of stacks
in groupoids `f : X ⟶ B` along a smooth atlas `a` of `B`. This is a transparent abbreviation
so that the presentation structures on `p_U` share one elaboration of its type. -/
noncomputable abbrev baseChangeSnd {X B : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X B) (a : SmoothAtlas B.toSchPseudofunctor) :
    StackInGroupoids.Hom (twoFibreProductStack f a.map) (schemeStack a.U) :=
  TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a.map

/-- The identity morphism of the stack of a scheme is a smooth atlas of it. -/
noncomputable def schemeStackSmoothAtlas (U : Scheme.{u}) :
    SmoothAtlas (schemeStack U).toSchPseudofunctor where
  U := U
  map := Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor
  isSmooth := isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
    (P := @AlgebraicGeometry.Smooth)
    (fun _ => inferInstance)
    (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack U))
  isSurjective := isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
    (P := @AlgebraicGeometry.Surjective)
    (fun _ => inferInstance)
    (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack U))

/-- The stack of a scheme is an algebraic stack. -/
theorem schemeStack_isAlgebraicStack (U : Scheme.{u}) :
    IsAlgebraicStack (schemeStack U) :=
  SmoothAtlas.isAlgebraicStack (schemeStack U) (schemeStackSmoothAtlas U)

/-- The structure map of a smooth atlas is representable by algebraic spaces with the property
always true. -/
theorem smoothAtlas_map_isRepresentableWith_true {B : StackInGroupoids.{u}}
    (a : SmoothAtlas B.toSchPseudofunctor) :
    IsRepresentableWith (fun _ _ _ => True) a.map := by
  obtain ⟨h1, h2, h⟩ := a.isSmooth
  exact ⟨h1, h2, fun T t => let ⟨R, _⟩ := h T t; ⟨R, trivial⟩⟩

/-- The 2-fibre product of a Deligne–Mumford stack along a smooth atlas of the target is again
Deligne–Mumford. -/
theorem twoFibreProductStack_isDeligneMumford_smoothAtlas
    {X B : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (f : StackInGroupoids.Hom X B) (a : SmoothAtlas B.toSchPseudofunctor) :
    IsDeligneMumford (twoFibreProductStack f a.map) :=
  twoFibreProductStack_isDeligneMumford f a.map hX (SmoothAtlas.isAlgebraicStack B a)
    (schemeStack_isAlgebraicStack a.U) (smoothAtlas_map_isRepresentableWith_true a)

/-- The canonical square of the 2-fibre product of stacks in groupoids is objectwise
2-cartesian. -/
theorem twoFibreProductStack_square_isEquivalence
    {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Z Y)
    (T : Scheme.{u}) :
    ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (p.app ⟨op T⟩).toFunctor (q.app ⟨op T⟩).toFunctor
      ((twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩)).obj
      ({ fst := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q).app ⟨op T⟩ |>.toFunctor
         snd := (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q).app ⟨op T⟩ |>.toFunctor
         iso := Cat.Hom.toNatIso
           { hom := (twoFibreProductComm.{u, u + 1} p q).hom.as.app ⟨op T⟩
             inv := (twoFibreProductComm.{u, u + 1} p q).inv.as.app ⟨op T⟩
             hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩)
               (twoFibreProductComm.{u, u + 1} p q).hom_inv_id
             inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩)
               (twoFibreProductComm.{u, u + 1} p q).inv_hom_id } } :
        CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
          (p.app ⟨op T⟩).toFunctor (q.app ⟨op T⟩).toFunctor
          ((twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence := by
  change (Functor.id _).IsEquivalence
  infer_instance

/-- Flat base change of the relative cotangent object along a smooth atlas: for a morphism
`f : X ⟶ B` from a Deligne–Mumford stack `X` with a relative cotangent presentation `A`, and a
smooth atlas `a` of `B`, the base-changed morphism `p_U : X ×_B U ⟶ U` admits a relative
cotangent presentation `A_U` whose cotangent object is canonically isomorphic to the derived
pullback of the cotangent object of `A` along `X ×_B U ⟶ X`. -/
theorem relativeDmCotangentPresentation_baseChange
    {X B : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (f : StackInGroupoids.Hom X B) (A : RelativeDmCotangentPresentation f)
    (a : SmoothAtlas B.toSchPseudofunctor)
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [locXU : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (EtaleRing (twoFibreProductStack f a.map)))] :
    ∃ A_U : RelativeDmCotangentPresentation (baseChangeSnd f a),
      IsIso (@RelativeDmCotangentDescent X B (twoFibreProductStack f a.map) (schemeStack a.U)
        hX (twoFibreProductStack_isDeligneMumford_smoothAtlas hX f a)
        (SmoothAtlas.isAlgebraicStack B a) (schemeStack_isAlgebraicStack a.U)
        f (baseChangeSnd f a)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a.map) a.map
        (twoFibreProductComm.{u, u + 1} f a.map) A A_U locX locXU).val := by
  let aU := schemeStackSmoothAtlas a.U
  let hB : IsAlgebraicStack B := SmoothAtlas.isAlgebraicStack B a
  let hU : IsAlgebraicStack (schemeStack a.U) := schemeStack_isAlgebraicStack a.U
  let hX_U : IsDeligneMumford (twoFibreProductStack f a.map) :=
    twoFibreProductStack_isDeligneMumford_smoothAtlas hX f a
  have hrep := smoothAtlas_map_isRepresentableWith_true a
  have hflat : IsFlatMorphismDMStacks a.map ∨
      IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) a.map :=
    Or.inr (isRepresentableWith_flat_of_smooth a.isSmooth)
  have hcart : ∀ T : Scheme.{u},
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨op T⟩).toFunctor (a.map.app ⟨op T⟩).toFunctor
        ((twoFibreProductStack f a.map).toSchPseudofunctor.obj ⟨op T⟩)).obj
        ({ fst := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a.map).app ⟨op T⟩ |>.toFunctor
           snd := (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a.map).app ⟨op T⟩ |>.toFunctor
           iso := Cat.Hom.toNatIso
             { hom := (twoFibreProductComm.{u, u + 1} f a.map).hom.as.app ⟨op T⟩
               inv := (twoFibreProductComm.{u, u + 1} f a.map).inv.as.app ⟨op T⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩)
                 (twoFibreProductComm.{u, u + 1} f a.map).hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩)
                 (twoFibreProductComm.{u, u + 1} f a.map).inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (f.app ⟨op T⟩).toFunctor (a.map.app ⟨op T⟩).toFunctor
            ((twoFibreProductStack f a.map).toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence :=
    fun T => twoFibreProductStack_square_isEquivalence f a.map T
  let A_U : RelativeDmCotangentPresentation (baseChangeSnd f a) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hX_U hU aU
  refine ⟨A_U, ?_⟩
  exact HodgeAtoms.stackCotangentFlatBaseChange_comparison_iso
    hX hX_U hB hU f (baseChangeSnd f a) a.map
    hrep (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a.map)
    (twoFibreProductComm.{u, u + 1} f a.map) hflat hcart A A_U locX locXU

end HodgeAtoms.Stack
