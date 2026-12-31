module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structurePresheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.comm_ring_universe_lift
import Mathlib.Algebra.Category.Ring.Colimits

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- A chart-lift is affine exactly when its etale chart is affine and its total-site object
is isomorphic, as an algebraic space, to an affine scheme. -/
theorem isAffineChartLift_iff {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    (k : ChartLift hS f hf a p) :
    IsAffineChartLift hS f hf a k ↔
      IsAffineEtaleObject k.V ∧ ∃ A : AlgebraicGeometry.Scheme.{u},
        AlgebraicGeometry.IsAffine A ∧
        Nonempty ((SimplicialSpaceEtaleSite.source).obj k.U ≅ AlgSpace.ofScheme.obj A) := by
  rfl

/-- The component of the chart-lift comparison at a chart-lift is smooth exactly when
pullback of global functions along its lift is smooth. -/
theorem chartLiftMap_app_smooth_iff {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    (k : ChartLift hS f hf a p) :
    RingHom.Smooth ((chartLiftMap hS f hf a p).app k).hom ↔
      RingHom.Smooth (globalFunctionsMap k.lift.liftedMap.hom) :=
  Iff.rfl

/-- At a fixed chart-lift, a function in its source ring is represented by a function
on its étale chart, and unit-ness of the comparison pullback along the lift and of
restrictions along chart-lift morphisms is detected by the corresponding pullbacks
of the representing function. -/
theorem chartLiftSourceDiagram_map_and_lift_apply {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    (k : ChartLift hS f hf a p) (x : (chartLiftSourceDiagram hS f hf a p).obj k) :
    ∃ y : globalFunctions k.V.V.obj,
      (IsUnit (((chartLiftMap hS f hf a p).app k).hom x) ↔
        IsUnit (globalFunctionsMap k.lift.liftedMap.hom y)) ∧
      (∀ (l : ChartLift hS f hf a p) (g : k ⟶ l),
        IsUnit (((chartLiftSourceDiagram hS f hf a p).map g).hom x) ↔
          IsUnit (globalFunctionsMap g.etale.φ.hom y)) :=
  ⟨x, Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Under finality, the target colimit is the presheaf fiber. Precomposing each leg
with the comparison is pullback to the total-site chart followed by its germ. -/
theorem chartLiftTargetDiagram_presheafFiber (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))
    [Functor.Final (chartLiftFunctor hS f hf a p)] :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let P := SimplicialSpaceEtaleSite.structurePresheaf D ⋙ commRingUniverseLift.{0, u + 1}
    ∃ (j : ∀ k : ChartLift hS f hf a p, CommRingCat.of (globalFunctions k.V.V.obj) =
          (chartLiftSourceDiagram hS f hf a p).obj k)
      (e : colimit (chartLiftTargetDiagram hS f hf a p) ≅ p.presheafFiber.obj P),
      ∀ k : ChartLift hS f hf a p,
        eqToHom (j k) ≫ (chartLiftMap hS f hf a p).app k ≫
          colimit.ι (chartLiftTargetDiagram hS f hf a p) k ≫ e.hom =
        CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
          (globalFunctionsMap k.lift.liftedMap.hom)) ≫ p.toPresheafFiber k.U k.x P := by
  intro D P
  let L := chartLiftFunctor hS f hf a p
  let G := (Functor.Elements.π p.fiber).op ⋙ P
  let η : chartLiftTargetDiagram hS f hf a p ≅ L ⋙ G :=
    NatIso.ofComponents (fun k =>
      (ULift.ringEquiv.symm :
        globalFunctions k.U.obj.left.obj ≃+* ULift.{0} (globalFunctions k.U.obj.left.obj)).toCommRingCatIso)
      (by intro k l t; ext x; rfl)
  refine ⟨fun _ => rfl, HasColimit.isoOfNatIso η ≪≫ Functor.Final.colimitIso L G, ?_⟩
  intro k
  erw [Iso.trans_hom, HasColimit.ι_isoOfNatIso_hom_assoc η k,
    Functor.Final.ι_colimitIso_hom L G k]
  apply CommRingCat.hom_ext
  rfl

/-- The structure map of a chart of the total site with the default (etale) morphism
property is an etale morphism of algebraic spaces. -/
theorem simplicialSpaceEtaleSite_isEtaleSpaceHom_hom {C : Type v} [Category.{v} C]
    {Y : Cᵒᵖ ⥤ AlgSpace.{u}} (U : SimplicialSpaceEtaleSite Y @IsEtaleSpaceHom) :
    IsEtaleSpaceHom (ObjectProperty.FullSubcategory.obj U).hom :=
  SimplicialSpaceEtaleSite.property U

/-- Nontriviality of a chart-lift target ring is nontriviality of the ring of
global functions on the total-site chart. -/
theorem chartLiftTargetDiagram_obj_nontrivial_iff {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    (k : ChartLift hS f hf a p) :
    Nontrivial ((chartLiftTargetDiagram hS f hf a p).obj k) ↔
      Nontrivial (globalFunctions k.U.obj.left.obj) := by
  rfl

/-- The forgetful functor from chart-lifts to the opposite of the category of
elements of the fiber functor of the point sends a chart-lift to the opposite of
the element of the point over its total-site object. -/
theorem chartLiftFunctor_obj {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    (k : ChartLift hS f hf a p) :
    (chartLiftFunctor hS f hf a p).obj k =
      Opposite.op (Functor.elementsMk p.fiber k.U k.x) := by
  rfl

/-- Under the definition of the forgetful functor from chart-lifts to the opposite
of the category of elements of the fiber functor of the point (a chart-lift
morphism is sent to the opposite of the element morphism given by its site
component), two chart-lift morphisms with the same image under the functor have
the same site component. -/
theorem chartLiftFunctor_map {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    {k k' : ChartLift hS f hf a p} {h₁ h₂ : k ⟶ k'}
    (heq : (chartLiftFunctor hS f hf a p).map h₁ =
      (chartLiftFunctor hS f hf a p).map h₂) :
    h₁.g = h₂.g := by
  have h2cmp := congrArg (fun m => m.unop.hom) heq
  exact h2cmp

/-- Any morphism from the image of a chart-lift under `chartLiftFunctor` to an
element `d'` is, up to the identification of the constructed chart-lift's image
with `d'`, the image of a chart-lift morphism to a chart-lift over `d'`: keep
the étale chart of the given chart-lift, take its total-site object and point
element from `d'`, and restrict its lift along the site morphism underlying
the given morphism. -/
theorem chartLiftFunctor_exists_map_eq {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    (k : ChartLift hS f hf a p) (d' : (p.fiber.Elements)ᵒᵖ)
    (b : (chartLiftFunctor hS f hf a p).obj k ⟶ d') :
    ∃ (k' : ChartLift hS f hf a p) (t : k ⟶ k')
      (h : (chartLiftFunctor hS f hf a p).obj k' = d'),
      (chartLiftFunctor hS f hf a p).map t ≫ eqToHom h = b := by
  let W := d'.unop.obj
  let x := d'.unop.val
  let g : W ⟶ k.U := b.unop.hom
  let hp : p.fiber.map g x = k.x := b.unop.map_val
  let i : k.V ⟶ k.V := 𝟙 k.V
  let l := SimplicialSpaceEtaleSite.source.map g ≫ k.lift.liftedMap
  let sq : SimplicialSpaceEtaleSite.source.map g ≫ k.lift.liftedMap = l ≫ i.φ :=
    (Category.comp_id l).symm
  let baseIso := relativeCechEtaleAugmentationNaturality hS f hf a g ≪≫
    Bicategory.whiskerLeftIso
      (HodgeAtoms.Stack.ofPresheafHom (SimplicialSpaceEtaleSite.source.map g).hom)
      k.lift.comparison ≪≫ (Bicategory.associator _ _ _).symm
  let transport := Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom l.hom) i.iso ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso
      (show (HodgeAtoms.Stack.ofPresheafHom l.hom ≫
            HodgeAtoms.Stack.ofPresheafHom i.φ.hom) ≅
          (HodgeAtoms.Stack.ofPresheafHom (SimplicialSpaceEtaleSite.source.map g).hom ≫
            HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom) from
        CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
          (show l.hom ≫ i.φ.hom = (SimplicialSpaceEtaleSite.source.map g).hom ≫
            k.lift.liftedMap.hom from
            congrArg (fun φ : SimplicialSpaceEtaleSite.source.obj W ⟶ k.V.V => φ.hom) sq.symm))
      (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  let k' : ChartLift hS f hf a p :=
    ⟨W, x, k.V, ⟨l, baseIso ≪≫ transport.symm⟩⟩
  let c : chartLiftCommaObj hS f hf a p k' ⟶ chartLiftCommaObj hS f hf a p k :=
    { left := ⟨g, hp⟩, right := i, w := sq }
  let tHom : chartLiftHom hS f hf a k k' :=
    ⟨⟨c.op⟩, (Iso.trans_assoc baseIso transport.symm transport).trans
      ((congrArg (Iso.trans baseIso) (Iso.symm_self_id transport)).trans
        (Iso.trans_refl baseIso))⟩
  let t : k ⟶ k' := tHom
  have htmap' : (chartLiftFunctor hS f hf a p).map t = b := rfl
  refine ⟨k', t, rfl, ?_⟩
  exact (Category.comp_id _).trans htmap'

/-- The pullback along a chart-lift morphism, read in the rings of global functions
through the identifications `j`, is pullback of global functions along the étale
component of the morphism. -/
theorem chartLiftSourceDiagram_map_hom {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    (j : ∀ k : ChartLift hS f hf a p, CommRingCat.of (globalFunctions k.V.V.obj) =
      (chartLiftSourceDiagram hS f hf a p).obj k)
    {k l : ChartLift hS f hf a p} (g : k ⟶ l) (s : globalFunctions k.V.V.obj) :
    (eqToHom (j l).symm).hom
        (((chartLiftSourceDiagram hS f hf a p).map g).hom ((eqToHom (j k)).hom s)) =
      globalFunctionsMap g.etale.φ.hom s := by
  have hk : j k = Eq.refl _ := rfl
  have hl : j l = Eq.refl _ := rfl
  rw [hk, hl]
  rfl

/-- At a fixed chart-lift, a function in its target ring is represented by a function
on the underlying algebraic space of its total-site chart, and unit-ness of
restrictions along chart-lift morphisms is detected by pullback along the site
component. -/
theorem chartLiftTargetDiagram_map_apply {p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))}
    (k : ChartLift hS f hf a p) (x : ((chartLiftTargetDiagram hS f hf a p).obj k)) :
    ∃ y : globalFunctions k.U.obj.left.obj,
      (∀ (l : ChartLift hS f hf a p) (g : k ⟶ l),
        IsUnit (((chartLiftTargetDiagram hS f hf a p).map g).hom x) ↔
          IsUnit (globalFunctionsMap ((SimplicialSpaceEtaleSite.source).map g.g).hom y)) ∧
      (∀ (l : ChartLift hS f hf a p) (g : k ⟶ l),
        IsUnit (((chartLiftTargetDiagram hS f hf a p).map g).hom (1 - x)) ↔
          IsUnit (globalFunctionsMap ((SimplicialSpaceEtaleSite.source).map g.g).hom
            ((1 - y) : globalFunctions k.U.obj.left.obj))) :=
  ⟨x, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end HodgeAtoms.Stack
