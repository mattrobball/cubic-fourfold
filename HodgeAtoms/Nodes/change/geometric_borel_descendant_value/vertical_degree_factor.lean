module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_slice_property
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_atlas_coverage
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_connected_neighbourhood
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.degree_property
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.is_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.sliceExtension_isPrestack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
local notation "S" => Spec (CommRingCat.of ℂ)

/-- To obtain a fixed-degree morphism it suffices to check degree on
connected charts admitting a principal coordinate and a complex point. -/
theorem stableMapDegreeFactor (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (c : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (X : StackOver S) (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {B U : Scheme.{0}} (π : U ⟶ B) [Surjective π] [Flat π] [LocallyOfFinitePresentation π]
    (p : X.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor)
    (θ : X.X.toSchPseudofunctor ⟶ sliceExtension (stableMapObjectProperty Y.structureMap n).fullsubcategory)
    (hs : ∀ (A : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op A⟩),
      SliceExtension.g ((θ.app ⟨op A⟩).toFunctor.obj x) = X.str x)
    (h : ∀ (A : Scheme.{0}) [ConnectedSpace A] (x : X.X.toSchPseudofunctor.obj ⟨op A⟩)
      (u : A ⟶ U), ((p.app ⟨op A⟩).toFunctor.obj x).down.as = u ≫ π →
      let z := (θ.app ⟨op A⟩).toFunctor.obj x
      ComplexPoint z.val.base →
        (degreeStableMapProperty Y n c).prop ⟨op z.val.base⟩ z.val.fiber.obj)
    [hD : (sliceExtension (degreeStableMapProperty Y n c).fullsubcategory).IsStack Scheme.fppfTopology] :
    ∃ b : X.X.toSchPseudofunctor ⟶ sliceExtension (degreeStableMapProperty Y n c).fullsubcategory,
      Nonempty (b ≫ sliceExtensionMap (degreeStableMapProperty Y n c).ι ≅
        θ ≫ sliceExtensionMap (stableMapObjectProperty Y.structureMap n).ι) := by
  let P := degreeStableMapProperty Y n c
  let Q := stableMapObjectProperty Y.structureMap n
  let G := markedMapSlicePseudofunctor Y.structureMap n
  have hg : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩) := by
    intro U
    constructor
    intro x y f
    exact (Core.isoMk f.iso).isIso_hom
  have := sliceExtension_isPrestack G Scheme.fppfTopology
    (markedMapSlicePseudofunctor_isPrestack Y.structureMap n)
  have ff := sliceExtensionMap_prop P hg (degreeStableMapProperty_closedUnderIso Y n c)
  apply finiteTypeAtlasFactor X hX _ _ (fun A => ⟨(ff A).1,(ff A).2.1⟩)
  intro A x hx t
  obtain ⟨V,f,v,u,hv,hfl,hfp,hu,hV,⟨w⟩⟩ := connectedPrincipalNeighbourhood (X.str x)
    ((p.app ⟨op A⟩).toFunctor.obj x).down.as π t
  let y := (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x
  let z := (θ.app ⟨op V⟩).toFunctor.obj y
  have hp : ((p.app ⟨op V⟩).toFunctor.obj y).down.as = u ≫ π :=
    (Discrete.eq_of_hom (X := ((p.app ⟨op V⟩).toFunctor.obj y).down)
      (Y := Discrete.mk (f ≫ ((p.app ⟨op A⟩).toFunctor.obj x).down.as))
      (p.naturalityObjIso f.op.toLoc x).hom).trans hu
  have he : z.val.base = Over.mk (f ≫ X.str x) := by
    have h₁ : X.str y = f ≫ X.str x :=
      Discrete.eq_of_hom (X := Discrete.mk (X.str y)) (Y := Discrete.mk (f ≫ X.str x))
        (X.toBase.naturalityObjIso f.op.toLoc x).hom
    rw [SliceExtension.base_eq z,show SliceExtension.g z = _ from hs V y,h₁]
  have hd : P.prop ⟨op z.val.base⟩ z.val.fiber.obj := h V y u hp (he.symm ▸ w)
  refine ⟨V,f,v,hv,hfl,hfp,?_⟩
  change ((sliceExtensionMap P.ι).app ⟨op V⟩).toFunctor.essImage
    (((sliceExtensionMap Q.ι).app ⟨op V⟩).toFunctor.obj z)
  suffices ∀ z : (totalProj Q.fullsubcategory).Fiber V, P.prop ⟨op z.val.base⟩ z.val.fiber.obj →
      ((sliceExtensionMap P.ι).app ⟨op V⟩).toFunctor.essImage
        (((sliceExtensionMap Q.ι).app ⟨op V⟩).toFunctor.obj z) from this z hd
  rintro ⟨⟨⟨R,⟨⟨⟩⟩,g⟩,a⟩,e⟩ ha
  change R = V at e
  subst R
  apply ((ff V).2.2 _).mpr
  change P.prop _ ((((sliceExtensionMap Q.ι).app ⟨op V⟩).toFunctor.obj
    ((inclFibre (F := Q.fullsubcategory) V g).obj a)).val.fiber)
  rw [sliceMap_obj_inclFibre_eq]
  exact ha

end HodgeAtoms.Stack
