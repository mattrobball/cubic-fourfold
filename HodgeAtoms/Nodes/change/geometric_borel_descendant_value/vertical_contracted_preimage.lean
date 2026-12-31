module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_principal_refinement
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_image
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_family
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_degree_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base

public section
open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A contracted ordinary family on a locally finite type test comes
locally from the relative stack on a connected principal neighbourhood. -/
theorem verticalContractedPreimage (B : SmoothProjectiveComplexVariety)
    (Y : Over B.scheme) [IsIntegral Y.left] [IsProjective (Y.hom ≫ B.structureMap)]
    [Smooth (Y.hom ≫ B.structureMap)] {U : Over S} (π : U ⟶ B.over)
    [Surjective π.left] [Flat π.left] [LocallyOfFinitePresentation π.left] (n : ℕ) :
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left, structureMap := Y.hom ≫ B.structureMap, smooth := inferInstance }
    let p : V.over ⟶ B.over := Over.homMk Y.hom rfl
    let P := stableMapObjectProperty Y.hom n
    let Q := stableMapObjectProperty V.structureMap n
    ∀ α : sliceExtension P.fullsubcategory ⟶ sliceExtension Q.fullsubcategory,
      (∀ (A : Scheme.{0}) (z : (sliceExtension P.fullsubcategory).obj ⟨op A⟩),
        SliceExtension.g ((α.app ⟨op A⟩).toFunctor.obj z) = SliceExtension.g z ≫ B.structureMap) →
      (∀ (A : Scheme.{0}) (z : (sliceExtension Q.fullsubcategory).obj ⟨op A⟩),
        let ξ := z.val.fiber.obj.of.obj
        ∀ y : z.val.base.left ⟶ B.scheme, y ≫ B.structureMap = z.val.base.hom →
          ξ.map ≫ pullback.fst V.structureMap z.val.base.hom ≫ Y.hom = ξ.curve.toBase ≫ y →
          (α.app ⟨op A⟩).toFunctor.essImage z) →
      ∀ c : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over),
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map p) c = 0 →
        let D := degreeStableMapProperty V n c
        letI : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
        let j := sliceExtensionMap D.ι
        let a := α ≫ sliceExtensionMap Q.ι
        ∀ (A : Scheme.{0}) (x : (sliceExtension D.fullsubcategory).obj ⟨op A⟩),
          LocallyOfFiniteType (SliceExtension.g x) → ∀ t : A,
          ∃ (L : Scheme.{0}) (f : L ⟶ A) (v : L)
            (w : (sliceExtension P.fullsubcategory).obj ⟨op L⟩)
            (u : (Over.map B.structureMap).obj w.val.base ⟶ U),
            f v = t ∧ Flat f ∧ LocallyOfFinitePresentation f ∧ ConnectedSpace L ∧
            w.val.base.hom = u.left ≫ π.left ∧
            Nonempty (ComplexPoint ((Over.map B.structureMap).obj w.val.base)) ∧
            Nonempty ((a.app ⟨op L⟩).toFunctor.obj w ≅ (j.app ⟨op L⟩).toFunctor.obj
              (((sliceExtension D.fullsubcategory).map f.op.toLoc).toFunctor.obj x)) := by
  intro V p P Q α hs hi c hc D j a A x hx t
  let hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
  obtain ⟨⟨⟨R,⟨⟨⟩⟩,g⟩,ξ⟩,e⟩ := x
  change R = A at e
  subst R
  let x := (inclFibre (F := D.fullsubcategory) A g).obj ξ
  let y := (inclFibre (F := Q.fullsubcategory) A g).obj
    ⟨ξ.obj,degreeStableMapProperty_stable ξ.property⟩
  have hg : LocallyOfFiniteType g := by
    change LocallyOfFiniteType (SliceExtension.g x) at hx
    rwa [show SliceExtension.g x = g from sliceExtension_g_mk g ξ] at hx
  have : LocallyOfFiniteType (Over.mk g).hom := hg
  obtain ⟨s,hp,_⟩ := contractedFamilyFactorsThroughBase V B p n (Over.mk g) ξ.obj c
    (degreeStableMapProperty_degree ξ.property) hc
  obtain ⟨z,⟨k⟩⟩ := hi A y s.left s.w hp
  have hz : SliceExtension.g z ≫ B.structureMap = g :=
    (hs A z).symm.trans ((SliceExtension.g_eq_of_hom k.hom).trans (sliceExtension_g_mk g _))
  have he : (a.app ⟨op A⟩).toFunctor.obj z ≅ (j.app ⟨op A⟩).toFunctor.obj x := by
    refine ((sliceExtensionMap Q.ι).app ⟨op A⟩).toFunctor.mapIso k ≪≫ eqToIso ?_
    dsimp only [x,y,j]
    rw [sliceMap_obj_inclFibre_eq,sliceMap_obj_inclFibre_eq]
    rfl
  obtain ⟨L,f,v,w,u,hv,fl,fp,hL,hu,pt,⟨l⟩⟩ :=
    verticalPrincipalRefinement π a g z hz _ he t
  exact ⟨L,f,v,w,u,hv,fl,fp,hL,hu,pt,⟨l ≪≫ (j.naturalityObjIso f.op.toLoc x).symm⟩⟩

end HodgeAtoms.Stack
