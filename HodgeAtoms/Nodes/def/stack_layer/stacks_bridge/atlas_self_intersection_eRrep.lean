module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import StacksFrontier.CategoryTheory.TwoYoneda.Basic
public import StacksFrontier.AlgebraicGeometry.Stacks.ChangeOfBigSiteAlgebraicStack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_liftBased_point_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_eRrep_of_point_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The representing-space equivalence for the atlas self-intersection: the relation of the
atlas point `f` is equivalent over the site to the category of elements of the restriction of
`Rrep.space`, the section named by an arrow has first pullback component the arrow's second
component and second pullback component its first component, and the composite arrow's section
has pullback isomorphism the composite of the factors' isomorphisms (second, then first). -/
@[blueprint "atlas_self_intersection_eRrep"]
theorem exists_equivalenceOver_atlas_arrows_rep
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (Rrep : SpaceRep A.map A.map)
    (hAU : B.Contains A.U) :
    let V := Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
    let x : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber V :=
      ⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨V, (A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
          ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩
    let f := Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
      (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids V x
    ∃ (eRep : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.p
        (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B S hS Rrep.space
          (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).p),
      (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
        (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj)
        (h : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.p.obj r = X.unop),
        ∃ (ρ' : Rrep.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)))
          (hρ' : ρ' ∈ (spaceRestriction B S hS Rrep.space
            (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj X),
          Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep r h = ⟨ρ', hρ'⟩ ∧
          (Rrep.objOf ρ').fst =
            ULift.up (Discrete.mk (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
              (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y h).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom)) ∧
          (Rrep.objOf ρ').snd =
            ULift.up (Discrete.mk (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
              (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x h).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom))) ∧
      (∀ (x : Stacks.AlgebraicGeometry.Stack.SelfIntersection.composable B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f)
        (ρx ρy ρc : Rrep.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))
        (hρx : ρx ∈ (spaceRestriction B S hS Rrep.space
          (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op x.base))
        (hρy : ρy ∈ (spaceRestriction B S hS Rrep.space
          (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op x.base))
        (hρc : ρc ∈ (spaceRestriction B S hS Rrep.space
          (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op x.base))
        (hsecx : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep x.x x.hx = ⟨ρx, hρx⟩)
        (hsecy : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep x.y x.hy = ⟨ρy, hρy⟩)
        (hsecc : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep
            ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
              (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
              (toCatFiberedInGroupoids B S hS 𝒳) f).toFunctor.obj x)
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition_obj_over rfl) =
          ⟨ρc, hρc⟩),
        ∃ (e1 : (Rrep.objOf ρc).fst = (Rrep.objOf ρy).fst)
          (e3 : (Rrep.objOf ρy).snd = (Rrep.objOf ρx).fst)
          (e2 : (Rrep.objOf ρc).snd = (Rrep.objOf ρx).snd),
          (Rrep.objOf ρc).iso.hom =
            eqToHom (congrArg (fun z => (A.map.app
                (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))).toFunctor.obj z) e1) ≫
              (Rrep.objOf ρy).iso.hom ≫
            eqToHom (congrArg (fun z => (A.map.app
                (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))).toFunctor.obj z) e3) ≫
              (Rrep.objOf ρx).iso.hom ≫
            eqToHom (congrArg (fun z => (A.map.app
                (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))).toFunctor.obj z) e2.symm)) := by
  intro V x f
  obtain ⟨θ, hθ⟩ := atlasLiftBasedPointIso B S hS 𝒳 A hAU
  exact exists_equivalenceOver_atlas_arrows_rep_of_pointIso B S hS 𝒳 A Rrep hAU θ hθ

end HodgeAtoms.Stack.StacksBridge
