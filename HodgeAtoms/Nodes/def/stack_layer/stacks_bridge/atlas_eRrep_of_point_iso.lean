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
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_liftBased_point_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_eRrep_alpha
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_eRrep_extraction
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import StacksFrontier.AlgebraicGeometry.Stacks.Algebraic.RepresentableBySpace.Characterization
import StacksFrontier.CategoryTheory.FiberedCategory.Strictification
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_eRrep_forward
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_eRrep_builtIso_comp

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The representing-space equivalence for the atlas self-intersection, assuming the vertical
point isomorphism `θ` from `atlas_liftBased_point_iso`: the relation of the atlas point `f` is
equivalent over the site to the category of elements of the restriction of `Rrep.space`, the
section named by an arrow has first pullback component the arrow's second component and second
pullback component its first component, and the composite arrow's section has pullback
isomorphism the composite of the factors' isomorphisms (second, then first). -/
@[blueprint "atlas_eRrep_of_point_iso"]
theorem exists_equivalenceOver_atlas_arrows_rep_of_pointIso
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
    ∀ (θ : (f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳) ≅
        (V.iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)))
      (hθ : ∀ a, (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 a.left) (θ.hom.app a)),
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
  intro V x f θ hθ
  classical
  obtain ⟨ψ, hidE, hcompE, hspecE, hvertidE, hvertcompE, hinjE⟩ :=
    exists_extractionFamily B S hS 𝒳
  have hPAw : (V.iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)) ⋙
        toBigFppfProj B S hS 𝒳 =
      Over.forget V := by
    rw [Functor.assoc, pointFunctor_comp_proj]
    exact Stacks.CategoryTheory.Over.iteratedSliceForward_comp_map V
  set PA : Over V ⥤ ToBigFppfObj B S hS 𝒳 :=
    V.iteratedSliceForward ⋙
      pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) with hPAdef
  have αiso : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (a : Over V) (ha : a.left = W)
      (haPA : (PA.obj a).base = W),
      ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.obj
        (ULift.up (Discrete.mk (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom)))) ≅
      ((𝒳.X.toSchPseudofunctor.map
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
          W.left.obj ⟶ (PA.obj a).base.left.obj).op.toLoc)).toFunctor.obj
        (PA.obj a).fiber) :=
    fun a ha haPA => atlasAlphaIso B S hS 𝒳 A hAU ψ hvertidE hvertcompE a ha haPA
  have hPA_base : ∀ a : Over V, (PA.obj a).base = a.left := by
    intro a
    have h1 : (toBigFppfProj B S hS 𝒳).obj (PA.obj a) = a.left :=
      congrArg (fun F : Over V ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj a) hPAw
    rwa [toBigFppfProj_obj] at h1
  have hf_base : ∀ a : Over V,
      ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a).base = a.left := by
    intro a
    have h1 : (toBigFppfProj B S hS 𝒳).obj
        ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a) = a.left := by
      calc (toBigFppfProj B S hS 𝒳).obj
            ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a)
          = (f.toFunctor ⋙
              (toCatFiberedInGroupoidsToObj B S hS 𝒳 ⋙
                toBigFppfProj B S hS 𝒳)).obj a := rfl
        _ = (f.toFunctor ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p).obj a :=
            congrArg (fun G => (f.toFunctor ⋙ G).obj a)
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)
        _ = ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p).obj a :=
            congrArg (fun F => F.obj a) f.w
        _ = a.left := rfl
    rwa [toBigFppfProj_obj] at h1
  have θvert : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (a : Over V) (ha : a.left = W),
      (𝒳.X.toSchPseudofunctor.map
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
          ((hf_base a).trans ha).symm) :
          W.left.obj ⟶ ((f.toFunctor ⋙
            toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a).base.left.obj).op.toLoc)).toFunctor.obj
        ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a).fiber ⟶
      (𝒳.X.toSchPseudofunctor.map
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
          ((hPA_base a).trans ha).symm) :
          W.left.obj ⟶ (PA.obj a).base.left.obj).op.toLoc)).toFunctor.obj
        (PA.obj a).fiber := by
    intro W a ha
    exact ψ ((hf_base a).trans ha) ((hPA_base a).trans ha) (𝟙 W) (θ.hom.app a)
        (by rw [← ha]; exact hθ a) ≫
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _
  have hφr : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj),
      (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 r.base)
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map r.iso.hom) := by
    intro r
    haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 r.base)
        r.iso.hom := r.vertical
    exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
      (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 r.base) r.iso.hom
  have builtIso : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj),
      ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor.obj
        (ULift.up (Discrete.mk (eqToHom
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hy.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom))) ≅
      ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor.obj
        (ULift.up (Discrete.mk (eqToHom
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom))))) := by
    intro r
    exact αiso r.y r.hy ((hPA_base r.y).trans r.hy) ≪≫
      (asIso (θvert r.y r.hy)).symm ≪≫
      (asIso (ψ ((hf_base r.x).trans r.hx) ((hf_base r.y).trans r.hy) (𝟙 r.base)
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map r.iso.hom) (hφr r) ≫
        (𝒳.X.toSchPseudofunctor.mapId
          (.mk (op r.base.left.obj))).hom.toNatTrans.app _)).symm ≪≫
      (asIso (θvert r.x r.hx)) ≪≫
      (αiso r.x r.hx ((hPA_base r.x).trans r.hx)).symm
  have hcomp_gen : ∀ {b : Scheme.{u}ᵒᵖ}
      (P : Limits.CategoricalPullback (A.map.app (.mk b)).toFunctor
        (A.map.app (.mk b)).toFunctor),
      (Rrep.objOf (Rrep.pointOf P)).fst = P.fst ∧
      (Rrep.objOf (Rrep.pointOf P)).snd = P.snd := by
    intro b P
    obtain ⟨e⟩ := (Rrep.pointOf_eq_iff).1 (Rrep.pointOf_objOf (Rrep.pointOf P))
    exact ⟨ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom.fst)),
      ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom.snd))⟩
  have hfst_snd : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V) (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj) (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (h : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.p.obj r = W)
      (ρ' : Rrep.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))
      (e1 : (Rrep.objOf ρ').fst =
        ULift.up (Discrete.mk (eqToHom
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hy.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom)))
      (e2 : (Rrep.objOf ρ').snd =
        ULift.up (Discrete.mk (eqToHom
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom))),
      (Rrep.objOf (Rrep.space.map
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h.symm)).op ρ')).fst =
        ULift.up (Discrete.mk (eqToHom
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y h).symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom)) ∧
      (Rrep.objOf (Rrep.space.map
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h.symm)).op ρ')).snd =
        ULift.up (Discrete.mk (eqToHom
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x h).symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom)) := by
    intro r W h ρ' e1 e2
    have hpoint : Rrep.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map
        (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h.symm)).op)).obj
        (Rrep.objOf ρ')) =
        Rrep.space.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h.symm)).op ρ' := by
      rw [SpaceRep.pointOf_restrict]
      exact congrArg _ (SpaceRep.pointOf_objOf Rrep ρ')
    have hfst := (hcomp_gen ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map
        (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h.symm)).op)).obj
        (Rrep.objOf ρ'))).1
    have hsnd := (hcomp_gen ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map
        (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h.symm)).op)).obj
        (Rrep.objOf ρ'))).2
    rw [hpoint] at hfst hsnd
    constructor
    · rw [hfst]
      show ULift.up (Discrete.mk (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h.symm)) ≫
          (Rrep.objOf ρ').fst.down.as)) = _
      rw [congrArg (fun z => z.down.as) e1]
      exact congrArg ULift.up (congrArg Discrete.mk (by
        calc ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h.symm)) ≫
              (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hy.symm) ≫
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom)
            = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h.symm) ≫
                (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hy.symm) ≫
                  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom) := by
              rw [eqToHom_map]
          _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
                (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y h).symm) ≫
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom :=
              (Category.assoc
                (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h.symm))
                (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hy.symm))
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom)).symm.trans
                (congrArg (fun g : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W ⟶
                    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
                      ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p.obj r.y) =>
                  g ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom)
                  ((eqToHom_trans
                    (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h.symm)
                    (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hy.symm)).trans
                    (congrArg eqToHom (proof_irrel _ _))))))
    · rw [hsnd]
      show ULift.up (Discrete.mk (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h.symm)) ≫
          (Rrep.objOf ρ').snd.down.as)) = _
      rw [congrArg (fun z => z.down.as) e2]
      exact congrArg ULift.up (congrArg Discrete.mk (by
        calc ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h.symm)) ≫
              (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom)
            = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h.symm) ≫
                (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
                  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom) := by
              rw [eqToHom_map]
          _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
                (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x h).symm) ≫
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom :=
              (Category.assoc
                (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h.symm))
                (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm))
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom)).symm.trans
                (congrArg (fun g : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W ⟶
                    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
                      ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p.obj r.x) =>
                  g ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom)
                  ((eqToHom_trans
                    (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h.symm)
                    (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm)).trans
                    (congrArg eqToHom (proof_irrel _ _))))))
  obtain ⟨G, hGq, hFull, hFaith, ess, hobj⟩ :=
    exists_forwardFunctor B S hS 𝒳 A Rrep hAU θ hθ ψ hvertidE hvertcompE hcompE hspecE hinjE
  haveI : G.Full := hFull
  haveI : G.Faithful := hFaith
  let eRep : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.p (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B S hS Rrep.space (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).p :=
    Stacks.AlgebraicGeometry.equivalenceOver_of_isFibredEquivalenceOver
      (hGq ▸ Stacks.CategoryTheory.Functor.isFibredEquivalenceOver_of_fullyFaithful G ess)
  have heRep : eRep.hom.functor = G := rfl
  have hsec : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V) (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj) (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (h : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.p.obj r = W)
      (ρ' : Rrep.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))
      (hρ' : ρ' ∈ (spaceRestriction B S hS Rrep.space
        (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op r.base)),
      G.obj r = Pseudofunctor.CoGrothendieck.mk r.base
          (Discrete.mk (⟨ρ', hρ'⟩ :
            (spaceRestriction B S hS Rrep.space
              (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op r.base))) →
      Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep r h =
        (spaceRestriction B S hS Rrep.space
          (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor.map
          (eqToHom h.symm).op (⟨ρ', hρ'⟩ :
            (spaceRestriction B S hS Rrep.space
              (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op r.base)) := by
    intro r W h ρ' hρ' hGobj
    rw [Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj_eq_map_eqToHom]
    congr 1
    rw [Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj_of_hom_functor_eq eRep G heRep r rfl
      (Functor.congr_obj hGq r)]
    have hsub : (⟨G.obj r, Functor.congr_obj hGq r⟩ :
        (Stacks.CategoryTheory.presheafOfCategories
          ((spaceRestriction B S hS Rrep.space
            (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).p.Fiber
          ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
            (toCatFiberedInGroupoids B S hS 𝒳) f).val.p.obj r)) =
        ⟨Pseudofunctor.CoGrothendieck.mk r.base (Discrete.mk ⟨ρ', hρ'⟩), rfl⟩ :=
      Subtype.ext hGobj
    exact congrArg _ hsub
  refine ⟨eRep, ?_, ?_⟩
  · intro X r h
    obtain ⟨ρ'r, hρ'r, e1r, e2r, hGobj, -⟩ := hobj r
    set σ := (spaceRestriction B S hS Rrep.space
        (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor.map
        (eqToHom h.symm).op (⟨ρ'r, hρ'r⟩ :
          (spaceRestriction B S hS Rrep.space
            (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op r.base)) with hσdef
    refine ⟨σ.1, σ.2, ?_, ?_, ?_⟩
    · exact hsec r X.unop h ρ'r hρ'r hGobj
    · exact (hfst_snd r X.unop h ρ'r e1r e2r).1
    · exact (hfst_snd r X.unop h ρ'r e1r e2r).2
  · intro x ρx ρy ρc hρx hρy hρc hsecx hsecy hsecc
    exact builtIso_comp B S hS 𝒳 A Rrep hAU θ hθ ψ hvertidE hvertcompE G hobj eRep
      heRep x ρx ρy ρc hρx hρy hρc hsecx hsecy hsecc

end HodgeAtoms.Stack.StacksBridge
