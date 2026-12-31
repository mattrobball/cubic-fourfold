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
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_eRrep_alpha
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_eRrep_extraction
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import StacksFrontier.AlgebraicGeometry.Stacks.Algebraic.RepresentableBySpace.Characterization
import StacksFrontier.CategoryTheory.FiberedCategory.Strictification
import StacksFrontier.AlgebraicGeometry.Stacks.ChowLemma.ChangeOfBaseSpaceStack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.eqToHom_transport_comp_three

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Vertical extraction respects composition of relation arrows: the extracted form of
the composite relation isomorphism over the base of a composable pair is the composite
of the extracted forms of the first factor isomorphism, of the middle identification
mapped by `f`, and of the second factor isomorphism, all over that base. -/
private theorem psiVert_comp_composition
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (f : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val ⥤ᵇ
      (toCatFiberedInGroupoids B S hS 𝒳).val)
    (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hvertcomp : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W) (hc : c.base = W)
          (φ : a ⟶ b) (χ : b ⟶ c)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
          (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
        ψ ha hc (𝟙 W) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber) =
          (ψ ha hb (𝟙 W) φ hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber)) ≫
          (ψ hb hc (𝟙 W) χ hχ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber))))
    (c : Stacks.AlgebraicGeometry.Stack.SelfIntersection.composable B S hS
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
      (toCatFiberedInGroupoids B S hS 𝒳) f)
    (ha1 : ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj c.x.x).base =
      c.base)
    (hb1 : ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj c.x.y).base =
      c.base)
    (ha2 : ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj c.y.x).base =
      c.base)
    (hb2 : ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj c.y.y).base =
      c.base)
    (hlift1 : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom))
    (hlift2 : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.y.iso.hom))
    (hliftc : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map
        ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).toFunctor.obj c).iso.hom))
    (hliftmid : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom)) :
    ψ ha1 hb2 (𝟙 c.base)
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map
          ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
            (toCatFiberedInGroupoids B S hS 𝒳) f).toFunctor.obj c).iso.hom) hliftc ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _ =
      (ψ ha1 hb1 (𝟙 c.base) ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom)
          hlift1 ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) ≫
        (ψ hb1 ha2 (𝟙 c.base)
            ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom) hliftmid ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) ≫
        (ψ ha2 hb2 (𝟙 c.base) ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.y.iso.hom)
          hlift2 ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) := by
  set rc := (Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
    (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
    (toCatFiberedInGroupoids B S hS 𝒳) f).toFunctor.obj c with hrcdef
  have hmap : (toCatFiberedInGroupoidsToObj B S hS 𝒳).map rc.iso.hom =
      (toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom ≫
        (f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom ≫
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.y.iso.hom :=
    ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map_comp c.x.iso.hom
      (f.toFunctor.map c.iso.hom ≫ c.y.iso.hom)).trans
      (congrArg (fun g => (toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom ≫ g)
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map_comp (f.toFunctor.map c.iso.hom)
          c.y.iso.hom))
  have hliftmid2 : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom ≫
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.y.iso.hom) :=
    Stacks.CategoryTheory.Functor.isHomLift_comp' hliftmid hlift2
  have hliftcomp : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom ≫
          (f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom ≫
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.y.iso.hom) := by
    rw [← hmap]
    exact hliftc
  have hψ : ψ ha1 hb2 (𝟙 c.base) ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map rc.iso.hom)
        hliftc ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _ =
      ψ ha1 hb2 (𝟙 c.base)
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom ≫
            (f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom ≫
          (toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.y.iso.hom) hliftcomp ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _ := by
    congr 1
    congr 1
  calc ψ ha1 hb2 (𝟙 c.base) ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map rc.iso.hom)
          hliftc ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _
      = ψ ha1 hb2 (𝟙 c.base)
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom ≫
              (f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom ≫
            (toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.y.iso.hom) hliftcomp ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _ :=
        hψ
    _ = (ψ ha1 hb1 (𝟙 c.base) ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom)
            hlift1 ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) ≫
          (ψ hb1 hb2 (𝟙 c.base)
              ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom ≫
                (toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.y.iso.hom) hliftmid2 ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) :=
        hvertcomp ha1 hb1 hb2 _ _ hlift1 hliftmid2
    _ = (ψ ha1 hb1 (𝟙 c.base) ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom)
            hlift1 ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) ≫
          ((ψ hb1 ha2 (𝟙 c.base)
              ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom) hliftmid ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) ≫
          (ψ ha2 hb2 (𝟙 c.base) ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.y.iso.hom)
            hlift2 ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _)) :=
        congrArg (fun g => (ψ ha1 hb1 (𝟙 c.base)
            ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom) hlift1 ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) ≫ g)
          (hvertcomp hb1 ha2 hb2 _ _ hliftmid hlift2)

/-- The built comparison isomorphism of a composite relation arrow is the composite of the
built comparison isomorphisms of its two factors (second, then first), transported along
the component equalities. -/
@[blueprint "atlas_eRrep_builtIso_comp"]
theorem builtIso_comp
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
      (hθ : ∀ a, (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 a.left) (θ.hom.app a))
      (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
          (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
          ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
            a.fiber ⟶
            (𝒳.X.toSchPseudofunctor.map
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber)))
      (hvertid : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
          ψ ha ha (𝟙 W) (𝟙 a) hφ ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber) =
            𝟙 _))
      (hvertcomp : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W) (hc : c.base = W)
            (φ : a ⟶ b) (χ : b ⟶ c)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
            (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
          ψ ha hc (𝟙 W) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
              W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                  c.fiber) =
            (ψ ha hb (𝟙 W) φ hφ ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber)) ≫
            (ψ hb hc (𝟙 W) χ hχ ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
              W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                  c.fiber)))),
    let PA : Over V ⥤ ToBigFppfObj B S hS 𝒳 :=
      V.iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
    let hf_base : ∀ a : Over V,
        ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a).base = a.left :=
      fun a => by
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
    let hPA_base : ∀ a : Over V, (PA.obj a).base = a.left :=
      fun a => by
        have hPAw : (V.iteratedSliceForward ⋙
              pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)) ⋙
              toBigFppfProj B S hS 𝒳 =
            Over.forget V := by
          rw [Functor.assoc, pointFunctor_comp_proj]
          exact Stacks.CategoryTheory.Over.iteratedSliceForward_comp_map V
        have h1 : (toBigFppfProj B S hS 𝒳).obj (PA.obj a) = a.left :=
          congrArg (fun F : Over V ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj a) hPAw
        rwa [toBigFppfProj_obj] at h1
    let θvert : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (a : Over V) (ha : a.left = W),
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
          (PA.obj a).fiber :=
      fun {W} a ha => ψ ((hf_base a).trans ha) ((hPA_base a).trans ha) (𝟙 W)
          (θ.hom.app a) (by rw [← ha]; exact hθ a) ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _
    let builtIso : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj),
        ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor.obj
          (ULift.up (Discrete.mk (eqToHom
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hy.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom))) ≅
        ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor.obj
          (ULift.up (Discrete.mk (eqToHom
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom))))) :=
      fun r =>
        atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp r.y r.hy
            ((hPA_base r.y).trans r.hy) ≪≫
          (asIso (θvert r.y r.hy)).symm ≪≫
          (asIso (ψ ((hf_base r.x).trans r.hx) ((hf_base r.y).trans r.hy) (𝟙 r.base)
            ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map r.iso.hom)
            (by
              haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 r.base)
                  r.iso.hom := r.vertical
              exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
                (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 r.base)
                r.iso.hom) ≫
            (𝒳.X.toSchPseudofunctor.mapId
              (.mk (op r.base.left.obj))).hom.toNatTrans.app _)).symm ≪≫
          (asIso (θvert r.x r.hx)) ≪≫
          (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp r.x r.hx
            ((hPA_base r.x).trans r.hx)).symm
    ∀ (G : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V) (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj ⥤ (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B S hS Rrep.space (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).obj)
      (hobj : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V) (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj),
        ∃ (ρ' : Rrep.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))
          (hρ' : ρ' ∈ (spaceRestriction B S hS Rrep.space
            (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op r.base))
          (e1 : (Rrep.objOf ρ').fst =
            ULift.up (Discrete.mk (eqToHom
              (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hy.symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom)))
          (e2 : (Rrep.objOf ρ').snd =
            ULift.up (Discrete.mk (eqToHom
              (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom))),
          G.obj r = Pseudofunctor.CoGrothendieck.mk r.base
              (Discrete.mk (⟨ρ', hρ'⟩ :
                (spaceRestriction B S hS Rrep.space
                  (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op r.base))) ∧
          (Rrep.objOf ρ').iso.hom =
            eqToHom (congrArg (fun z => (A.map.app
                (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor.obj z) e1) ≫
              (builtIso r).hom ≫
            eqToHom (congrArg (fun z => (A.map.app
                (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor.obj z) e2.symm))
      (eRep : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.p (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B S hS Rrep.space (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).p)
      (heRep : eRep.hom.functor = G)
      (x : Stacks.AlgebraicGeometry.Stack.SelfIntersection.composable B S hS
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
            (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))).toFunctor.obj z) e2.symm) := by
  intro V x0 f θ hθ ψ hvertid hvertcomp PA hf_base hPA_base θvert builtIso G hobj eRep heRep c
    ρx ρy ρc hρx hρy hρc hsecx hsecy hsecc
  classical
  -- The composite relation arrow and its components, all over `c.base`.
  set rc := (Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
    (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
    (toCatFiberedInGroupoids B S hS 𝒳) f).toFunctor.obj c with hrcdef
  have ha1 : ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj c.x.x).base =
      c.base := (hf_base c.x.x).trans (c.x.hx.trans c.hx)
  have hb1 : ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj c.x.y).base =
      c.base := (hf_base c.x.y).trans (c.x.hy.trans c.hx)
  have ha2 : ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj c.y.x).base =
      c.base := (hf_base c.y.x).trans (c.y.hx.trans c.hy)
  have hb2 : ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj c.y.y).base =
      c.base := (hf_base c.y.y).trans (c.y.hy.trans c.hy)
  have hlift1 : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.x.iso.hom) := by
    haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 c.base)
        c.x.iso.hom := by
      rw [← c.hx]
      exact c.x.vertical
    exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
      (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 c.base) c.x.iso.hom
  have hlift2 : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.y.iso.hom) := by
    haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 c.base)
        c.y.iso.hom := by
      rw [← c.hy]
      exact c.y.vertical
    exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
      (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 c.base) c.y.iso.hom
  have hliftc : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map rc.iso.hom) := by
    haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 c.base)
        rc.iso.hom := by
      have hbase : rc.base = c.base :=
        Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition_obj_over rfl
      rw [← hbase]
      exact rc.vertical
    exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
      (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 c.base) rc.iso.hom
  have hliftmid : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom) := by
    haveI : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p.IsHomLift
        (𝟙 c.base) c.iso.hom := c.vertical
    have hcomp : (f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳) ⋙
          toBigFppfProj B S hS 𝒳 =
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p :=
      (Functor.assoc f.toFunctor (toCatFiberedInGroupoidsToObj B S hS 𝒳)
        (toBigFppfProj B S hS 𝒳)).trans
        ((congrArg (fun G => f.toFunctor ⋙ G)
          (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)).trans f.w)
    exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hcomp (𝟙 c.base) c.iso.hom
  -- Vertical extraction respects the composite: `psiVert_comp_composition`.
  have hΨcomp :=
    psiVert_comp_composition B S hS 𝒳 V f ψ hvertcomp c ha1 hb1 ha2 hb2 hlift1 hlift2
      hliftc hliftmid
  -- The middle endpoints are equal: `c.iso.hom` is vertical over `c.base` in
  -- `Over V`, so its underlying morphism is an `eqToHom`.
  have hleft : c.x.y.left = c.y.x.left :=
    (c.x.hy.trans c.hx).trans (c.y.hx.trans c.hy).symm
  have hcmidleft : c.iso.hom.left = eqToHom hleft := by
    haveI : (Over.forget V).IsHomLift (𝟙 c.base) c.iso.hom := c.vertical
    have hfac := IsHomLift.fac' (Over.forget V) (𝟙 c.base) c.iso.hom
    have h1 : c.iso.hom.left =
        eqToHom (IsHomLift.domain_eq (Over.forget V) (𝟙 c.base) c.iso.hom) ≫
          eqToHom (IsHomLift.codomain_eq (Over.forget V) (𝟙 c.base) c.iso.hom).symm :=
      hfac.trans (by simp)
    rw [h1, eqToHom_trans]
    exact congrArg eqToHom (proof_irrel _ _)
  have hab : (c.x.y : Over V) = (c.y.x : Over V) :=
    Stacks.CategoryTheory.Over.eq_of_left_eq_eqToHom c.iso.hom hleft hcmidleft
  have hcmid : c.iso.hom = eqToHom hab := by
    show (c.iso.hom : (c.x.y : Over V) ⟶ (c.y.x : Over V)) = eqToHom hab
    apply Over.OverMorphism.ext
    have h2 : eqToHom hleft = (eqToHom hab).left :=
      (congrArg eqToHom (proof_irrel hleft (congrArg Over.left hab))).trans
        (Over.eqToHom_left hab).symm
    exact hcmidleft.trans h2
  -- Labels of equal `Over` objects over a common base are equal.
  have hlabelOf : ∀ {a b : Over V} (hab : a = b) {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (ha : a.left = W) (hb : b.left = W),
      (ULift.up (Discrete.mk (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hb.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b.hom)) :
        ULift.{u + 1} (Discrete (W.left.obj ⟶ A.U))) =
      ULift.up (Discrete.mk (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom)) := by
    intro a b hab W ha hb
    subst hab
    rfl
  have eqToHom_self : ∀ {X : ↑(𝒳.X.toSchPseudofunctor.obj
        (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base))))}
      (h : X = X), eqToHom h = 𝟙 X := by
    intro X h
    exact eqToHom_refl X h
  -- Beta-naturality for an `eqToHom` between equal `Over` objects, by `subst`:
  -- both sides reduce to the same beta term and the extracted `eqToHom` is `𝟙`
  -- by `hvertid`.
  have hβeq : ∀ {a b : Over V} (hab : a = b) {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (ha : a.left = W) (hb : b.left = W)
      (haPA : (PA.obj a).base = W) (hbPA : (PA.obj b).base = W)
      (hlabel : (ULift.up (Discrete.mk
          (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hb.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b.hom)) :
          ULift.{u + 1} (Discrete (W.left.obj ⟶ A.U))) =
        ULift.up (Discrete.mk (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom)))
      (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W)
        ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom hab))),
      (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp b hb hbPA).hom ≫
          inv (θvert b hb) =
        eqToHom (congrArg (fun z => (A.map.app
            (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.obj z) hlabel) ≫
          (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a ha haPA).hom ≫
            inv (θvert a ha) ≫
            (ψ ((hf_base a).trans ha) ((hf_base b).trans hb) (𝟙 W)
              ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom hab)) hφ ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _) := by
    intro a b hab W ha hb haPA hbPA hlabel hφ
    subst hab
    have e1 : eqToHom (congrArg (fun z => (A.map.app
        (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.obj z) hlabel) =
        𝟙 _ := rfl
    have eΨ : ψ ((hf_base a).trans ha) ((hf_base a).trans hb) (𝟙 W)
        ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom (rfl : a = a)))
        hφ ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _ =
        𝟙 _ := by
      have hmorph : ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map
            (eqToHom (rfl : a = a))) =
          𝟙 ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a) :=
        (congrArg _ (eqToHom_refl a _)).trans
          ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map_id a)
      have hφid : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W)
          (𝟙 ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a)) := by
        rw [← hmorph]
        exact hφ
      calc ψ ((hf_base a).trans ha) ((hf_base a).trans hb) (𝟙 W)
            ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom (rfl : a = a)))
            hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _
          = ψ ((hf_base a).trans ha) ((hf_base a).trans hb) (𝟙 W)
              (𝟙 ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a)) hφid ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _ := by
            congr 1
            congr 1
        _ = 𝟙 _ := hvertid _ hφid
    show (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a hb hbPA).hom ≫
        inv (θvert a hb) =
      eqToHom (congrArg (fun z => (A.map.app
          (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.obj z) hlabel) ≫
        (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a ha haPA).hom ≫
          inv (θvert a ha) ≫
          (ψ ((hf_base a).trans ha) ((hf_base a).trans hb) (𝟙 W)
            ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map
              (eqToHom (rfl : a = a))) hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _)
    rw [e1, eΨ, Category.id_comp, Category.comp_id]
  have hliftmid' : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 c.base)
      ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom hab)) := by
    rw [← hcmid]
    exact hliftmid
  have hmid2 :
      inv ((atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.y.x
          (c.y.hx.trans c.hy) ((hPA_base c.y.x).trans (c.y.hx.trans c.hy))).hom ≫
        inv (θvert c.y.x (c.y.hx.trans c.hy))) ≫
        eqToHom (congrArg (fun z => (A.map.app
            (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
          (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy))) ≫
        ((atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.x.y
            (c.x.hy.trans c.hx) ((hPA_base c.x.y).trans (c.x.hy.trans c.hx))).hom ≫
          inv (θvert c.x.y (c.x.hy.trans c.hx))) =
      inv (ψ ((hf_base c.x.y).trans (c.x.hy.trans c.hx))
          ((hf_base c.y.x).trans (c.y.hx.trans c.hy)) (𝟙 c.base)
          ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom hab))
          hliftmid' ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) := by
    have h1 := hβeq hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy)
      ((hPA_base c.x.y).trans (c.x.hy.trans c.hx))
      ((hPA_base c.y.x).trans (c.y.hx.trans c.hy))
      (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy)) hliftmid'
    have hinv : inv ((atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.y.x
          (c.y.hx.trans c.hy) ((hPA_base c.y.x).trans (c.y.hx.trans c.hy))).hom ≫
        inv (θvert c.y.x (c.y.hx.trans c.hy))) =
      inv (eqToHom (congrArg (fun z => (A.map.app
            (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
          (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy))) ≫
        (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.x.y
            (c.x.hy.trans c.hx) ((hPA_base c.x.y).trans (c.x.hy.trans c.hx))).hom ≫
          inv (θvert c.x.y (c.x.hy.trans c.hx)) ≫
        (ψ ((hf_base c.x.y).trans (c.x.hy.trans c.hx))
          ((hf_base c.y.x).trans (c.y.hx.trans c.hy)) (𝟙 c.base)
          ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom hab))
          hliftmid' ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _)) := by
      congr 1
    calc inv ((atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.y.x
            (c.y.hx.trans c.hy) ((hPA_base c.y.x).trans (c.y.hx.trans c.hy))).hom ≫
          inv (θvert c.y.x (c.y.hx.trans c.hy))) ≫
          eqToHom (congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
            (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy))) ≫
          ((atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.x.y
              (c.x.hy.trans c.hx) ((hPA_base c.x.y).trans (c.x.hy.trans c.hx))).hom ≫
            inv (θvert c.x.y (c.x.hy.trans c.hx)))
        = inv (eqToHom (congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
            (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy))) ≫
            (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.x.y
                (c.x.hy.trans c.hx) ((hPA_base c.x.y).trans (c.x.hy.trans c.hx))).hom ≫
              inv (θvert c.x.y (c.x.hy.trans c.hx)) ≫
            (ψ ((hf_base c.x.y).trans (c.x.hy.trans c.hx))
              ((hf_base c.y.x).trans (c.y.hx.trans c.hy)) (𝟙 c.base)
              ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom hab))
              hliftmid' ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _)) ≫
          eqToHom (congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
            (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy))) ≫
          ((atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.x.y
              (c.x.hy.trans c.hx) ((hPA_base c.x.y).trans (c.x.hy.trans c.hx))).hom ≫
            inv (θvert c.x.y (c.x.hy.trans c.hx))) := by rw [hinv]
      _ = inv (ψ ((hf_base c.x.y).trans (c.x.hy.trans c.hx))
          ((hf_base c.y.x).trans (c.y.hx.trans c.hy)) (𝟙 c.base)
          ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom hab))
          hliftmid' ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) := by
        have e1 : eqToHom ((congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
            (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy))).symm) ≫
            eqToHom (congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
            (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy))) = 𝟙 _ :=
          (eqToHom_trans _ _).trans (eqToHom_self _)
        have e1a : eqToHom ((congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
            (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy))).symm) ≫
            eqToHom (congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
            (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy))) ≫
            ((atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.x.y
                (c.x.hy.trans c.hx) ((hPA_base c.x.y).trans (c.x.hy.trans c.hx))).hom ≫
              inv (θvert c.x.y (c.x.hy.trans c.hx))) =
            ((atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.x.y
                (c.x.hy.trans c.hx) ((hPA_base c.x.y).trans (c.x.hy.trans c.hx))).hom ≫
              inv (θvert c.x.y (c.x.hy.trans c.hx))) := by
          rw [← Category.assoc, e1, Category.id_comp]
        simp only [IsIso.inv_comp, Category.assoc, inv_eqToHom, e1a,
          IsIso.inv_hom_id_assoc, IsIso.hom_inv_id, IsIso.inv_inv, Category.comp_id,
          Category.id_comp]
  have hmid2' :
      θvert c.y.x (c.y.hx.trans c.hy) ≫
        inv (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.y.x
          (c.y.hx.trans c.hy) ((hPA_base c.y.x).trans (c.y.hx.trans c.hy))).hom ≫
        eqToHom (congrArg (fun z => (A.map.app
            (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
          (hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy))) ≫
        (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp c.x.y
          (c.x.hy.trans c.hx) ((hPA_base c.x.y).trans (c.x.hy.trans c.hx))).hom ≫
        inv (θvert c.x.y (c.x.hy.trans c.hx)) =
      inv (ψ ((hf_base c.x.y).trans (c.x.hy.trans c.hx))
          ((hf_base c.y.x).trans (c.y.hx.trans c.hy)) (𝟙 c.base)
          ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom hab))
          hliftmid' ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) := by
    simpa only [IsIso.inv_comp, IsIso.inv_inv, Category.assoc] using hmid2
  -- `ψ` depends only on the morphism, not on the proof that it lies over `u`.
  have hψcongr : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
      (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') {φ φ' : a ⟶ b} (_ : φ = φ')
      (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ)
      (hφ' : (toBigFppfProj B S hS 𝒳).IsHomLift u φ'),
      ψ ha hb u φ hφ = ψ ha hb u φ' hφ' := by
    intro W W' a b ha hb u φ φ' e hφ hφ'
    subst e
    rfl
  -- The extracted vertical arrow of a relation arrow, read over an arbitrary base `W`.
  let Ψr : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj) {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (hW : r.base = W),
      (𝒳.X.toSchPseudofunctor.map
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
            ((hf_base r.x).trans (r.hx.trans hW)).symm) :
            W.left.obj ⟶ ((f.toFunctor ⋙
              toCatFiberedInGroupoidsToObj B S hS 𝒳).obj r.x).base.left.obj).op.toLoc)).toFunctor.obj
          ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj r.x).fiber ⟶
        (𝒳.X.toSchPseudofunctor.map
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
            ((hf_base r.y).trans (r.hy.trans hW)).symm) :
            W.left.obj ⟶ ((f.toFunctor ⋙
              toCatFiberedInGroupoidsToObj B S hS 𝒳).obj r.y).base.left.obj).op.toLoc)).toFunctor.obj
          ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj r.y).fiber :=
    fun r {W} hW =>
      ψ ((hf_base r.x).trans (r.hx.trans hW)) ((hf_base r.y).trans (r.hy.trans hW)) (𝟙 W)
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map r.iso.hom)
          (by
            subst hW
            haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 r.base)
                r.iso.hom := r.vertical
            exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 r.base) r.iso.hom) ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _
  -- The homomorphism of the built comparison isomorphism, read over an arbitrary base `W`.
  let kW : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj) {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (hW : r.base = W),
      (A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.obj
          (ULift.up (Discrete.mk (eqToHom
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (r.hy.trans hW).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom))) ⟶
        (A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.obj
          (ULift.up (Discrete.mk (eqToHom
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (r.hx.trans hW).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom))) :=
    fun r {W} hW =>
      (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp r.y (r.hy.trans hW)
          ((hPA_base r.y).trans (r.hy.trans hW))).hom ≫
        inv (θvert r.y (r.hy.trans hW)) ≫ inv (Ψr r hW) ≫ θvert r.x (r.hx.trans hW) ≫
        (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp r.x (r.hx.trans hW)
          ((hPA_base r.x).trans (r.hx.trans hW))).inv
  -- The representing point named by a relation arrow over any base `W`: its isomorphism is
  -- the built comparison isomorphism at `W`, up to label transport. Proved for arbitrary `W`
  -- so that the base equality can be eliminated.
  have hsecW : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj) {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (hW : r.base = W)
      (ρ : Rrep.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))
      (hρ : ρ ∈ (spaceRestriction B S hS Rrep.space
        (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op W)),
      Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep r hW = ⟨ρ, hρ⟩ →
      ∃ (e1 : (Rrep.objOf ρ).fst =
          ULift.up (Discrete.mk (eqToHom
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (r.hy.trans hW).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom)))
        (e2 : (Rrep.objOf ρ).snd =
          ULift.up (Discrete.mk (eqToHom
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (r.hx.trans hW).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom))),
        (Rrep.objOf ρ).iso.hom =
          eqToHom (congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.obj z) e1) ≫
            kW r hW ≫
          eqToHom (congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.obj z) e2.symm) := by
    intro r W hW ρ hρ hsec
    subst hW
    obtain ⟨ρ', hρ', e1, e2, hGobj, hiso⟩ := hobj r
    have hsec' : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep r rfl = ⟨ρ', hρ'⟩ := by
      rw [Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj_of_hom_functor_eq eRep G heRep r rfl
        (by rw [hGobj]; rfl)]
      have hsub : (⟨G.obj r, by rw [hGobj]; rfl⟩ :
          (Stacks.CategoryTheory.presheafOfCategories
            ((spaceRestriction B S hS Rrep.space
              (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).p.Fiber
            r.base) =
          ⟨Pseudofunctor.CoGrothendieck.mk r.base (Discrete.mk ⟨ρ', hρ'⟩), rfl⟩ :=
        Subtype.ext hGobj
      exact congrArg _ hsub
    have hρρ : ρ = ρ' := congrArg Subtype.val (hsec.symm.trans hsec')
    subst hρρ
    exact ⟨e1, e2, hiso⟩
  -- The three named points, read over `c.base`.
  have hWc : rc.base = c.base := rfl
  obtain ⟨eLx, eRx, hφx⟩ := hsecW c.x c.hx ρx hρx hsecx
  obtain ⟨eLy, eRy, hφy⟩ := hsecW c.y c.hy ρy hρy hsecy
  obtain ⟨eLc, eRc, hφc⟩ := hsecW rc hWc ρc hρc hsecc
  have hby := hlabelOf hab (c.x.hy.trans c.hx) (c.y.hx.trans c.hy)
  -- The middle extracted arrow, with `c.iso.hom` replaced by its `eqToHom` form.
  have hΨmid : ψ hb1 ha2 (𝟙 c.base)
        ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map c.iso.hom) hliftmid =
      ψ hb1 ha2 (𝟙 c.base)
        ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom hab)) hliftmid' :=
    hψcongr hb1 ha2 (𝟙 c.base) (congrArg _ hcmid) hliftmid hliftmid'
  have hΨc : Ψr rc hWc =
      Ψr c.x c.hx ≫
        (ψ hb1 ha2 (𝟙 c.base)
          ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).map (eqToHom hab))
          hliftmid' ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op c.base.left.obj))).hom.toNatTrans.app _) ≫
        Ψr c.y c.hy :=
    hΨcomp.trans (congrArg (fun t => Ψr c.x c.hx ≫ (t ≫ _) ≫ Ψr c.y c.hy) hΨmid)
  -- Two pieces of pure category algebra in the fibre over `c.base`.
  have alg : ∀ {Ly Py Fy Fyx Pyx Lyx Lxy Pxy Fxy Fx Px Lx :
        ↑(𝒳.X.toSchPseudofunctor.obj (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base))))}
      (ay : Ly ≅ Py) (ty : Fy ⟶ Py) {_ : IsIso ty}
      (ψy : Fyx ⟶ Fy) {_ : IsIso ψy} (tyx : Fyx ⟶ Pyx) (ayx : Lyx ≅ Pyx)
      (e : Lyx ⟶ Lxy) (axy : Lxy ≅ Pxy) (txy : Fxy ⟶ Pxy) {_ : IsIso txy}
      (ψx : Fx ⟶ Fxy) {_ : IsIso ψx} (tx : Fx ⟶ Px) (ax : Lx ≅ Px)
      (ψm : Fxy ⟶ Fyx) {_ : IsIso ψm} (ψc : Fx ⟶ Fy) {_ : IsIso ψc}
      (_ : ψc = ψx ≫ ψm ≫ ψy)
      (_ : tyx ≫ inv ayx.hom ≫ e ≫ axy.hom ≫ inv txy = inv ψm),
      ay.hom ≫ inv ty ≫ inv ψc ≫ tx ≫ ax.inv =
        (ay.hom ≫ inv ty ≫ inv ψy ≫ tyx ≫ ayx.inv) ≫ e ≫
          (axy.hom ≫ inv txy ≫ inv ψx ≫ tx ≫ ax.inv) := by
    intro Ly Py Fy Fyx Pyx Lyx Lxy Pxy Fxy Fx Px Lx ay ty _ ψy _ tyx ayx e axy txy _ ψx _ tx ax
      ψm _ ψc _ hc hm
    subst hc
    simp only [IsIso.inv_comp, ← hm, IsIso.Iso.inv_hom, Category.assoc]
  have hrefl : ∀ {P Q R T :
        ↑(𝒳.X.toSchPseudofunctor.obj (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base))))}
      (h1 : P = P) (h2 : T = T) (a : P ⟶ Q) (b : Q ⟶ R) (d : R ⟶ T),
      a ≫ b ≫ d = eqToHom h1 ≫ a ≫ b ≫ d ≫ eqToHom h2 := by
    intro P Q R T h1 h2 a b d
    simp
  -- The built homomorphism of the composite is the composite of the factor ones.
  have hk : kW rc hWc = kW c.y c.hy ≫ eqToHom (congrArg (fun z => (A.map.app
      (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z) hby) ≫
      kW c.x c.hx :=
    alg _ _ _ _ _ _ _ _ _ _ _ _ _ hΨc hmid2'
  exact eqToHom_transport_comp_three
    (fun z => (A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c.base)))).toFunctor.obj z)
    eLc eRc eLy eRy eLx eRx rfl hby rfl hφc hφy hφx (hk.trans (hrefl _ _ _ _ _))

end HodgeAtoms.Stack.StacksBridge
