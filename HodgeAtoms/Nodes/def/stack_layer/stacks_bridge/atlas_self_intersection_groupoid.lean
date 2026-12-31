module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import StacksFrontier.CategoryTheory.TwoYoneda.Basic
public import StacksFrontier.AlgebraicGeometry.Stacks.ChangeOfBigSiteAlgebraicStack
public import StacksFrontier.Deformation.Groupoid.Internal
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_self_intersection_eU
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_self_intersection_eR

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The self-intersection of the atlas point of `X|_B` given by a smooth atlas with scheme
identified with `W` is represented by the arrow space of `G`, compatibly with source,
target and composition. -/
@[blueprint "atlas_self_intersection_groupoid"]
theorem exists_selfIntersection_atlasPoint_groupoid
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A'}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (R : SchemePresheaf.{u}) (qR : R ⟶ yoneda.obj S)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
    (hpt : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p)))
    (hoverS : s ≫ yoneda.map (B.inclusion.map W.hom) = qR)
    (hoverT : t ≫ yoneda.map (B.inclusion.map W.hom) = qR)
    (hoverC : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (p : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))),
      qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p) =
        qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.val.1)
    (ιU : (spaceRestriction B S hS (yoneda.obj W.left.obj)
        (yoneda.map (B.inclusion.map W.hom))).toFunctor ≅ G.objects.obj)
    (ιR : (spaceRestriction B S hS R qR).toFunctor ≅ G.arrows.obj)
    (hcompS : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
        (x : (spaceRestriction B S hS R qR).toFunctor.obj X),
      ιU.hom.app X ⟨s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, by
        rw [mem_spaceRestriction_iff]
        show (yoneda.map (B.inclusion.map W.hom)).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
          B.inclusion.map X.unop.hom
        have h1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 =
            B.inclusion.map X.unop.hom := (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
        have h2 := congrFun (congrArg (fun α => α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverS) x.1
        simpa using h2.trans h1⟩ =
        G.source.hom.app X (ιR.hom.app X x))
    (hcompT : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
        (x : (spaceRestriction B S hS R qR).toFunctor.obj X),
      ιU.hom.app X ⟨t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, by
        rw [mem_spaceRestriction_iff]
        show (yoneda.map (B.inclusion.map W.hom)).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
          B.inclusion.map X.unop.hom
        have h1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 =
            B.inclusion.map X.unop.hom := (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
        have h2 := congrFun (congrArg (fun α => α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverT) x.1
        simpa using h2.trans h1⟩ =
        G.target.hom.app X (ιR.hom.app X x))
    (hcompC : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (p : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)))
      (h1 : p.val.1 ∈ (spaceRestriction B S hS R qR).obj X)
      (h2 : p.val.2 ∈ (spaceRestriction B S hS R qR).obj X),
      ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p, by
        rw [mem_spaceRestriction_iff]
        show qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p) =
          B.inclusion.map X.unop.hom
        rw [hoverC X p]
        exact (mem_spaceRestriction_iff B S hS R qR X p.val.1).1 h1⟩ =
        G.toGroupoidInFunctors.comp.app X
          ⟨(ιR.hom.app X ⟨p.val.1, h1⟩, ιR.hom.app X ⟨p.val.2, h2⟩), by
            show G.source.hom.app X (ιR.hom.app X ⟨p.val.1, h1⟩) =
              G.target.hom.app X (ιR.hom.app X ⟨p.val.2, h2⟩)
            rw [← hcompS X ⟨p.val.1, h1⟩, ← hcompT X ⟨p.val.2, h2⟩]
            exact congrArg _ (Subtype.ext p.property)⟩)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (Rrep : SpaceRep A.map A.map) (eW : A.U ≅ W.left.obj) (eR : Rrep.space ≅ R)
    (hAU : B.Contains A.U)
    (heW : eW.hom ≫ B.inclusion.map W.hom = 𝒳.atlasStr A)
    (hcompat : (∀ (b : Scheme.{u}ᵒᵖ) (r : R.obj b),
        ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b r)))).fst =
          ULift.up (Discrete.mk ((yoneda.map eW.inv).app b (s.app b r))) ∧
        ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b r)))).snd =
          ULift.up (Discrete.mk ((yoneda.map eW.inv).app b (t.app b r)))))
    (hcompcompat : (∀ (b : Scheme.{u}ᵒᵖ)
        (p : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj b),
        ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b (c.app b p))))).iso.hom =
          eqToHom (congrArg (fun z => (A.map.app ⟨b⟩).toFunctor.obj z) ((hcompat b (c.app b p)).1.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map eW.inv).app b z))) ((Classical.choice (hpt b)).source_comp p.val.1 p.val.2 p.property)).trans (hcompat b p.val.2).1.symm))) ≫
            ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b p.val.2)))).iso.hom ≫
            eqToHom (congrArg (fun z => (A.map.app ⟨b⟩).toFunctor.obj z) ((hcompat b p.val.2).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map eW.inv).app b z))) (p.property.symm)).trans (hcompat b p.val.1).1.symm))) ≫
            ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b p.val.1)))).iso.hom ≫
            eqToHom (congrArg (fun z => (A.map.app ⟨b⟩).toFunctor.obj z) ((hcompat b p.val.1).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map eW.inv).app b z))) (((Classical.choice (hpt b)).target_comp p.val.1 p.val.2 p.property).symm)).trans (hcompat b (c.app b p)).2.symm)))))    :
    let V := Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
    let x : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber V :=
      ⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨V, (A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
          ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩
    let f := Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
      (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids V x
    ∃ (eU : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p
        (Stacks.CategoryTheory.presheafOfCategories (G.objects.obj ⋙ typeToCat)).p)
      (eR : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.p
        (Stacks.CategoryTheory.presheafOfCategories (G.arrows.obj ⋙ typeToCat)).p),
      ∃ (hs : Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationSourceMap eU eR =
          G.source.hom)
        (ht : Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationTargetMap eU eR =
          G.target.hom),
        ∀ (T : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (p),
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.compositionLaw eU eR
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.isFiberedInSetoids_source eU)).app T p =
          G.toGroupoidInFunctors.comp.app T ⟨p.val,
            (congrArg (fun α => α.app T p.val.1) hs).symm.trans
              (p.property.trans (congrArg (fun α => α.app T p.val.2) ht))⟩ := by
  classical
  obtain ⟨eU, heU⟩ := exists_equivalenceOver_atlas_objects B S hS W ιU 𝒳 A eW hAU heW
  obtain ⟨eR, heRsec, heRcomp⟩ := exists_equivalenceOver_atlas_arrows B S hS W R qR s t c
    hpt hoverS hoverT hoverC ιU ιR hcompS hcompT hcompC 𝒳 A Rrep eW eR hAU heW hcompat
    hcompcompat
  choose ρ hρmem hρsec hρs hρt using heRsec
  have hmem_s : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (x : (spaceRestriction B S hS R qR).toFunctor.obj X),
      s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS (yoneda.obj W.left.obj)
          (yoneda.map (B.inclusion.map W.hom))).obj X := by
    intro X x
    rw [mem_spaceRestriction_iff]
    show (yoneda.map (B.inclusion.map W.hom)).app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
      B.inclusion.map X.unop.hom
    have h1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 =
        B.inclusion.map X.unop.hom := (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
    have h2 := congrFun (congrArg (fun α => α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverS) x.1
    simpa using h2.trans h1
  have hmem_t : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (x : (spaceRestriction B S hS R qR).toFunctor.obj X),
      t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS (yoneda.obj W.left.obj)
          (yoneda.map (B.inclusion.map W.hom))).obj X := by
    intro X x
    rw [mem_spaceRestriction_iff]
    show (yoneda.map (B.inclusion.map W.hom)).app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
      B.inclusion.map X.unop.hom
    have h1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 =
        B.inclusion.map X.unop.hom := (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
    have h2 := congrFun (congrArg (fun α => α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverT) x.1
    simpa using h2.trans h1
  have hs_eq : Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationSourceMap eU eR =
      G.source.hom := by
    ext X x
    obtain ⟨r, hr, hrsec⟩ := Stacks.CategoryTheory.PresheafOfCategories.exists_sectionOfObj eR x
    obtain ⟨uy, hysec, hy1⟩ := heU X r.y (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr)
    have hρx : ιR.hom.app X ⟨ρ X r hr, hρmem X r hr⟩ = x :=
      (hρsec X r hr).symm.trans hrsec
    have huy : uy = ⟨s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (ρ X r hr),
        hmem_s X ⟨ρ X r hr, hρmem X r hr⟩⟩ :=
      Subtype.ext (hy1.trans (hρs X r hr).symm)
    calc (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationSourceMap eU eR).app X x
        = (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationSourceMap eU eR).app X
            (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r hr) :=
          congrArg _ hrsec.symm
      _ = Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eU r.y
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr) :=
          Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationSourceMap_sectionOfObj eU eR r hr
      _ = ιU.hom.app X uy := hysec
      _ = G.source.hom.app X (ιR.hom.app X ⟨ρ X r hr, hρmem X r hr⟩) := by
          rw [huy]
          exact hcompS X ⟨ρ X r hr, hρmem X r hr⟩
      _ = G.source.hom.app X x := congrArg _ hρx
  have ht_eq : Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationTargetMap eU eR =
      G.target.hom := by
    ext X x
    obtain ⟨r, hr, hrsec⟩ := Stacks.CategoryTheory.PresheafOfCategories.exists_sectionOfObj eR x
    obtain ⟨ux, hxsec, hx1⟩ := heU X r.x (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr)
    have hρx : ιR.hom.app X ⟨ρ X r hr, hρmem X r hr⟩ = x :=
      (hρsec X r hr).symm.trans hrsec
    have hux : ux = ⟨t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (ρ X r hr),
        hmem_t X ⟨ρ X r hr, hρmem X r hr⟩⟩ :=
      Subtype.ext (hx1.trans (hρt X r hr).symm)
    calc (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationTargetMap eU eR).app X x
        = (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationTargetMap eU eR).app X
            (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r hr) :=
          congrArg _ hrsec.symm
      _ = Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eU r.x
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr) :=
          Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationTargetMap_sectionOfObj eU eR r hr
      _ = ιU.hom.app X ux := hxsec
      _ = G.target.hom.app X (ιR.hom.app X ⟨ρ X r hr, hρmem X r hr⟩) := by
          rw [hux]
          exact hcompT X ⟨ρ X r hr, hρmem X r hr⟩
      _ = G.target.hom.app X x := congrArg _ hρx
  refine ⟨eU, eR, hs_eq, ht_eq, ?_⟩
  intro T p
  obtain ⟨r1, hr1, hr1sec⟩ := Stacks.CategoryTheory.PresheafOfCategories.exists_sectionOfObj eR p.val.1
  obtain ⟨r2, hr2, hr2sec⟩ := Stacks.CategoryTheory.PresheafOfCategories.exists_sectionOfObj eR p.val.2
  have hρ1 : ιR.hom.app T ⟨ρ T r1 hr1, hρmem T r1 hr1⟩ = p.val.1 :=
    (hρsec T r1 hr1).symm.trans hr1sec
  have hρ2 : ιR.hom.app T ⟨ρ T r2 hr2, hρmem T r2 hr2⟩ = p.val.2 :=
    (hρsec T r2 hr2).symm.trans hr2sec
  obtain ⟨u1, h1sec, h1eq⟩ := heU T r1.y
    (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1)
  obtain ⟨u2, h2sec, h2eq⟩ := heU T r2.x
    (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2)
  have hsec_eq : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eU r1.y
        (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1) =
      Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eU r2.x
        (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2) := by
    calc Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eU r1.y
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1)
        = (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationSourceMap eU eR).app T
            (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r1 hr1) :=
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationSourceMap_sectionOfObj
            eU eR r1 hr1).symm
      _ = (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationSourceMap eU eR).app T
            p.val.1 := congrArg _ hr1sec
      _ = (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationTargetMap eU eR).app T
            p.val.2 := p.property
      _ = (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationTargetMap eU eR).app T
            (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r2 hr2) := congrArg _ hr2sec.symm
      _ = Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eU r2.x
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2) :=
          Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationTargetMap_sectionOfObj
            eU eR r2 hr2
  have hu_eq : u1 = u2 := by
    have h : ιU.hom.app T u1 = ιU.hom.app T u2 := by
      rw [← h1sec, ← h2sec]
      exact hsec_eq
    have h2 := congrArg (ιU.inv.app T) h
    simpa using h2
  have hpairR : s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T.unop)) (ρ T r1 hr1) =
      t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T.unop)) (ρ T r2 hr2) := by
    calc s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T.unop)) (ρ T r1 hr1)
        = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r1.y.hom ≫ eW.hom := hρs T r1 hr1
      _ = u1.1 := h1eq.symm
      _ = u2.1 := congrArg Subtype.val hu_eq
      _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r2.x.hom ≫ eW.hom := h2eq
      _ = t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T.unop)) (ρ T r2 hr2) :=
          (hρt T r2 hr2).symm
  have hmap_eq : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : X = Y),
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h) =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h) := fun h => by
    cases h
    rfl
  have hhom : eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).symm ≫
        r1.y.hom =
      eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2).symm ≫
        r2.x.hom := by
    apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
    have hcancel : eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r1.y.hom =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2).symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r2.x.hom := by
      have h := congrArg Subtype.val hu_eq
      rw [h1eq, h2eq] at h
      have h2 := congrArg (· ≫ eW.inv) h
      simpa [Category.assoc] using h2
    calc (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
          (eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).symm ≫
            r1.y.hom)
        = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r1.y.hom :=
          (Functor.map_comp _ _ _).trans
            (congrArg (· ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r1.y.hom)
              (hmap_eq _))
      _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r2.x.hom := hcancel
      _ = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
            (eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2).symm ≫
              r2.x.hom) :=
          ((Functor.map_comp _ _ _).trans
            (congrArg (· ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r2.x.hom)
              (hmap_eq _))).symm
  have hgen : ∀ {X Y Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : X = Y) (f : X ⟶ Z),
      eqToHom h ≫ (eqToHom h.symm ≫ f) = f := by
    intro X Y Z h f
    cases h
    simp
  let eIso : r1.y ≅ r2.x := Over.isoMk
    (eqToIso ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).trans
      (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2).symm)) (by
      have step1 : eqToHom ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).trans
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2).symm) ≫
            r2.x.hom =
          eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1) ≫
              (eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2).symm ≫
                r2.x.hom) :=
          (congrArg (· ≫ r2.x.hom) (CategoryTheory.eqToHom_trans _ _).symm).trans
            (Category.assoc _ _ _)
      have step2 : eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1) ≫
              (eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2).symm ≫
                r2.x.hom) =
          eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1) ≫
              (eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).symm ≫
                r1.y.hom) := congrArg
            (eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1) ≫ ·)
            hhom.symm
      have step3 : eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1) ≫
              (eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).symm ≫
                r1.y.hom) =
          r1.y.hom := hgen _ _
      exact step1.trans (step2.trans step3))
  have hhe : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).val.p.IsHomLift (𝟙 T.unop) eIso.hom := by
    apply CategoryTheory.IsHomLift.of_fac _ _ _
      (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1)
      (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2)
    show (𝟙 T.unop) = eqToHom
        (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).symm ≫
          eqToHom ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y hr1).trans
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2).symm) ≫
          eqToHom (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x hr2)
    simp [eqToHom_trans]
  let xcomp := Stacks.AlgebraicGeometry.Stack.SelfIntersection.composableMk hr1 hr2
    (Stacks.CategoryTheory.Functor.Fiber.isoMk eIso hhe)
  have hmem_c : c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T.unop))
        ⟨(ρ T r1 hr1, ρ T r2 hr2), hpairR⟩ ∈ (spaceRestriction B S hS R qR).obj T := by
    rw [mem_spaceRestriction_iff]
    show qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T.unop))
        (c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T.unop))
          ⟨(ρ T r1 hr1, ρ T r2 hr2), hpairR⟩) =
      B.inclusion.map T.unop.hom
    rw [hoverC T ⟨(ρ T r1 hr1, ρ T r2 hr2), hpairR⟩]
    exact (mem_spaceRestriction_iff B S hS R qR T _).1 (hρmem T r1 hr1)
  have hρcomp_eq : ρ T ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)))
        (toCatFiberedInGroupoids B S hS 𝒳)
        (Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
          (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))
          ⟨toCatFiberedInGroupoidsObj B S hS
            (⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A),
              (A.map.app (.mk (op A.U))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
              ToBigFppfObj B S hS 𝒳),
            toCatFiberedInGroupoids_p_obj B S hS _⟩)).toFunctor.obj xcomp)
      (Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition_obj_over rfl) =
    c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T.unop))
      ⟨(ρ T r1 hr1, ρ T r2 hr2), hpairR⟩ :=
    heRcomp xcomp (ρ T r1 hr1) (ρ T r2 hr2) _ (hρmem T r1 hr1) (hρmem T r2 hr2)
      (hρmem T _ _) (hρsec T r1 hr1) (hρsec T r2 hr2) (hρsec T _ _) hpairR
  have hp_eq : p = ⟨(Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r1 hr1,
        Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r2 hr2),
      Stacks.AlgebraicGeometry.Stack.SelfIntersection.composable_sectionOfObj_compatible
        eU eR xcomp⟩ :=
    Subtype.ext (Prod.ext hr1sec.symm hr2sec.symm)
  have step1 : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.compositionLaw eU eR
        (Stacks.AlgebraicGeometry.Stack.SelfIntersection.isFiberedInSetoids_source eU)).app T p =
      (Stacks.AlgebraicGeometry.Stack.SelfIntersection.compositionLaw eU eR
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.isFiberedInSetoids_source eU)).app T
          ⟨(Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r1 hr1,
            Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r2 hr2),
          Stacks.AlgebraicGeometry.Stack.SelfIntersection.composable_sectionOfObj_compatible
            eU eR xcomp⟩ :=congrArg (fun q => (Stacks.AlgebraicGeometry.Stack.SelfIntersection.compositionLaw eU eR
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.isFiberedInSetoids_source eU)).app T q) hp_eq
  have step2 : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.compositionLaw eU eR
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.isFiberedInSetoids_source eU)).app T
          ⟨(Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r1 hr1,
            Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r2 hr2),
          Stacks.AlgebraicGeometry.Stack.SelfIntersection.composable_sectionOfObj_compatible
            eU eR xcomp⟩ =
      Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR
          ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
              (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)))
            (toCatFiberedInGroupoids B S hS 𝒳)
            (Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
              (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
              (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))
              ⟨toCatFiberedInGroupoidsObj B S hS
                (⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A),
                  (A.map.app (.mk (op A.U))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
                  ToBigFppfObj B S hS 𝒳),
                toCatFiberedInGroupoids_p_obj B S hS _⟩)).toFunctor.obj xcomp)
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition_obj_over rfl) :=
      Stacks.AlgebraicGeometry.Stack.SelfIntersection.compositionLaw_app_sectionOfObj eU eR (Stacks.AlgebraicGeometry.Stack.SelfIntersection.isFiberedInSetoids_source eU) xcomp
  have step3 : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR
          ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
              (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)))
            (toCatFiberedInGroupoids B S hS 𝒳)
            (Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
              (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
              (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))
              ⟨toCatFiberedInGroupoidsObj B S hS
                (⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A),
                  (A.map.app (.mk (op A.U))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
                  ToBigFppfObj B S hS 𝒳),
                toCatFiberedInGroupoids_p_obj B S hS _⟩)).toFunctor.obj xcomp)
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition_obj_over rfl) =
      ιR.hom.app T ⟨ρ T ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
              (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)))
            (toCatFiberedInGroupoids B S hS 𝒳)
            (Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
              (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
              (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))
              ⟨toCatFiberedInGroupoidsObj B S hS
                (⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A),
                  (A.map.app (.mk (op A.U))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
                  ToBigFppfObj B S hS 𝒳),
                toCatFiberedInGroupoids_p_obj B S hS _⟩)).toFunctor.obj xcomp)
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition_obj_over rfl),
          hρmem T _ _⟩ :=hρsec T _ _
  have step4 : ιR.hom.app T ⟨ρ T ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
              (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)))
            (toCatFiberedInGroupoids B S hS 𝒳)
            (Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
              (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
              (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))
              ⟨toCatFiberedInGroupoidsObj B S hS
                (⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A),
                  (A.map.app (.mk (op A.U))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
                  ToBigFppfObj B S hS 𝒳),
                toCatFiberedInGroupoids_p_obj B S hS _⟩)).toFunctor.obj xcomp)
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition_obj_over rfl),
          hρmem T _ _⟩ =
      ιR.hom.app T ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T.unop))
          ⟨(ρ T r1 hr1, ρ T r2 hr2), hpairR⟩, hmem_c⟩ :=congrArg _ (Subtype.ext hρcomp_eq)
  have step5 : ιR.hom.app T ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T.unop))
          ⟨(ρ T r1 hr1, ρ T r2 hr2), hpairR⟩, hmem_c⟩ =
      G.toGroupoidInFunctors.comp.app T
          ⟨(ιR.hom.app T ⟨ρ T r1 hr1, hρmem T r1 hr1⟩,
            ιR.hom.app T ⟨ρ T r2 hr2, hρmem T r2 hr2⟩), by
            show G.source.hom.app T (ιR.hom.app T ⟨ρ T r1 hr1, hρmem T r1 hr1⟩) =
              G.target.hom.app T (ιR.hom.app T ⟨ρ T r2 hr2, hρmem T r2 hr2⟩)
            rw [hρ1, hρ2]
            exact (congrArg (fun α => α.app T p.val.1) hs_eq).symm.trans
              (p.property.trans (congrArg (fun α => α.app T p.val.2) ht_eq))⟩ :=hcompC T ⟨(ρ T r1 hr1, ρ T r2 hr2), hpairR⟩ (hρmem T r1 hr1) (hρmem T r2 hr2)
  have step6 : G.toGroupoidInFunctors.comp.app T
          ⟨(ιR.hom.app T ⟨ρ T r1 hr1, hρmem T r1 hr1⟩,
            ιR.hom.app T ⟨ρ T r2 hr2, hρmem T r2 hr2⟩), by
            show G.source.hom.app T (ιR.hom.app T ⟨ρ T r1 hr1, hρmem T r1 hr1⟩) =
              G.target.hom.app T (ιR.hom.app T ⟨ρ T r2 hr2, hρmem T r2 hr2⟩)
            rw [hρ1, hρ2]
            exact (congrArg (fun α => α.app T p.val.1) hs_eq).symm.trans
              (p.property.trans (congrArg (fun α => α.app T p.val.2) ht_eq))⟩ =
      G.toGroupoidInFunctors.comp.app T ⟨p.val,
          (congrArg (fun α => α.app T p.val.1) hs_eq).symm.trans
            (p.property.trans (congrArg (fun α => α.app T p.val.2) ht_eq))⟩ :=congrArg _ (Subtype.ext (Prod.ext hρ1 hρ2))
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans (step6)))))

end HodgeAtoms.Stack.StacksBridge
