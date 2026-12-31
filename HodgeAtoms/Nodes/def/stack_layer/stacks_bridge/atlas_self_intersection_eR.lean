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
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_self_intersection_eRrep
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import StacksFrontier.AlgebraicGeometry.Stacks.RepresentingMapTransport
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The arrow-space equivalence for the atlas self-intersection: the relation of the atlas
point `f` is equivalent over the site to the category of elements of the arrow space of `G`,
the section named by an arrow of the relation corresponds under `ιR` to an `R`-point whose
source and target are the underlying scheme morphisms composed with `eW`, and the composite
arrow corresponds to the composite `R`-point under `c`. -/
@[blueprint "atlas_self_intersection_eR"]
theorem exists_equivalenceOver_atlas_arrows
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
            eqToHom (congrArg (fun z => (A.map.app ⟨b⟩).toFunctor.obj z) ((hcompat b p.val.1).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map eW.inv).app b z))) (((Classical.choice (hpt b)).target_comp p.val.1 p.val.2 p.property).symm)).trans (hcompat b (c.app b p)).2.symm))))) :
    let V := Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
    let x : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber V :=
      ⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨V, (A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
          ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩
    let f := Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
      (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids V x
    ∃ (eR : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.p
        (Stacks.CategoryTheory.presheafOfCategories (G.arrows.obj ⋙ typeToCat)).p),
      (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
        (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj)
        (h : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.p.obj r = X.unop),
        ∃ (ρ : R.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)))
          (hρ : ρ ∈ (spaceRestriction B S hS R qR).obj X),
          Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR r h = ιR.hom.app X ⟨ρ, hρ⟩ ∧
          s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) ρ =
            eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
              (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y h).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom ≫ eW.hom ∧
          t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) ρ =
            eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
              (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x h).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom ≫ eW.hom) ∧
      (∀ (x : Stacks.AlgebraicGeometry.Stack.SelfIntersection.composable B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f)
        (ρx ρy ρc : R.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))
        (hρx : ρx ∈ (spaceRestriction B S hS R qR).obj (op x.base))
        (hρy : ρy ∈ (spaceRestriction B S hS R qR).obj (op x.base))
        (hρc : ρc ∈ (spaceRestriction B S hS R qR).obj (op x.base))
        (hsecx : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR x.x x.hx =
          ιR.hom.app (op x.base) ⟨ρx, hρx⟩)
        (hsecy : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR x.y x.hy =
          ιR.hom.app (op x.base) ⟨ρy, hρy⟩)
        (hsecc : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eR
            ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition B S hS
              (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
              (toCatFiberedInGroupoids B S hS 𝒳) f).toFunctor.obj x)
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition_obj_over rfl) =
          ιR.hom.app (op x.base) ⟨ρc, hρc⟩)
        (hpair : s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)) ρx =
          t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)) ρy),
        ρc = c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)) ⟨(ρx, ρy), hpair⟩) := by
  classical
  obtain ⟨eRep, hsecRep, hcompRep⟩ :=
    exists_equivalenceOver_atlas_arrows_rep B S hS 𝒳 A Rrep hAU
  -- The isomorphism `eR` lies over `S`: `eR.hom ≫ qR` is the structure map of `Rrep.space`.
  have heWinv : eW.inv ≫ 𝒳.atlasStr A = B.inclusion.map W.hom := by
    rw [← heW, ← Category.assoc, eW.inv_hom_id, Category.id_comp]
  have hfR : eR.hom ≫ qR = Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A) := by
    ext b ρ'
    have hinv : eR.inv.app b (eR.hom.app b ρ') = ρ' := by
      have h := congrArg (fun α : Rrep.space ⟶ Rrep.space => α.app b ρ') eR.hom_inv_id
      simpa using h
    have hsnd : (Rrep.objOf ρ').snd =
        ULift.up (Discrete.mk ((yoneda.map eW.inv).app b
          (t.app b (eR.hom.app b ρ')))) := by
      have h := (hcompat b (eR.hom.app b ρ')).2
      rwa [hinv] at h
    have htb : Rrep.toBase.app b ρ' = t.app b (eR.hom.app b ρ') ≫ eW.inv := by
      rw [SpaceRep.toBase_app, hsnd]
      rfl
    have hq : qR.app b (eR.hom.app b ρ') =
        t.app b (eR.hom.app b ρ') ≫ B.inclusion.map W.hom := by
      have h := congrArg (fun α : R ⟶ yoneda.obj S => α.app b (eR.hom.app b ρ')) hoverT
      simpa using h.symm
    show qR.app b (eR.hom.app b ρ') =
      (yoneda.map (𝒳.atlasStr A)).app b (Rrep.toBase.app b ρ')
    rw [hq, htb]
    show t.app b (eR.hom.app b ρ') ≫ B.inclusion.map W.hom =
      (t.app b (eR.hom.app b ρ') ≫ eW.inv) ≫ 𝒳.atlasStr A
    rw [Category.assoc, heWinv]
  have hfRinv : eR.inv ≫ (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A)) = qR := by
    calc eR.inv ≫ (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))
        = eR.inv ≫ (eR.hom ≫ qR) := congrArg _ hfR.symm
      _ = qR := by rw [← Category.assoc, eR.inv_hom_id, Category.id_comp]
  -- Transport the representing-space equivalence along `eR` and `ιR`.
  let j : (spaceRestriction B S hS Rrep.space
        (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ≅
      (spaceRestriction B S hS R qR).toFunctor :=
    NatIso.ofComponents (fun X => ⟨(spaceRestrictionMap eR.hom hfR).app X,
      (spaceRestrictionMap eR.inv hfRinv).app X, by
        ext ⟨ρ', hρ'⟩
        apply Subtype.ext
        show ((spaceRestrictionMap eR.inv hfRinv).app X
          ((spaceRestrictionMap eR.hom hfR).app X ⟨ρ', hρ'⟩)).1 = ρ'
        rw [spaceRestrictionMap_app, spaceRestrictionMap_app]
        have h := congrArg (fun α : Rrep.space ⟶ Rrep.space => α.app _ ρ') eR.hom_inv_id
        simpa using h, by
        ext ⟨ρ', hρ'⟩
        apply Subtype.ext
        show ((spaceRestrictionMap eR.hom hfR).app X
          ((spaceRestrictionMap eR.inv hfRinv).app X ⟨ρ', hρ'⟩)).1 = ρ'
        rw [spaceRestrictionMap_app, spaceRestrictionMap_app]
        have h := congrArg (fun α : R ⟶ R => α.app _ ρ') eR.inv_hom_id
        simpa using h⟩) (by
      intro X Y f
      ext ⟨ρ', hρ'⟩
      apply Subtype.ext
      show ((spaceRestrictionMap eR.hom hfR).app Y
          ((spaceRestriction B S hS Rrep.space
            (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor.map f
            ⟨ρ', hρ'⟩)).1 =
        ((spaceRestriction B S hS R qR).toFunctor.map f
          ((spaceRestrictionMap eR.hom hfR).app X ⟨ρ', hρ'⟩)).1
      rw [spaceRestrictionMap_app]
      have hmap : ∀ {F : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S}
          {W W' : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ} (g : W ⟶ W')
          (x : (spaceRestriction B S hS F q).toFunctor.obj W),
          ((spaceRestriction B S hS F q).toFunctor.map g x).1 =
            F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.unop).op x.1 :=
        fun g x => rfl
      rw [hmap, hmap, spaceRestrictionMap_app]
      exact eR.hom.naturality_apply _ ρ')
  refine ⟨eRep.trans (Stacks.CategoryTheory.PresheafOfCategories.equivalenceOverOfIso (j.trans ιR)), ?_, ?_⟩
  · intro X r h
    obtain ⟨ρ', hρ', hsec, hfst, hsnd⟩ := hsecRep X r h
    have hρ : eR.hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) ρ' ∈
        (spaceRestriction B S hS R qR).obj X := by
      rw [mem_spaceRestriction_iff]
      have h1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          (eR.hom.app _ ρ') =
          (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A)).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) ρ' := by
        have hh := congrArg (fun α : Rrep.space ⟶ yoneda.obj S => α.app _ ρ') hfR
        simpa using hh
      rw [h1]
      exact (mem_spaceRestriction_iff B S hS Rrep.space _ X ρ').1 hρ'
    refine ⟨eR.hom.app _ ρ', hρ, ?_, ?_, ?_⟩
    · calc Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (eRep.trans (Stacks.CategoryTheory.PresheafOfCategories.equivalenceOverOfIso (j.trans ιR))) r h
        = (j.trans ιR).hom.app (op X.unop)
            (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep r h) :=
          Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj_trans_equivalenceOverOfIso _ _ _ _
      _ = (j.trans ιR).hom.app (op X.unop) ⟨ρ', hρ'⟩ := congrArg _ hsec
      _ = ιR.hom.app (op X.unop) (j.hom.app (op X.unop) ⟨ρ', hρ'⟩) := rfl
      _ = ιR.hom.app X ⟨eR.hom.app _ ρ', hρ⟩ :=
          congrArg (fun y => ιR.hom.app (op X.unop) y)
            (Subtype.ext (spaceRestrictionMap_app eR.hom hfR _ _))
    · have hinv : eR.inv.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          (eR.hom.app _ ρ') = ρ' := by
        have hh := congrArg (fun α : Rrep.space ⟶ Rrep.space => α.app _ ρ') eR.hom_inv_id
        simpa using hh
      have h2 := (hcompat _ (eR.hom.app _ ρ')).1
      rw [hinv] at h2
      have heq : eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y h).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom =
          (yoneda.map eW.inv).app _ (s.app _ (eR.hom.app _ ρ')) := by
        have hh := hfst.symm.trans h2
        simpa using congrArg ULift.down hh
      calc s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (eR.hom.app _ ρ')
          = ((yoneda.map eW.inv).app _ (s.app _ (eR.hom.app _ ρ'))) ≫ eW.hom := by
            show (s.app _ (eR.hom.app _ ρ')) =
              (s.app _ (eR.hom.app _ ρ') ≫ eW.inv) ≫ eW.hom
            rw [Category.assoc, eW.inv_hom_id, Category.comp_id]
        _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
              (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_y h).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom ≫ eW.hom :=
            congrArg (· ≫ eW.hom) heq.symm
    · have hinv : eR.inv.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          (eR.hom.app _ ρ') = ρ' := by
        have hh := congrArg (fun α : Rrep.space ⟶ Rrep.space => α.app _ ρ') eR.hom_inv_id
        simpa using hh
      have h2 := (hcompat _ (eR.hom.app _ ρ')).2
      rw [hinv] at h2
      have heq : eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
            (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x h).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom =
          (yoneda.map eW.inv).app _ (t.app _ (eR.hom.app _ ρ')) := by
        have hh := hsnd.symm.trans h2
        simpa using congrArg ULift.down hh
      calc t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (eR.hom.app _ ρ')
          = ((yoneda.map eW.inv).app _ (t.app _ (eR.hom.app _ ρ'))) ≫ eW.hom := by
            show (t.app _ (eR.hom.app _ ρ')) =
              (t.app _ (eR.hom.app _ ρ') ≫ eW.inv) ≫ eW.hom
            rw [Category.assoc, eW.inv_hom_id, Category.comp_id]
        _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
              (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation_obj_x h).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom ≫ eW.hom :=
            congrArg (· ≫ eW.hom) heq.symm
  · intro x ρx ρy ρc hρx hρy hρc hsecx hsecy hsecc hpair
    -- The corresponding representing points and their sections.
    have hmemRep : ∀ (ρ : R.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))
        (hρ : ρ ∈ (spaceRestriction B S hS R qR).obj (op x.base)),
        eR.inv.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)) ρ ∈
          (spaceRestriction B S hS Rrep.space
            (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op x.base) := by
      intro ρ hρ
      rw [mem_spaceRestriction_iff]
      have h1 : (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A)).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base))
            (eR.inv.app _ ρ) =
          qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)) ρ := by
        have hh := congrArg (fun α : R ⟶ yoneda.obj S => α.app _ ρ) hfRinv
        simpa using hh
      rw [h1]
      exact (mem_spaceRestriction_iff B S hS R qR (op x.base) ρ).1 hρ
    have hsecRepOf : ∀ (z : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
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
              toCatFiberedInGroupoids_p_obj B S hS _⟩)).val.obj)
        (hz : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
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
              toCatFiberedInGroupoids_p_obj B S hS _⟩)).val.p.obj z = x.base)
        (ρ : R.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))
        (hρ : ρ ∈ (spaceRestriction B S hS R qR).obj (op x.base))
        (hzsec : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (eRep.trans (Stacks.CategoryTheory.PresheafOfCategories.equivalenceOverOfIso (j.trans ιR))) z hz =
          ιR.hom.app (op x.base) ⟨ρ, hρ⟩),
        Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep z hz =
          ⟨eR.inv.app _ ρ, hmemRep ρ hρ⟩ := by
      intro z hz ρ hρ hzsec
      have h1 : (j.trans ιR).hom.app (op x.base)
          (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep z hz) =
          ιR.hom.app (op x.base) ⟨ρ, hρ⟩ := by
        rw [← Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj_trans_equivalenceOverOfIso]
        exact hzsec
      have h2 : j.hom.app (op x.base)
          (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep z hz) = ⟨ρ, hρ⟩ := by
        have hh := congrArg (ιR.inv.app (op x.base)) h1
        simpa using hh
      have h3 := congrArg (j.inv.app (op x.base)) h2
      have hjinv : j.inv.app (op x.base) ⟨ρ, hρ⟩ =
          ⟨eR.inv.app _ ρ, hmemRep ρ hρ⟩ :=
        Subtype.ext (spaceRestrictionMap_app eR.inv hfRinv _ _)
      have hh : j.inv.app (op x.base)
          (j.hom.app (op x.base) (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep z hz)) =
          Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep z hz := by
        have hhh := congrArg (fun α : (spaceRestriction B S hS Rrep.space
            (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⟶
            (spaceRestriction B S hS Rrep.space
            (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor =>
          α.app (op x.base) (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eRep z hz)) j.hom_inv_id
        simpa using hhh
      rw [hjinv] at h3
      exact hh.symm.trans h3
    have hsecx' := hsecRepOf x.x x.hx ρx hρx hsecx
    have hsecy' := hsecRepOf x.y x.hy ρy hρy hsecy
    have hsecc' := hsecRepOf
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
            toCatFiberedInGroupoids_p_obj B S hS _⟩)).toFunctor.obj x)
      (Stacks.AlgebraicGeometry.Stack.SelfIntersection.composition_obj_over rfl) ρc hρc hsecc
    obtain ⟨e1, e3, e2, hiso⟩ := hcompRep x
      (eR.inv.app _ ρx) (eR.inv.app _ ρy) (eR.inv.app _ ρc)
      (hmemRep ρx hρx) (hmemRep ρy hρy) (hmemRep ρc hρc) hsecx' hsecy' hsecc'
    -- The first and second components of the composite pullback object.
    have hfsteq : (Rrep.objOf (eR.inv.app _ ρc)).fst =
        (Rrep.objOf (eR.inv.app _
          (c.app _ ⟨(ρx, ρy), hpair⟩))).fst := by
      have h1 : (Rrep.objOf (eR.inv.app _ ρy)).fst =
          ULift.up (Discrete.mk ((yoneda.map eW.inv).app _ (s.app _ ρy))) :=
        (hcompat _ ρy).1
      have h2 : (Rrep.objOf (eR.inv.app _
            (c.app _ ⟨(ρx, ρy), hpair⟩))).fst =
          ULift.up (Discrete.mk ((yoneda.map eW.inv).app _
            (s.app _ (c.app _ ⟨(ρx, ρy), hpair⟩)))) :=
        (hcompat _ (c.app _ ⟨(ρx, ρy), hpair⟩)).1
      have hmid : ULift.up (Discrete.mk ((yoneda.map eW.inv).app _
            (s.app _ ρy))) =
          ULift.up (Discrete.mk ((yoneda.map eW.inv).app _
            (s.app _ (c.app _ ⟨(ρx, ρy), hpair⟩)))) :=
        congrArg (fun z => ULift.up (Discrete.mk z))
          (congrArg (fun z => (yoneda.map eW.inv).app _ z)
            ((Classical.choice (hpt _)).source_comp ρx ρy hpair).symm)
      exact e1.trans (h1.trans (hmid.trans h2.symm))
    have hsndEq : (Rrep.objOf (eR.inv.app _ ρc)).snd =
        (Rrep.objOf (eR.inv.app _
          (c.app _ ⟨(ρx, ρy), hpair⟩))).snd := by
      have h1 : (Rrep.objOf (eR.inv.app _ ρx)).snd =
          ULift.up (Discrete.mk ((yoneda.map eW.inv).app _ (t.app _ ρx))) :=
        (hcompat _ ρx).2
      have h2 : (Rrep.objOf (eR.inv.app _
            (c.app _ ⟨(ρx, ρy), hpair⟩))).snd =
          ULift.up (Discrete.mk ((yoneda.map eW.inv).app _
            (t.app _ (c.app _ ⟨(ρx, ρy), hpair⟩)))) :=
        (hcompat _ (c.app _ ⟨(ρx, ρy), hpair⟩)).2
      have hmid : ULift.up (Discrete.mk ((yoneda.map eW.inv).app _
            (t.app _ ρx))) =
          ULift.up (Discrete.mk ((yoneda.map eW.inv).app _
            (t.app _ (c.app _ ⟨(ρx, ρy), hpair⟩)))) :=
        congrArg (fun z => ULift.up (Discrete.mk z))
          (congrArg (fun z => (yoneda.map eW.inv).app _ z)
            ((Classical.choice (hpt _)).target_comp ρx ρy hpair).symm)
      exact e2.trans (h1.trans (hmid.trans h2.symm))
    have hw : (A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))).toFunctor.map
          (eqToIso hfsteq).hom ≫
          (Rrep.objOf (eR.inv.app _ (c.app _ ⟨(ρx, ρy), hpair⟩))).iso.hom =
        (Rrep.objOf (eR.inv.app _ ρc)).iso.hom ≫
          (A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))).toFunctor.map
            (eqToIso hsndEq).hom := by
      have hc : (Rrep.objOf (eR.inv.app _
            (c.app _ ⟨(ρx, ρy), hpair⟩))).iso.hom =
          eqToHom (congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))).toFunctor.obj z)
            ((hcompat _ (c.app _ ⟨(ρx, ρy), hpair⟩)).1.trans
              ((congrArg (fun z => ULift.up (Discrete.mk
                ((yoneda.map eW.inv).app _ z)))
                ((Classical.choice (hpt _)).source_comp ρx ρy hpair)).trans
                (hcompat _ ρy).1.symm))) ≫
            (Rrep.objOf (eR.inv.app _ ρy)).iso.hom ≫
            eqToHom (congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))).toFunctor.obj z)
            ((hcompat _ ρy).2.trans
              ((congrArg (fun z => ULift.up (Discrete.mk
                ((yoneda.map eW.inv).app _ z))) hpair.symm).trans
                (hcompat _ ρx).1.symm))) ≫
            (Rrep.objOf (eR.inv.app _ ρx)).iso.hom ≫
            eqToHom (congrArg (fun z => (A.map.app
              (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base)))).toFunctor.obj z)
            ((hcompat _ ρx).2.trans
              ((congrArg (fun z => ULift.up (Discrete.mk
                ((yoneda.map eW.inv).app _ z)))
                (((Classical.choice (hpt _)).target_comp ρx ρy hpair).symm)).trans
                (hcompat _ (c.app _ ⟨(ρx, ρy), hpair⟩)).2.symm))) :=
        hcompcompat _ ⟨(ρx, ρy), hpair⟩
      rw [hc, hiso, eqToIso.hom, eqToIso.hom, eqToHom_map, eqToHom_map]
      simp only [Category.assoc, eqToHom_trans]
      erw [← Category.assoc]
      erw [eqToHom_trans]
      rfl
    have hisoPb : Nonempty (Rrep.objOf (eR.inv.app _ ρc) ≅
        Rrep.objOf (eR.inv.app _ (c.app _ ⟨(ρx, ρy), hpair⟩))) :=
      ⟨Limits.CategoricalPullback.mkIso (eqToIso hfsteq) (eqToIso hsndEq) hw⟩
    have hptEq : eR.inv.app _ ρc =
        eR.inv.app _ (c.app _ ⟨(ρx, ρy), hpair⟩) := by
      have hh := (SpaceRep.pointOf_eq_iff Rrep).2 hisoPb
      rwa [SpaceRep.pointOf_objOf, SpaceRep.pointOf_objOf] at hh
    have hhinv : ∀ (ρ : R.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj x.base))),
        eR.hom.app _ (eR.inv.app _ ρ) = ρ := by
      intro ρ
      have hh := congrArg (fun α : R ⟶ R => α.app _ ρ) eR.inv_hom_id
      simpa using hh
    calc ρc = eR.hom.app _ (eR.inv.app _ ρc) := (hhinv ρc).symm
      _ = eR.hom.app _ (eR.inv.app _ (c.app _ ⟨(ρx, ρy), hpair⟩)) :=
          congrArg _ hptEq
      _ = c.app _ ⟨(ρx, ρy), hpair⟩ := hhinv _

end HodgeAtoms.Stack.StacksBridge
