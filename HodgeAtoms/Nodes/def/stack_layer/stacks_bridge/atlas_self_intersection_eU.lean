module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import StacksFrontier.CategoryTheory.FiberedCategory.SliceAsElements
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentingMapTransport
public import StacksFrontier.AlgebraicGeometry.Stacks.VersalChartSmoothBaseChange

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The object-space equivalence for the atlas self-intersection: the category fibred in
groupoids of the atlas scheme (as an object of the big fppf site of `S`) is equivalent over
the site to the category of elements of the object space of `G`, and the section named by a
morphism `f` to the atlas site object is the image under `ιU` of the underlying scheme
morphism composed with `eW`. -/
@[blueprint "atlas_self_intersection_eU"]
theorem exists_equivalenceOver_atlas_objects
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A'}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (ιU : (spaceRestriction B S hS (yoneda.obj W.left.obj)
        (yoneda.map (B.inclusion.map W.hom))).toFunctor ≅ G.objects.obj)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (eW : A.U ≅ W.left.obj)
    (hAU : B.Contains A.U)
    (heW : eW.hom ≫ B.inclusion.map W.hom = 𝒳.atlasStr A) :
    ∃ (eU : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).val.p
        (Stacks.CategoryTheory.presheafOfCategories (G.objects.obj ⋙ typeToCat)).p),
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
        (z : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).val.obj)
        (hz : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).val.p.obj z = X.unop),
        ∃ u : (spaceRestriction B S hS (yoneda.obj W.left.obj)
            (yoneda.map (B.inclusion.map W.hom))).toFunctor.obj X,
          Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eU z hz = ιU.hom.app X u ∧
          u.1 = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hz.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z.hom ≫ eW.hom := by
  classical
  -- The restriction of the functor of points of `W.left.obj` is the functor of points of
  -- `W` on the site (proof as in `exists_iso_spaceRestriction_yoneda`).
  obtain ⟨eRestr, heRestr⟩ : ∃ e : (spaceRestriction B S hS (yoneda.obj W.left.obj)
        (yoneda.map (B.inclusion.map W.hom))).toFunctor ≅ yoneda.obj W,
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (f : X.unop ⟶ W),
        (e.inv.app X f).1 = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f := by
    let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
    let hmor : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X ⟶ W.left.obj),
        x ≫ B.inclusion.map W.hom = B.inclusion.map X.hom → (X ⟶ W) :=
      fun X x hx => Over.homMk (ObjectProperty.homMk x) (by
        apply B.inclusion.map_injective
        rw [Functor.map_comp]
        exact hx)
    have hmor_map : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X ⟶ W.left.obj)
        (hx : x ≫ B.inclusion.map W.hom = B.inclusion.map X.hom),
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (hmor X x hx) = x := by
      intro X x hx
      show B.inclusion.map (hmor X x hx).left = x
      have hleft : (hmor X x hx).left = ObjectProperty.homMk x := rfl
      rw [hleft]
      simp
    refine ⟨NatIso.ofComponents (fun X => {
      hom := ↾fun x => hmor X.unop x.1 (by exact (mem_spaceRestriction_iff B S hS (yoneda.obj W.left.obj) (yoneda.map (B.inclusion.map W.hom)) X x.1).1 x.2)
      inv := ↾fun f => ⟨ι.map f, (mem_spaceRestriction_iff B S hS _ _ X _).2 (by
        show (yoneda.map (B.inclusion.map W.hom)).app _ (ι.map f) = B.inclusion.map X.unop.hom
        change ι.map f ≫ B.inclusion.map W.hom = B.inclusion.map X.unop.hom
        have hmap : (ι.map f : ι.obj X.unop ⟶ W.left.obj) = B.inclusion.map f.left := rfl
        rw [hmap, ← B.inclusion.map_comp, Over.w f])⟩
      hom_inv_id := by
        ext x
        apply Subtype.ext
        exact hmor_map X.unop x.1 (by exact (mem_spaceRestriction_iff B S hS (yoneda.obj W.left.obj) (yoneda.map (B.inclusion.map W.hom)) X x.1).1 x.2)
      inv_hom_id := by
        ext f
        apply ι.map_injective
        have hfmem : ι.map f ≫ B.inclusion.map W.hom = B.inclusion.map X.unop.hom := by
          have hmap : (ι.map f : ι.obj X.unop ⟶ W.left.obj) = B.inclusion.map f.left := rfl
          rw [hmap, ← B.inclusion.map_comp, Over.w f]
        exact hmor_map X.unop (ι.map f) hfmem }) ?_, ?_⟩
    intro X Y f
    ext x
    apply ι.map_injective
    set a := (spaceRestriction B S hS (yoneda.obj W.left.obj)
      (yoneda.map (B.inclusion.map W.hom))).toFunctor.map f x with ha
    show ι.map (hmor Y.unop a.1 (by exact (mem_spaceRestriction_iff B S hS
        (yoneda.obj W.left.obj) (yoneda.map (B.inclusion.map W.hom)) Y a.1).1 a.2)) =
      ι.map (f.unop ≫ hmor X.unop x.1 (by exact (mem_spaceRestriction_iff B S hS
        (yoneda.obj W.left.obj) (yoneda.map (B.inclusion.map W.hom)) X x.1).1 x.2))
    rw [hmor_map Y.unop a.1 (by exact (mem_spaceRestriction_iff B S hS
        (yoneda.obj W.left.obj) (yoneda.map (B.inclusion.map W.hom)) Y a.1).1 a.2),
      Functor.map_comp,
      hmor_map X.unop x.1 (by exact (mem_spaceRestriction_iff B S hS
        (yoneda.obj W.left.obj) (yoneda.map (B.inclusion.map W.hom)) X x.1).1 x.2)]
    rfl
    intro X f
    rfl
  -- The atlas site object is isomorphic to `W` over `S`, via `eW`.
  let V : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
  let hl : V.left ≅ W.left := ObjectProperty.isoMk _ eW
  let isoVW : V ≅ W := Over.isoMk hl (by
    apply B.inclusion.map_injective
    rw [Functor.map_comp]
    exact heW)
  have hisoVW : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map isoVW.hom = eW.hom := rfl
  let i : yoneda.obj V ≅ G.objects.obj :=
    (yoneda.mapIso isoVW).trans (eRestr.symm.trans ιU)
  refine ⟨(Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V).trans
      (Stacks.CategoryTheory.PresheafOfCategories.equivalenceOverOfIso i), fun X z hz => ?_⟩
  refine ⟨eRestr.inv.app X (eqToHom hz.symm ≫ z.hom ≫ isoVW.hom), ?_, ?_⟩
  · calc Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
          ((Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V).trans
            (Stacks.CategoryTheory.PresheafOfCategories.equivalenceOverOfIso i)) z hz
        = i.hom.app (op X.unop) (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V) z hz) :=
          Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj_trans_equivalenceOverOfIso _ _ _ _
      _ = i.hom.app (op X.unop) (eqToHom hz.symm ≫ z.hom) :=
          congrArg _ (Stacks.AlgebraicGeometry.Stack.sectionOfObj_sliceElementsEquivalenceOver z hz)
      _ = ιU.hom.app X (eRestr.inv.app X (eqToHom hz.symm ≫ z.hom ≫ isoVW.hom)) := by
          simp [i]
          exact congrArg _ (congrArg _ (Category.assoc _ _ _))
  · have hmap_eq : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : X = Y),
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom h) =
          eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h) := fun h => by
      cases h
      rfl
    calc (eRestr.inv.app X (eqToHom hz.symm ≫ z.hom ≫ isoVW.hom)).1
        = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom hz.symm ≫ z.hom ≫ isoVW.hom) :=
          heRestr X _
      _ = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom hz.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (z.hom ≫ isoVW.hom) :=
          Functor.map_comp _ _ _
      _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hz.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (z.hom ≫ isoVW.hom) :=
          congrArg (· ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (z.hom ≫ isoVW.hom)) (hmap_eq hz.symm)
      _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hz.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z.hom ≫ eW.hom :=
          congrArg (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hz.symm) ≫ ·)
            ((Functor.map_comp _ _ _).trans
              (congrArg ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z.hom ≫ ·) hisoVW))

end HodgeAtoms.Stack.StacksBridge
