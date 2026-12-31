module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.Criterion
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_open_immersion_flat
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedCriteria
import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import StacksFrontier.CategoryTheory.DependentProduct
import StacksFrontier.AlgebraicGeometry.Stacks.ChangeOfBigSiteAlgebraicStack
import StacksFrontier.Deformation.Groupoid.Internal
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.More.FiniteArrows
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_self_intersection_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_representable
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_smooth_surjective
import StacksFrontier.CategoryTheory.TwoYoneda.RepresentedPoint
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Presentation
import TauCeti.CategoryTheory.Sites.QuotientSheaf
import TauCeti.CategoryTheory.Sites.GroupoidObject
import TauCeti.CategoryTheory.Sites.Descent.Stackification.IsStack
import TauCeti.CategoryTheory.Sites.Descent.Stackification.Universal
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import TauCeti.CategoryTheory.Sites.Precoverage
import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject
import TauCeti.CategoryTheory.Sites.Descent.Stackification.StrongTrans
import TauCeti.CategoryTheory.Sites.Descent.Stackification.Pseudofunctor
import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import TauCeti.CategoryTheory.Sites.Descent.Stackification.Universal
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.locally_surjective_relative_representable_implies_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.alg_space_fppf_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change
import StacksFrontier.AlgebraicGeometry.Descent.ZariskiModuleChartComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Smoothness
import HodgeAtoms.Nodes.«def».stack_layer.space_property_list.api
import TauCeti.CategoryTheory.MorphismProperty.Limits

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- D1 (presentation extraction, Stacks 04T5): the smooth presentation of the
`StacksFrontier` algebraic stack `𝒴` by the self-intersection groupoid of its scheme atlas
`W`, as in `AlgebraicGeometry.Stack.exists_groupoid_equivalenceOver_quotientStack_of_atlas`:
a smooth groupoid `G` in algebraic spaces on `B`, whose object space is the functor of points
of `W`, with quotient stack equivalent over `B` to `𝒴`. -/
private theorem exists_smoothPresentation_schemeAtlas
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒴 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS))
    (h𝒴 : Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S hS 𝒴.val) :
    ∃ (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
      (G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A),
      Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.IsSmooth B S hS G ∧ B.Contains W.left.obj ∧
        Nonempty (G.objects.obj ≅ yoneda.obj W) ∧
        Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
          (Stacks.AlgebraicGeometry.Stack.quotientStack G).p 𝒴.val.p) := by
  classical
  have hY0 := h𝒴
  obtain ⟨_hfib, _hst, _hdiag, W, f, hf, hAtlas⟩ := h𝒴
  let 𝒰 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) :=
    Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS W
  let F : 𝒰 ⟶ 𝒴 := Bicategory.InducedBicategory.mkHom f
  have h₃ : Stacks.AlgebraicGeometry.Stack.IsRepresentableFromSchemes B S hS 𝒴 :=
    (Stacks.AlgebraicGeometry.Stack.isAlgebraicSpaceIsomPresheaf_iff_isRepresentableFromSchemes
      B S hS 𝒴).mp
      ((Stacks.AlgebraicGeometry.Stack.hasRepresentableDiagonal_iff_isAlgebraicSpaceIsomPresheaf
        B S hS 𝒴).mp _hdiag)
  obtain ⟨RF, hRF, ⟨eR⟩⟩ :=
    (Stacks.AlgebraicGeometry.Stack.isRepresentableFromSchemes_iff_hasAlgebraicSpaceSchemePointProducts
      B S hS 𝒴).mp h₃ W W F.hom F.hom
  let Uspace : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS :=
    ⟨yoneda.obj W, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS W⟩
  let Rspace : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS := ⟨RF, hRF⟩
  let eU := Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver W
  have hsmooth : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (y : Stacks.AlgebraicGeometry.BigFppfOver B T.left.obj T.left.property ⥤ 𝒴.val.obj)
      (_hy : y ⋙ 𝒴.val.p = Over.map T.hom)
      (F' : (Stacks.AlgebraicGeometry.BigFppfOver B T.left.obj T.left.property)ᵒᵖ ⥤ Type u)
      (hF' : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T.left.obj T.left.property F'),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map T.hom) 𝒰.val.p 𝒴.val.p y F.hom.toFunctor)
        (Stacks.CategoryTheory.presheafOfCategories (F' ⋙ typeToCat)).p) →
      Stacks.AlgebraicGeometry.Space.IsSmooth B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS T
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T.left.obj S T.left.property hS T.hom).obj
          ⟨F', hF'⟩)).hom :=
    fun T y hy F' hF' hE => (hAtlas T y hy F' hF' hE).2
  have hsurj : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (y : Stacks.AlgebraicGeometry.BigFppfOver B T.left.obj T.left.property ⥤ 𝒴.val.obj)
      (_hy : y ⋙ 𝒴.val.p = Over.map T.hom)
      (F' : (Stacks.AlgebraicGeometry.BigFppfOver B T.left.obj T.left.property)ᵒᵖ ⥤ Type u)
      (hF' : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T.left.obj T.left.property F'),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map T.hom) 𝒰.val.p 𝒴.val.p y F.hom.toFunctor)
        (Stacks.CategoryTheory.presheafOfCategories (F' ⋙ typeToCat)).p) →
      Stacks.AlgebraicGeometry.Space.IsSurjective B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS T
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T.left.obj S T.left.property hS T.hom).obj
          ⟨F', hF'⟩)).hom :=
    fun T y hy F' hF' hE => (hAtlas T y hy F' hF' hE).1
  obtain ⟨eSmall, -⟩ :=
    Stacks.AlgebraicGeometry.Stack.SelfIntersection.exists_equivalenceOver_canonicalMap_of_isSmooth
      (f := F) (U := Uspace) (R := Rspace) eU eR hY0 hsmooth hsurj
  refine ⟨W, _, (Stacks.AlgebraicGeometry.Stack.SelfIntersection.selfIntersectionPresentation
      (f := F.hom) (U := Uspace) (R := Rspace) eU eR hY0).groupoid, ?_,
    W.left.property, ⟨Iso.refl _⟩, ⟨eSmall⟩⟩
  exact ⟨Stacks.AlgebraicGeometry.Stack.SelfIntersection.isSmooth_selfIntersectionPresentation_source
      (F := F) (U := Uspace) (R := Rspace) eU eR hf hsmooth hY0,
    Stacks.AlgebraicGeometry.Stack.SelfIntersection.isSmooth_selfIntersectionPresentation_target
      (F := F) (U := Uspace) (R := Rspace) eU eR hf hsmooth hY0⟩

/-- Extension of the arrow space, source and target to all schemes: the arrow space extends
by `space_restriction_ess_surj`, and source and target extend by fullness
`space_restriction_full`, compatibly with their restrictions. -/
private theorem exists_iso_spaceRestriction_yoneda
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    ∃ e : (spaceRestriction B S hS (yoneda.obj W.left.obj)
        (yoneda.map (B.inclusion.map W.hom))).toFunctor ≅ yoneda.obj W,
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (f : X.unop ⟶ W),
        (e.inv.app X f).1 = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f := by
  classical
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

/-- Open chart of a restriction: an open
immersion `j : h_V ⟶ F` of a scheme `V` of the site into a presheaf `F` over `S` gives, with
`V` viewed as an object of the big fppf site of `S` through `j ≫ q`, an open immersion from its
functor of points into the restriction of `F`, whose underlying sections are `j` applied to the
underlying scheme morphisms. -/
theorem exists_openChart_spaceRestriction
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : SchemePresheaf.{u}} (q : F ⟶ yoneda.obj S)
    {V : Scheme.{u}} (hV : B.Contains V) (j : yoneda.obj V ⟶ F)
    (hj : (@AlgebraicGeometry.IsOpenImmersion.{u}).presheaf j) :
    ∃ c : yoneda.obj (Stacks.AlgebraicGeometry.siteObject B S hS hV (yoneda.preimage (j ≫ q))) ⟶
        (spaceRestriction B S hS F q).toFunctor,
      Stacks.AlgebraicGeometry.Space.IsOpenImmersion B S hS c ∧
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
        (g : X.unop ⟶ Stacks.AlgebraicGeometry.siteObject B S hS hV (yoneda.preimage (j ≫ q))),
        (c.app X g).1 = j.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g) := by
  obtain ⟨e, he⟩ :=
    exists_iso_spaceRestriction_yoneda B S hS (Stacks.AlgebraicGeometry.siteObject B S hS hV (yoneda.preimage (j ≫ q)))
  have hjq : j ≫ q = yoneda.map (B.inclusion.map
      (Stacks.AlgebraicGeometry.siteObject B S hS hV (yoneda.preimage (j ≫ q))).hom) :=
    (yoneda.map_preimage (j ≫ q)).symm
  refine ⟨e.inv ≫ spaceRestrictionMap j hjq, ?_, ?_⟩
  · exact Stacks.AlgebraicGeometry.Space.isOpenImmersion_comp B S hS _ _ (Stacks.AlgebraicGeometry.Space.isOpenImmersion_of_isIso B S hS _)
      (isOpenImmersion_spaceRestrictionMap_of_presheaf_isOpenImmersion j hjq hj)
  · intro X g
    rw [NatTrans.comp_app, types_comp_apply, spaceRestrictionMap_app, he]
    rfl

private theorem exists_extension_source_target
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (isoU : G.objects.obj ≅ yoneda.obj W) :
    ∃ (R : SchemePresheaf.{u}) (_ : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
      (qR : R ⟶ yoneda.obj S) (πR : EtalePresentation R) (_ : B.Contains πR.U)
      (s t : R ⟶ yoneda.obj W.left.obj)
      (hoverS : s ≫ yoneda.map (B.inclusion.map W.hom) = qR)
      (hoverT : t ≫ yoneda.map (B.inclusion.map W.hom) = qR)
      (ιU : (spaceRestriction B S hS (yoneda.obj W.left.obj)
          (yoneda.map (B.inclusion.map W.hom))).toFunctor ≅ G.objects.obj)
      (ιR : (spaceRestriction B S hS R qR).toFunctor ≅ G.arrows.obj),
      (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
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
          G.source.hom.app X (ιR.hom.app X x)) ∧
      (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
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
          G.target.hom.app X (ιR.hom.app X x)) := by
  obtain ⟨R, hR, qR, πR, hπR, ⟨ιR⟩⟩ :=
    exists_spaceRestriction_iso B S hS G.arrows.obj G.arrows.property
  obtain ⟨eU, -⟩ := exists_iso_spaceRestriction_yoneda B S hS W
  let ιU : (spaceRestriction B S hS (yoneda.obj W.left.obj)
      (yoneda.map (B.inclusion.map W.hom))).toFunctor ≅ G.objects.obj :=
    eU.trans isoU.symm
  have hsheafU : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj W.left.obj) :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  obtain ⟨s, ⟨hoverS, hagreeS⟩, -⟩ := existsUnique_hom_of_spaceRestriction B S hS
    hR.isSheaf hsheafU qR (yoneda.map (B.inclusion.map W.hom)) πR hπR
    (ιR.hom ≫ G.source.hom ≫ ιU.inv)
  obtain ⟨t, ⟨hoverT, hagreeT⟩, -⟩ := existsUnique_hom_of_spaceRestriction B S hS
    hR.isSheaf hsheafU qR (yoneda.map (B.inclusion.map W.hom)) πR hπR
    (ιR.hom ≫ G.target.hom ≫ ιU.inv)
  refine ⟨R, hR, qR, πR, hπR, s, t, hoverS, hoverT, ιU, ιR, ?_, ?_⟩
  · intro X x
    calc ιU.hom.app X ⟨s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, by
          rw [mem_spaceRestriction_iff]
          show (yoneda.map (B.inclusion.map W.hom)).app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
            B.inclusion.map X.unop.hom
          have h1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 =
              B.inclusion.map X.unop.hom := (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
          have h2 := congrFun (congrArg (fun α => α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverS) x.1
          simpa using h2.trans h1⟩ =
        ιU.hom.app X ((ιR.hom ≫ G.source.hom ≫ ιU.inv).app X x) :=
      congrArg _ (Subtype.ext (hagreeS X x).symm)
    _ = G.source.hom.app X (ιR.hom.app X x) := by simp
  · intro X x
    calc ιU.hom.app X ⟨t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, by
          rw [mem_spaceRestriction_iff]
          show (yoneda.map (B.inclusion.map W.hom)).app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
            B.inclusion.map X.unop.hom
          have h1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 =
              B.inclusion.map X.unop.hom := (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
          have h2 := congrFun (congrArg (fun α => α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverT) x.1
          simpa using h2.trans h1⟩ =
        ιU.hom.app X ((ιR.hom ≫ G.target.hom ≫ ιU.inv).app X x) :=
      congrArg _ (Subtype.ext (hagreeT X x).symm)
    _ = G.target.hom.app X (ιR.hom.app X x) := by simp

/-- Extension of composition to all schemes: the composition morphism on composable pairs
extends by fullness, using an étale presentation of the composable-pairs presheaf by a
scheme of `B`, compatibly with its restriction. -/
private theorem pullback_composable_iso {D : Type w} [Category.{u} D]
    {U R : Dᵒᵖ ⥤ Type u} (s t : R ⟶ U) :
    Nonempty (∃ e : Limits.pullback s t ≅ Stacks.Deformation.composableArrows U R s t,
      ∀ (T : Dᵒᵖ) (p : (Stacks.Deformation.composableArrows U R s t).obj T),
        (Limits.pullback.fst s t).app T (e.inv.app T p) = p.val.1 ∧
        (Limits.pullback.snd s t).app T (e.inv.app T p) = p.val.2) := by
  classical
  let fstC : Stacks.Deformation.composableArrows U R s t ⟶ R :=
    { app := fun _ => ↾fun p => p.val.1, naturality := by intros; rfl }
  let sndC : Stacks.Deformation.composableArrows U R s t ⟶ R :=
    { app := fun _ => ↾fun p => p.val.2, naturality := by intros; rfl }
  have hw : fstC ≫ s = sndC ≫ t := by ext T p; exact p.property
  refine ⟨{
    hom := { app := fun T => ↾fun p => ⟨((Limits.pullback.fst s t).app T p,
        (Limits.pullback.snd s t).app T p), by
        have h := congrArg (fun α : Limits.pullback s t ⟶ U => α.app T p)
          (Limits.pullback.condition : Limits.pullback.fst s t ≫ s =
            Limits.pullback.snd s t ≫ t)
        exact h⟩, naturality := by intro T T' f; ext p; apply Subtype.ext; apply Prod.ext <;> simp [NatTrans.naturality_apply, Stacks.Deformation.composableArrows] }
    inv := Limits.pullback.lift fstC sndC hw
    hom_inv_id := by
      ext T p
      · simp [fstC, Limits.pullback.lift_fst]
      · simp [sndC, Limits.pullback.lift_snd]
    inv_hom_id := by
      ext T p
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun α : Stacks.Deformation.composableArrows U R s t ⟶ R => α.app T p) (Limits.pullback.lift_fst fstC sndC hw)
      · exact congrArg (fun α : Stacks.Deformation.composableArrows U R s t ⟶ R => α.app T p) (Limits.pullback.lift_snd fstC sndC hw) }, ?_⟩
  intro T p
  constructor
  · exact congrArg (fun α : Stacks.Deformation.composableArrows U R s t ⟶ R => α.app T p) (Limits.pullback.lift_fst fstC sndC hw)
  · exact congrArg (fun α : Stacks.Deformation.composableArrows U R s t ⟶ R => α.app T p) (Limits.pullback.lift_snd fstC sndC hw)

private theorem exists_pullback_etalePresentation_contains
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (R : SchemePresheaf.{u}) (qR : R ⟶ yoneda.obj S)
    (πR : EtalePresentation R) (hπR : B.Contains πR.U)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (hoverS : s ≫ yoneda.map (B.inclusion.map W.hom) = qR)
    (hoverT : t ≫ yoneda.map (B.inclusion.map W.hom) = qR) :
    ∃ πP : EtalePresentation (Limits.pullback s t), B.Contains πP.U := by
  classical
  have hr := (Spaces.RepresentableDiagonal.yoneda_obj W.left.obj).relativelyRepresentable
    (πR.a ≫ s)
  have sq := hr.isPullback (πR.a ≫ t)
  have sq' := hr.isPullback' (πR.a ≫ t)
  let m : Limits.pullback (πR.a ≫ s) (πR.a ≫ t) ⟶ Limits.pullback s t :=
    Limits.pullback.map (πR.a ≫ s) (πR.a ≫ t) s t πR.a πR.a (𝟙 _) (by simp) (by simp)
  let aP : yoneda.obj (hr.pullback (πR.a ≫ t)) ⟶ Limits.pullback s t :=
    sq.isoPullback.hom ≫ m
  have haP : Spaces.EtaleAtlas aP := by
    have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderComposition]
        [Q.IsStableUnderBaseChange], MorphismProperty.presheaf Q πR.a →
        MorphismProperty.presheaf Q πR.a → MorphismProperty.presheaf Q aP := by
      intro Q _ _ hQa hQb
      have : (MorphismProperty.presheaf Q).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange Q
      rw [(MorphismProperty.presheaf Q).cancel_left_of_respectsIso]
      exact (MorphismProperty.presheaf Q).pullbackMap hQa hQb rfl rfl
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    exact ⟨key @Etale πR.isEtaleAtlas.etale πR.isEtaleAtlas.etale,
      key @Surjective πR.isEtaleAtlas.surjective πR.isEtaleAtlas.surjective⟩
  have hmap : ∀ {X Y : Scheme.{u}} (h : yoneda.obj X ⟶ yoneda.obj Y),
      yoneda.map (yonedaEquiv h) = h := fun h =>
    yonedaEquiv.injective (by rw [yonedaEquiv_yoneda_map])
  have hw : hr.fst' (πR.a ≫ t) ≫ yonedaEquiv (πR.a ≫ s) =
      hr.snd (πR.a ≫ t) ≫ yonedaEquiv (πR.a ≫ t) :=
    yoneda.map_injective (by rw [yoneda.map_comp, yoneda.map_comp, hmap, hmap]; exact sq'.w)
  have hkey : hr.fst' (πR.a ≫ t) ≫ yonedaEquiv (πR.a ≫ qR) =
      hr.snd (πR.a ≫ t) ≫ yonedaEquiv (πR.a ≫ qR) := by
    have e1 : yonedaEquiv (πR.a ≫ qR) =
        yonedaEquiv (πR.a ≫ s) ≫ B.inclusion.map W.hom := by
      rw [← hoverS]
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      rfl
    have e2 : yonedaEquiv (πR.a ≫ qR) =
        yonedaEquiv (πR.a ≫ t) ≫ B.inclusion.map W.hom := by
      rw [← hoverT]
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      rfl
    calc hr.fst' (πR.a ≫ t) ≫ yonedaEquiv (πR.a ≫ qR)
        = hr.fst' (πR.a ≫ t) ≫ yonedaEquiv (πR.a ≫ s) ≫ B.inclusion.map W.hom := by rw [e1]
      _ = hr.snd (πR.a ≫ t) ≫ yonedaEquiv (πR.a ≫ t) ≫ B.inclusion.map W.hom := by
          rw [← Category.assoc, ← Category.assoc, hw]
      _ = hr.snd (πR.a ≫ t) ≫ yonedaEquiv (πR.a ≫ qR) := by rw [e2]
  have hmono : Mono (Limits.pullback.lift
      (hr.fst' (πR.a ≫ t)) (hr.snd (πR.a ≫ t)) hkey) := by
    constructor
    intro Z k k' hk
    have e1 : k ≫ hr.fst' (πR.a ≫ t) = k' ≫ hr.fst' (πR.a ≫ t) := by
      have h := congrArg (fun m => m ≫ Limits.pullback.fst
        (yonedaEquiv (πR.a ≫ qR)) (yonedaEquiv (πR.a ≫ qR))) hk
      simpa using h
    have e2 : k ≫ hr.snd (πR.a ≫ t) = k' ≫ hr.snd (πR.a ≫ t) := by
      have h := congrArg (fun m => m ≫ Limits.pullback.snd
        (yonedaEquiv (πR.a ≫ qR)) (yonedaEquiv (πR.a ≫ qR))) hk
      simpa using h
    refine Limits.Types.ext_of_isPullback (sq'.map ((evaluation _ _).obj (op Z)))
      (x₁ := k) (y₁ := k') ?_ ?_
    · exact e1
    · simpa using e2
  haveI := hmono
  exact ⟨⟨hr.pullback (πR.a ≫ t), aP, haP⟩,
    Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B (Limits.pullback.lift (hr.fst' (πR.a ≫ t)) (hr.snd (πR.a ≫ t)) hkey) (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπR hπR)⟩

private theorem exists_extension_comp
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (R : SchemePresheaf.{u}) (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (qR : R ⟶ yoneda.obj S) (πR : EtalePresentation R) (hπR : B.Contains πR.U)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (hoverS : s ≫ yoneda.map (B.inclusion.map W.hom) = qR)
    (hoverT : t ≫ yoneda.map (B.inclusion.map W.hom) = qR)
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
        G.target.hom.app X (ιR.hom.app X x)) :
    ∃ (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
      (hoverC : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
        (p : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj
          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))),
        qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          (c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p) =
          qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.val.1),
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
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
              exact congrArg _ (Subtype.ext p.property)⟩ := by
  classical
  obtain ⟨πP, hπP⟩ := exists_pullback_etalePresentation_contains B S hS W R qR πR hπR s t
    hoverS hoverT
  obtain ⟨e, he⟩ := pullback_composable_iso s t
  have hsheafU : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj W.left.obj) :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have hsheafPB : Presheaf.IsSheaf Scheme.fppfTopology (Limits.pullback s t) :=
    Stacks.CategoryTheory.Presheaf.isSheaf_pullback Scheme.fppfTopology s t hR.isSheaf hR.isSheaf hsheafU
  have hmem_fst : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (p : (spaceRestriction B S hS (Limits.pullback s t)
        (Limits.pullback.fst s t ≫ qR)).toFunctor.obj X),
      (Limits.pullback.fst s t).app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1 ∈
        (spaceRestriction B S hS R qR).obj X :=
    fun X p => (mem_spaceRestriction_iff B S hS R qR X _).2
      ((mem_spaceRestriction_iff B S hS (Limits.pullback s t)
        (Limits.pullback.fst s t ≫ qR) X p.1).1 p.2)
  have hmem_snd : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (p : (spaceRestriction B S hS (Limits.pullback s t)
        (Limits.pullback.fst s t ≫ qR)).toFunctor.obj X),
      (Limits.pullback.snd s t).app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1 ∈
        (spaceRestriction B S hS R qR).obj X := by
    intro X p
    rw [mem_spaceRestriction_iff]
    calc qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          ((Limits.pullback.snd s t).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1)
        = qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          ((Limits.pullback.fst s t).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1) := by
          have hcond := congrArg (fun α : Limits.pullback s t ⟶
            yoneda.obj W.left.obj => α.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1)
            (Limits.pullback.condition : Limits.pullback.fst s t ≫ s =
              Limits.pullback.snd s t ≫ t)
          have hh1 := congrFun (congrArg (fun α => α.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverS)
            ((Limits.pullback.fst s t).app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1)
          have hh2 := congrFun (congrArg (fun α => α.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverT)
            ((Limits.pullback.snd s t).app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1)
          rw [← hh1, ← hh2]
          exact (congrArg (fun z => (yoneda.map (B.inclusion.map W.hom)).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z) hcond).symm
      _ = B.inclusion.map X.unop.hom :=
          (mem_spaceRestriction_iff B S hS (Limits.pullback s t)
            (Limits.pullback.fst s t ≫ qR) X p.1).1 p.2
  have hcomp_pair : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (p : (spaceRestriction B S hS (Limits.pullback s t)
        (Limits.pullback.fst s t ≫ qR)).toFunctor.obj X),
      G.source.hom.app X (ιR.hom.app X ⟨(Limits.pullback.fst s t).app
          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_fst X p⟩) =
        G.target.hom.app X (ιR.hom.app X ⟨(Limits.pullback.snd s t).app
          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_snd X p⟩) := by
    intro X p
    rw [← hcompS X ⟨(Limits.pullback.fst s t).app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_fst X p⟩,
      ← hcompT X ⟨(Limits.pullback.snd s t).app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_snd X p⟩]
    exact congrArg _ (Subtype.ext (congrArg
      (fun α : Limits.pullback s t ⟶ yoneda.obj W.left.obj =>
        α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1)
      (Limits.pullback.condition : Limits.pullback.fst s t ≫ s =
        Limits.pullback.snd s t ≫ t)))
  let g_c : (spaceRestriction B S hS (Limits.pullback s t)
        (Limits.pullback.fst s t ≫ qR)).toFunctor ⟶
      (spaceRestriction B S hS R qR).toFunctor :=
    { app := fun X => ↾fun p => ιR.inv.app X
        (G.toGroupoidInFunctors.comp.app X
          ⟨(ιR.hom.app X ⟨_, hmem_fst X p⟩, ιR.hom.app X ⟨_, hmem_snd X p⟩),
            hcomp_pair X p⟩)
      naturality := by
        intro X Y f
        ext p
        apply Subtype.ext
        have hn := NatTrans.naturality_apply G.toGroupoidInFunctors.comp f
          (⟨(ιR.hom.app X ⟨(Limits.pullback.fst s t).app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_fst X p⟩,
            ιR.hom.app X ⟨(Limits.pullback.snd s t).app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_snd X p⟩),
            hcomp_pair X p⟩ :
            (Stacks.Deformation.composableArrows G.objects.obj G.arrows.obj
              G.source.hom G.target.hom).obj X)
        have hpair : (Stacks.Deformation.composableArrows G.objects.obj G.arrows.obj
            G.source.hom G.target.hom).map f
            ⟨(ιR.hom.app X ⟨(Limits.pullback.fst s t).app
                (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_fst X p⟩,
              ιR.hom.app X ⟨(Limits.pullback.snd s t).app
                (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_snd X p⟩),
              hcomp_pair X p⟩ =
            ⟨(ιR.hom.app Y ⟨(Limits.pullback.fst s t).app
                (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                ((spaceRestriction B S hS (Limits.pullback s t)
                  (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1,
                hmem_fst Y _⟩,
              ιR.hom.app Y ⟨(Limits.pullback.snd s t).app
                (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                ((spaceRestriction B S hS (Limits.pullback s t)
                  (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1,
                hmem_snd Y _⟩), hcomp_pair Y _⟩ := by
          apply Subtype.ext
          apply Prod.ext
          · calc G.arrows.obj.map f (ιR.hom.app X ⟨(Limits.pullback.fst s t).app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_fst X p⟩)
                = ιR.hom.app Y ((spaceRestriction B S hS R qR).toFunctor.map f
                    ⟨(Limits.pullback.fst s t).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_fst X p⟩) :=
                  (ιR.hom.naturality_apply f _).symm
              _ = ιR.hom.app Y ⟨(Limits.pullback.fst s t).app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                    ((spaceRestriction B S hS (Limits.pullback s t)
                      (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1,
                    hmem_fst Y _⟩ :=
                  by
                    congr 1
                    apply Subtype.ext
                    show R.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f.unop).op
                        ((Limits.pullback.fst s t).app
                          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1) =
                      (Limits.pullback.fst s t).app
                        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                        ((spaceRestriction B S hS (Limits.pullback s t)
                          (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1
                    exact ((Limits.pullback.fst s t).naturality_apply
                      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f.unop).op p.1).symm
          · calc G.arrows.obj.map f (ιR.hom.app X ⟨(Limits.pullback.snd s t).app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_snd X p⟩)
                = ιR.hom.app Y ((spaceRestriction B S hS R qR).toFunctor.map f
                    ⟨(Limits.pullback.snd s t).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_snd X p⟩) :=
                  (ιR.hom.naturality_apply f _).symm
              _ = ιR.hom.app Y ⟨(Limits.pullback.snd s t).app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                    ((spaceRestriction B S hS (Limits.pullback s t)
                      (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1,
                    hmem_snd Y _⟩ :=
                  by
                    congr 1
                    apply Subtype.ext
                    show R.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f.unop).op
                        ((Limits.pullback.snd s t).app
                          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1) =
                      (Limits.pullback.snd s t).app
                        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                        ((spaceRestriction B S hS (Limits.pullback s t)
                          (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1
                    exact ((Limits.pullback.snd s t).naturality_apply
                      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f.unop).op p.1).symm
        have hcomp' : G.toGroupoidInFunctors.comp.app Y
            ⟨(ιR.hom.app Y ⟨(Limits.pullback.fst s t).app
                (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                ((spaceRestriction B S hS (Limits.pullback s t)
                  (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1,
                hmem_fst Y _⟩,
              ιR.hom.app Y ⟨(Limits.pullback.snd s t).app
                (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                ((spaceRestriction B S hS (Limits.pullback s t)
                  (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1,
                hmem_snd Y _⟩), hcomp_pair Y _⟩ =
            G.toGroupoidInFunctors.arrows.map f (G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X ⟨(Limits.pullback.fst s t).app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_fst X p⟩,
                ιR.hom.app X ⟨(Limits.pullback.snd s t).app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_snd X p⟩),
                hcomp_pair X p⟩) := by
          calc G.toGroupoidInFunctors.comp.app Y
                ⟨(ιR.hom.app Y ⟨(Limits.pullback.fst s t).app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                    ((spaceRestriction B S hS (Limits.pullback s t)
                      (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1,
                    hmem_fst Y _⟩,
                  ιR.hom.app Y ⟨(Limits.pullback.snd s t).app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                    ((spaceRestriction B S hS (Limits.pullback s t)
                      (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1,
                    hmem_snd Y _⟩), hcomp_pair Y _⟩
              = G.toGroupoidInFunctors.comp.app Y
                ((Stacks.Deformation.composableArrows G.objects.obj G.arrows.obj
                  G.source.hom G.target.hom).map f
                  ⟨(ιR.hom.app X ⟨(Limits.pullback.fst s t).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_fst X p⟩,
                    ιR.hom.app X ⟨(Limits.pullback.snd s t).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_snd X p⟩),
                    hcomp_pair X p⟩) := congrArg _ hpair.symm
            _ = G.toGroupoidInFunctors.arrows.map f (G.toGroupoidInFunctors.comp.app X
                ⟨(ιR.hom.app X ⟨(Limits.pullback.fst s t).app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_fst X p⟩,
                  ιR.hom.app X ⟨(Limits.pullback.snd s t).app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1, hmem_snd X p⟩),
                  hcomp_pair X p⟩) := hn
        calc ((fun X (p : (spaceRestriction B S hS (Limits.pullback s t)
                (Limits.pullback.fst s t ≫ qR)).toFunctor.obj X) =>
              ιR.inv.app X (G.toGroupoidInFunctors.comp.app X
                ⟨(ιR.hom.app X ⟨_, hmem_fst X p⟩,
                  ιR.hom.app X ⟨_, hmem_snd X p⟩), hcomp_pair X p⟩)) Y
              ((spaceRestriction B S hS (Limits.pullback s t)
                (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p)).1
            = (ιR.inv.app Y (G.toGroupoidInFunctors.comp.app Y
                ⟨(ιR.hom.app Y ⟨(Limits.pullback.fst s t).app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                    ((spaceRestriction B S hS (Limits.pullback s t)
                      (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1,
                    hmem_fst Y _⟩,
                  ιR.hom.app Y ⟨(Limits.pullback.snd s t).app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop))
                    ((spaceRestriction B S hS (Limits.pullback s t)
                      (Limits.pullback.fst s t ≫ qR)).toFunctor.map f p).1,
                    hmem_snd Y _⟩), hcomp_pair Y _⟩)).1 := rfl
          _ = (ιR.inv.app Y (G.toGroupoidInFunctors.arrows.map f
                (G.toGroupoidInFunctors.comp.app X
                  ⟨(ιR.hom.app X ⟨(Limits.pullback.fst s t).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1,
                      hmem_fst X p⟩,
                    ιR.hom.app X ⟨(Limits.pullback.snd s t).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1,
                      hmem_snd X p⟩), hcomp_pair X p⟩))).1 :=
              congrArg (fun z => (ιR.inv.app Y z).1) hcomp'
          _ = ((spaceRestriction B S hS R qR).toFunctor.map f
                (ιR.inv.app X (G.toGroupoidInFunctors.comp.app X
                  ⟨(ιR.hom.app X ⟨(Limits.pullback.fst s t).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1,
                      hmem_fst X p⟩,
                    ιR.hom.app X ⟨(Limits.pullback.snd s t).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1,
                      hmem_snd X p⟩), hcomp_pair X p⟩))).1 :=
              congrArg Subtype.val (ιR.inv.naturality_apply f _)
          _ = ((spaceRestriction B S hS R qR).toFunctor.map f
                ((fun X (p : (spaceRestriction B S hS (Limits.pullback s t)
                    (Limits.pullback.fst s t ≫ qR)).toFunctor.obj X) =>
                  ιR.inv.app X (G.toGroupoidInFunctors.comp.app X
                    ⟨(ιR.hom.app X ⟨_, hmem_fst X p⟩,
                      ιR.hom.app X ⟨_, hmem_snd X p⟩), hcomp_pair X p⟩)) X p)).1 := rfl }
  obtain ⟨cP, ⟨hcPq, hagreeC⟩, -⟩ := existsUnique_hom_of_spaceRestriction B S hS
    hsheafPB hR.isSheaf (Limits.pullback.fst s t ≫ qR) qR πP hπP g_c
  have hoverC : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (p : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))),
      qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        ((e.inv ≫ cP).app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p) =
        qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.val.1 := by
    intro X p
    have h := congrArg (fun α : Limits.pullback s t ⟶ yoneda.obj S =>
      α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (e.inv.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p)) hcPq
    calc qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          ((e.inv ≫ cP).app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p)
        = qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          ((Limits.pullback.fst s t).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (e.inv.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p)) := h
      _ = qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.val.1 :=
          congrArg _ (he _ p).1
  refine ⟨e.inv ≫ cP, hoverC, ?_⟩
  intro X p h1 h2
  have hqmem : e.inv.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p ∈
      (spaceRestriction B S hS (Limits.pullback s t)
        (Limits.pullback.fst s t ≫ qR)).obj X := by
    rw [mem_spaceRestriction_iff]
    show qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        ((Limits.pullback.fst s t).app
          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (e.inv.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p)) =
      B.inclusion.map X.unop.hom
    rw [(he _ p).1]
    exact (mem_spaceRestriction_iff B S hS R qR X p.val.1).1 h1
  have hagree := hagreeC X ⟨e.inv.app
    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p, hqmem⟩
  have step1 : ιR.hom.app X ⟨(e.inv ≫ cP).app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p, by
        rw [mem_spaceRestriction_iff]
        show qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            ((e.inv ≫ cP).app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p) =
          B.inclusion.map X.unop.hom
        rw [hoverC X p]
        exact (mem_spaceRestriction_iff B S hS R qR X p.val.1).1 h1⟩ =
      ιR.hom.app X (g_c.app X ⟨e.inv.app
          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p, hqmem⟩) :=
    congrArg (fun z => ιR.hom.app X z) (Subtype.ext hagree.symm)
  have step2 : ιR.hom.app X (g_c.app X ⟨e.inv.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p, hqmem⟩) =
      G.toGroupoidInFunctors.comp.app X
        ⟨(ιR.hom.app X ⟨p.val.1, h1⟩, ιR.hom.app X ⟨p.val.2, h2⟩), by
          show G.source.hom.app X (ιR.hom.app X ⟨p.val.1, h1⟩) =
            G.target.hom.app X (ιR.hom.app X ⟨p.val.2, h2⟩)
          rw [← hcompS X ⟨p.val.1, h1⟩, ← hcompT X ⟨p.val.2, h2⟩]
          exact congrArg _ (Subtype.ext p.property)⟩ := by
    show ιR.hom.app X (ιR.inv.app X (G.toGroupoidInFunctors.comp.app X
        ⟨(ιR.hom.app X ⟨(Limits.pullback.fst s t).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (e.inv.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p),
            hmem_fst X ⟨e.inv.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p, hqmem⟩⟩,
          ιR.hom.app X ⟨(Limits.pullback.snd s t).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (e.inv.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p),
            hmem_snd X ⟨e.inv.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p, hqmem⟩⟩),
          hcomp_pair X ⟨e.inv.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p, hqmem⟩⟩)) =
      G.toGroupoidInFunctors.comp.app X
        ⟨(ιR.hom.app X ⟨p.val.1, h1⟩, ιR.hom.app X ⟨p.val.2, h2⟩), by
          show G.source.hom.app X (ιR.hom.app X ⟨p.val.1, h1⟩) =
            G.target.hom.app X (ιR.hom.app X ⟨p.val.2, h2⟩)
          rw [← hcompS X ⟨p.val.1, h1⟩, ← hcompT X ⟨p.val.2, h2⟩]
          exact congrArg _ (Subtype.ext p.property)⟩
    have hι : ∀ z, ιR.hom.app X (ιR.inv.app X z) = z := fun z => by simp
    refine (hι _).trans ?_
    apply congrArg (G.toGroupoidInFunctors.comp.app X)
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z => ιR.hom.app X z) (Subtype.ext (he _ p).1)
    · exact congrArg (fun z => ιR.hom.app X z) (Subtype.ext (he _ p).2)
  exact step1.trans step2
/-- The extended source, target and composition form a groupoid at every scheme: the
  groupoid laws are equalities of morphisms out of presheaves with étale presentations by
schemes of `B`, hence are detected on `B`, where they hold in `G`. -/
private theorem pointwise_of_extension_comp
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (R : SchemePresheaf.{u}) (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (qR : R ⟶ yoneda.obj S) (πR : EtalePresentation R) (hπR : B.Contains πR.U)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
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
            exact congrArg _ (Subtype.ext p.property)⟩) :
    ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p)) := by
  classical
  obtain ⟨ePB, hePB⟩ := pullback_composable_iso s t
  let fstC : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R :=
    ePB.inv ≫ Limits.pullback.fst s t
  let sndC : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R :=
    ePB.inv ≫ Limits.pullback.snd s t
  have hfstC : ∀ (T : Scheme.{u}ᵒᵖ)
      (p : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj T),
      fstC.app T p = p.val.1 := fun T p => (hePB T p).1
  have hsndC : ∀ (T : Scheme.{u}ᵒᵖ)
      (p : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj T),
      sndC.app T p = p.val.2 := fun T p => (hePB T p).2
  have hCst : fstC ≫ s = sndC ≫ t := by
    ext T p
    show s.app T (fstC.app T p) = t.app T (sndC.app T p)
    rw [hfstC, hsndC]
    exact p.property
  let qC : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ yoneda.obj S :=
    fstC ≫ qR
  have hqCeq : fstC ≫ qR = sndC ≫ qR := by
    calc fstC ≫ qR = fstC ≫ (s ≫ yoneda.map (B.inclusion.map W.hom)) := by
          rw [hoverS]
      _ = (fstC ≫ s) ≫ yoneda.map (B.inclusion.map W.hom) :=
          (Category.assoc _ _ _).symm
      _ = (sndC ≫ t) ≫ yoneda.map (B.inclusion.map W.hom) := by rw [hCst]
      _ = sndC ≫ (t ≫ yoneda.map (B.inclusion.map W.hom)) :=
          Category.assoc _ _ _
      _ = sndC ≫ qR := by rw [hoverT]
  have hsheafU : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj W.left.obj) :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have hsheafPB : Presheaf.IsSheaf Scheme.fppfTopology (Limits.pullback s t) :=
    Stacks.CategoryTheory.Presheaf.isSheaf_pullback Scheme.fppfTopology s t hR.isSheaf hR.isSheaf hsheafU
  have hsheafC : Presheaf.IsSheaf Scheme.fppfTopology
      (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t) :=
    (Presheaf.isSheaf_of_iso_iff ePB).1 hsheafPB
  have eq_of_etaleAtlas_comp_eq : ∀ {F F' : SchemePresheaf.{u}}
      (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
      (hF' : Presheaf.IsSheaf Scheme.fppfTopology F')
      {U : Scheme.{u}} {a : yoneda.obj U ⟶ F} (ha : Spaces.EtaleAtlas a)
      (f₁ f₂ : F ⟶ F'), a ≫ f₁ = a ≫ f₂ → f₁ = f₂ := by
    intro F F' hF hF' U a ha f₁ f₂ h
    have hloc := Spaces.isLocallySurjective_atlasSheafHom hF ha
    let Φ := sheafCompose Scheme.fppfTopology uliftFunctor.{u + 1, u}
    let g₁ : (⟨F, hF⟩ : Sheaf Scheme.fppfTopology (Type u)) ⟶ ⟨F', hF'⟩ :=
      ObjectProperty.homMk f₁
    let g₂ : (⟨F, hF⟩ : Sheaf Scheme.fppfTopology (Type u)) ⟶ ⟨F', hF'⟩ :=
      ObjectProperty.homMk f₂
    have key : Spaces.atlasSheafHom hF a ≫ Φ.map g₁ =
        Spaces.atlasSheafHom hF a ≫ Φ.map g₂ := by
      apply ObjectProperty.hom_ext
      ext T ⟨x⟩
      have hx := congrArg (fun φ : yoneda.obj U ⟶ F' => φ.app T x) h
      simp only [NatTrans.comp_app, types_comp_apply] at hx
      change ULift.up (f₁.app T (a.app T x)) = ULift.up (f₂.app T (a.app T x))
      rw [hx]
    have h' := (cancel_epi _).1 key
    ext T x
    have hx' := congrArg (fun φ => (φ.hom.app T (ULift.up x)).down) h'
    simpa [Φ, g₁, g₂] using hx'
  have eq_of_B : ∀ {F F' : SchemePresheaf.{u}}
      (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
      (hF' : Presheaf.IsSheaf Scheme.fppfTopology F')
      (qF : F ⟶ yoneda.obj S) (πF : EtalePresentation F) (hπF : B.Contains πF.U)
      (f₁ f₂ : F ⟶ F'),
      (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
        (x : (spaceRestriction B S hS F qF).toFunctor.obj X),
        f₁.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 =
          f₂.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) →
      f₁ = f₂ := by
    intro F F' hF hF' qF πF hπF f₁ f₂ hagree
    refine eq_of_etaleAtlas_comp_eq hF hF' πF.isEtaleAtlas f₁ f₂ ?_
    let u' : F.obj (op πF.U) := yonedaEquiv πF.a
    let XU : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hπF (qF.app (op πF.U) u')
    have hu : u' ∈ (spaceRestriction B S hS F qF).obj (op XU) :=
      (mem_spaceRestriction_iff B S hS F qF (op XU) u').2 rfl
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp]
    exact hagree (op XU) ⟨u', hu⟩
  obtain ⟨eB, heB, -⟩ := Stacks.Deformation.existsUnique_identity
    G.toGroupoidInFunctors
  obtain ⟨iB, hiB, -⟩ := Stacks.Deformation.existsUnique_inverse
    G.toGroupoidInFunctors
  have hGBsource : G.toGroupoidInFunctors.source = G.source.hom := rfl
  have hGBtarget : G.toGroupoidInFunctors.target = G.target.hom := rfl
  have heB_src : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (z : G.objects.obj.obj X),
      G.source.hom.app X (eB.app X z) = z := by
    intro X z
    rw [heB X z]
    exact (G.toGroupoidInFunctors.pointwiseData X).toSetData.source_identity z
  have heB_tgt : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (z : G.objects.obj.obj X),
      G.target.hom.app X (eB.app X z) = z := by
    intro X z
    rw [heB X z]
    exact (G.toGroupoidInFunctors.pointwiseData X).toSetData.target_identity z
  have hiB_src : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (a : G.arrows.obj.obj X),
      G.source.hom.app X (iB.app X a) = G.target.hom.app X a := by
    intro X a
    rw [hiB X a]
    exact Stacks.Deformation.inverseArrow_source G.toGroupoidInFunctors X a
  have hiB_tgt : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (a : G.arrows.obj.obj X),
      G.target.hom.app X (iB.app X a) = G.source.hom.app X a := by
    intro X a
    rw [hiB X a]
    exact Stacks.Deformation.inverseArrow_target G.toGroupoidInFunctors X a
  have hGBcomp_src : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (p : (Stacks.Deformation.composableArrows G.objects.obj G.arrows.obj
        G.source.hom G.target.hom).obj X),
      G.source.hom.app X (G.toGroupoidInFunctors.comp.app X p) =
        G.source.hom.app X p.val.2 := by
    intro X p
    exact (G.toGroupoidInFunctors.pointwiseData X).source_comp p.val.1 p.val.2
      p.property
  have hGBcomp_tgt : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (p : (Stacks.Deformation.composableArrows G.objects.obj G.arrows.obj
        G.source.hom G.target.hom).obj X),
      G.target.hom.app X (G.toGroupoidInFunctors.comp.app X p) =
        G.target.hom.app X p.val.1 := by
    intro X p
    exact (G.toGroupoidInFunctors.pointwiseData X).target_comp p.val.1 p.val.2
      p.property
  have hGBcomp_id_left : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (a : G.arrows.obj.obj X)
      (h : G.source.hom.app X (eB.app X (G.target.hom.app X a)) =
        G.target.hom.app X a),
      G.toGroupoidInFunctors.comp.app X ⟨(eB.app X (G.target.hom.app X a), a), h⟩ =
        a := by
    intro X a _h
    have he : eB.app X (G.target.hom.app X a) =
        (G.toGroupoidInFunctors.pointwiseData X).identityOf
          (G.target.hom.app X a) := heB X _
    have step1 : G.toGroupoidInFunctors.comp.app X
          ⟨(eB.app X (G.target.hom.app X a), a), _h⟩ =
        G.toGroupoidInFunctors.comp.app X
          ⟨((G.toGroupoidInFunctors.pointwiseData X).identityOf
            (G.target.hom.app X a), a),
            (G.toGroupoidInFunctors.pointwiseData X).toSetData.source_identity _⟩ :=
      congrArg (fun z => G.toGroupoidInFunctors.comp.app X z)
        (Subtype.ext (Prod.ext he rfl))
    exact step1.trans
      ((G.toGroupoidInFunctors.pointwiseData X).toSetData.comp_identity_left a)
  have hGBcomp_id_right : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (a : G.arrows.obj.obj X)
      (h : G.source.hom.app X a =
        G.target.hom.app X (eB.app X (G.source.hom.app X a))),
      G.toGroupoidInFunctors.comp.app X
        ⟨(a, eB.app X (G.source.hom.app X a)), h⟩ = a := by
    intro X a _h
    have he : eB.app X (G.source.hom.app X a) =
        (G.toGroupoidInFunctors.pointwiseData X).identityOf
          (G.source.hom.app X a) := heB X _
    have step1 : G.toGroupoidInFunctors.comp.app X
          ⟨(a, eB.app X (G.source.hom.app X a)), _h⟩ =
        G.toGroupoidInFunctors.comp.app X
          ⟨(a, (G.toGroupoidInFunctors.pointwiseData X).identityOf
            (G.source.hom.app X a)),
            ((G.toGroupoidInFunctors.pointwiseData X).toSetData.target_identity
              _).symm⟩ :=
      congrArg (fun z => G.toGroupoidInFunctors.comp.app X z)
        (Subtype.ext (Prod.ext rfl he))
    exact step1.trans
      ((G.toGroupoidInFunctors.pointwiseData X).toSetData.comp_identity_right a)
  have hGBcomp_inv_left : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (a : G.arrows.obj.obj X)
      (h : G.source.hom.app X (iB.app X a) = G.target.hom.app X a),
      G.toGroupoidInFunctors.comp.app X ⟨(iB.app X a, a), h⟩ =
        eB.app X (G.source.hom.app X a) := by
    intro X a _h
    have hi : iB.app X a =
        (G.toGroupoidInFunctors.pointwiseData X).inverseOf a := hiB X a
    have he : eB.app X (G.source.hom.app X a) =
        (G.toGroupoidInFunctors.pointwiseData X).identityOf
          (G.source.hom.app X a) := heB X _
    calc G.toGroupoidInFunctors.comp.app X ⟨(iB.app X a, a), _h⟩
        = G.toGroupoidInFunctors.comp.app X
            ⟨((G.toGroupoidInFunctors.pointwiseData X).inverseOf a, a),
              (G.toGroupoidInFunctors.pointwiseData X).toSetData.source_inverse
                a⟩ :=
          congrArg (G.toGroupoidInFunctors.comp.app X)
            (Subtype.ext (Prod.ext hi rfl))
      _ = eB.app X (G.source.hom.app X a) := by
          rw [he]
          exact (G.toGroupoidInFunctors.pointwiseData X).toSetData.comp_inverse_left a
  have hGBcomp_inv_right : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (a : G.arrows.obj.obj X)
      (h : G.source.hom.app X a = G.target.hom.app X (iB.app X a)),
      G.toGroupoidInFunctors.comp.app X ⟨(a, iB.app X a), h⟩ =
        eB.app X (G.target.hom.app X a) := by
    intro X a _h
    have hi : iB.app X a =
        (G.toGroupoidInFunctors.pointwiseData X).inverseOf a := hiB X a
    have he : eB.app X (G.target.hom.app X a) =
        (G.toGroupoidInFunctors.pointwiseData X).identityOf
          (G.target.hom.app X a) := heB X _
    calc G.toGroupoidInFunctors.comp.app X ⟨(a, iB.app X a), _h⟩
        = G.toGroupoidInFunctors.comp.app X
            ⟨(a, (G.toGroupoidInFunctors.pointwiseData X).inverseOf a),
              ((G.toGroupoidInFunctors.pointwiseData X).toSetData.target_inverse
                a).symm⟩ :=
          congrArg (G.toGroupoidInFunctors.comp.app X)
            (Subtype.ext (Prod.ext rfl hi))
      _ = eB.app X (G.target.hom.app X a) := by
          rw [he]
          exact (G.toGroupoidInFunctors.pointwiseData X).toSetData.comp_inverse_right a
  have hGBcomp_assoc : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (a b d : G.arrows.obj.obj X)
      (hab : G.source.hom.app X a = G.target.hom.app X b)
      (hbd : G.source.hom.app X b = G.target.hom.app X d)
      (h1 : G.source.hom.app X
        (G.toGroupoidInFunctors.comp.app X ⟨(a, b), hab⟩) = G.target.hom.app X d)
      (h2 : G.source.hom.app X a = G.target.hom.app X
        (G.toGroupoidInFunctors.comp.app X ⟨(b, d), hbd⟩)),
      G.toGroupoidInFunctors.comp.app X
          ⟨(G.toGroupoidInFunctors.comp.app X ⟨(a, b), hab⟩, d), h1⟩ =
        G.toGroupoidInFunctors.comp.app X
          ⟨(a, G.toGroupoidInFunctors.comp.app X ⟨(b, d), hbd⟩), h2⟩ := by
    intro X a b d hab hbd _h1 _h2
    exact (G.toGroupoidInFunctors.pointwiseData X).toSetData.comp_assoc a b d hab hbd
  have hinjU : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (a b : (spaceRestriction B S hS (yoneda.obj W.left.obj)
        (yoneda.map (B.inclusion.map W.hom))).toFunctor.obj X),
      ιU.hom.app X a = ιU.hom.app X b → a = b := by
    intro X a b h
    have h2 := congrArg (ιU.inv.app X) h
    simpa using h2
  have hinjR : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (a b : (spaceRestriction B S hS R qR).toFunctor.obj X),
      ιR.hom.app X a = ιR.hom.app X b → a = b := by
    intro X a b h
    have h2 := congrArg (ιR.inv.app X) h
    simpa using h2
  have memR_of_q : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (y : R.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))),
      qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) y =
        B.inclusion.map X.unop.hom →
      y ∈ (spaceRestriction B S hS R qR).obj X :=
    fun X y hy => (mem_spaceRestriction_iff B S hS R qR X y).2 hy
  have hatlasU : Spaces.EtaleAtlas (𝟙 (yoneda.obj W.left.obj)) := by
    have h := (Spaces.etaleAtlas_yoneda_map_iff (𝟙 W.left.obj)).2
      ⟨inferInstance, inferInstance⟩
    simpa using h
  let πU : EtalePresentation (yoneda.obj W.left.obj) :=
    ⟨W.left.obj, 𝟙 _, hatlasU⟩
  have hπU : B.Contains πU.U := W.left.property
  have hUalg : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
      (yoneda.obj W.left.obj) := Spaces.IsAlgebraicSpace.yoneda_obj _
  obtain ⟨idR, ⟨hidRq, hidR⟩, -⟩ := existsUnique_hom_of_spaceRestriction B S hS
    hUalg.isSheaf hR.isSheaf (yoneda.map (B.inclusion.map W.hom)) qR πU hπU
    (ιU.hom ≫ eB ≫ ιR.inv)
  obtain ⟨invR, ⟨hinvRq, hinvR⟩, -⟩ := existsUnique_hom_of_spaceRestriction B S hS
    hR.isSheaf hR.isSheaf qR qR πR hπR (ιR.hom ≫ iB ≫ ιR.inv)
  have hidR_B : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (x : (spaceRestriction B S hS (yoneda.obj W.left.obj)
        (yoneda.map (B.inclusion.map W.hom))).toFunctor.obj X)
      (hmem : idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS R qR).obj X),
      ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1,
        hmem⟩ = eB.app X (ιU.hom.app X x) := by
    intro X x hmem
    have hsub : (⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1,
        hmem⟩ : (spaceRestriction B S hS R qR).toFunctor.obj X) =
        ιR.inv.app X (eB.app X (ιU.hom.app X x)) :=
      Subtype.ext (hidR X x).symm
    rw [hsub]
    have hh := congrFun (congrArg (fun α => α.app X) ιR.inv_hom_id) (eB.app X (ιU.hom.app X x))
    simp only [NatTrans.comp_app, types_comp_apply] at hh
    exact hh
  have hinvR_B : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (x : (spaceRestriction B S hS R qR).toFunctor.obj X)
      (hmem : invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS R qR).obj X),
      ιR.hom.app X ⟨invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1,
        hmem⟩ = iB.app X (ιR.hom.app X x) := by
    intro X x hmem
    have hsub : (⟨invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1,
        hmem⟩ : (spaceRestriction B S hS R qR).toFunctor.obj X) =
        ιR.inv.app X (iB.app X (ιR.hom.app X x)) :=
      Subtype.ext (hinvR X x).symm
    rw [hsub]
    have hh := congrFun (congrArg (fun α => α.app X) ιR.inv_hom_id) (iB.app X (ιR.hom.app X x))
    simp only [NatTrans.comp_app, types_comp_apply] at hh
    exact hh
  obtain ⟨πC, hπC⟩ : ∃ π : EtalePresentation
      (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t),
      B.Contains π.U := by
    obtain ⟨πP, hπP⟩ := exists_pullback_etalePresentation_contains B S hS W R qR πR
      hπR s t hoverS hoverT
    exact ⟨⟨πP.U, πP.a ≫ ePB.hom, πP.isEtaleAtlas.comp_iso ePB⟩, hπP⟩
  let F3 : Limits.pullback sndC fstC ⟶
      Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t :=
    Limits.pullback.fst sndC fstC
  let S3 : Limits.pullback sndC fstC ⟶
      Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t :=
    Limits.pullback.snd sndC fstC
  have hF3S3 : F3 ≫ sndC = S3 ≫ fstC := Limits.pullback.condition
  let qT : Limits.pullback sndC fstC ⟶ yoneda.obj S := F3 ≫ qC
  have hsheafT : Presheaf.IsSheaf Scheme.fppfTopology (Limits.pullback sndC fstC) :=
    Stacks.CategoryTheory.Presheaf.isSheaf_pullback Scheme.fppfTopology sndC fstC hsheafC hsheafC hR.isSheaf
  obtain ⟨πT, hπT⟩ : ∃ π : EtalePresentation (Limits.pullback sndC fstC),
      B.Contains π.U := by
    set u1 : yoneda.obj πC.U ⟶ R := πC.a ≫ sndC with hu1def
    set u2 : yoneda.obj πC.U ⟶ R := πC.a ≫ fstC with hu2def
    set hr := hR.representableDiagonal.relativelyRepresentable u1 with hrdef
    set W3 := hr.pullback u2 with hW3def
    set p1 : W3 ⟶ πC.U := hr.fst' u2 with hp1def
    set p2 : W3 ⟶ πC.U := hr.snd u2 with hp2def
    have sq3 := hr.isPullback u2
    have sq3' := hr.isPullback' u2
    let m3 : Limits.pullback u1 u2 ⟶ Limits.pullback sndC fstC :=
      Limits.pullback.map u1 u2 sndC fstC πC.a πC.a (𝟙 _) (by simp [hu1def])
        (by simp [hu2def])
    let aT : yoneda.obj W3 ⟶ Limits.pullback sndC fstC :=
      sq3.isoPullback.hom ≫ m3
    have haT : Spaces.EtaleAtlas aT := by
      have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderComposition]
          [Q.IsStableUnderBaseChange], MorphismProperty.presheaf Q πC.a →
          MorphismProperty.presheaf Q πC.a → MorphismProperty.presheaf Q aT := by
        intro Q _ _ hQa hQb
        have hbc : (MorphismProperty.presheaf Q).IsStableUnderBaseChange :=
          MorphismProperty.relative_isStableUnderBaseChange Q
        rw [(MorphismProperty.presheaf Q).cancel_left_of_respectsIso]
        exact (MorphismProperty.presheaf Q).pullbackMap hQa hQb rfl rfl
      have hcompE : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
        MorphismProperty.IsMultiplicative.toIsStableUnderComposition
      have hcompS' : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
        MorphismProperty.IsMultiplicative.toIsStableUnderComposition
      exact ⟨key @Etale πC.isEtaleAtlas.etale πC.isEtaleAtlas.etale,
        key @Surjective πC.isEtaleAtlas.surjective πC.isEtaleAtlas.surjective⟩
    have hmap : ∀ {X Y : Scheme.{u}} (h : yoneda.obj X ⟶ yoneda.obj Y),
        yoneda.map (yonedaEquiv h) = h := fun h =>
      yonedaEquiv.injective (by rw [yonedaEquiv_yoneda_map])
    have hu1q : u1 ≫ qR = πC.a ≫ qC := by
      calc u1 ≫ qR = πC.a ≫ (sndC ≫ qR) := by rw [hu1def, Category.assoc]
        _ = πC.a ≫ (fstC ≫ qR) := by rw [← hqCeq]
        _ = πC.a ≫ qC := rfl
    have hu2q : u2 ≫ qR = πC.a ≫ qC := by
      calc u2 ≫ qR = πC.a ≫ (fstC ≫ qR) := by rw [hu2def, Category.assoc]
        _ = πC.a ≫ qC := rfl
    have hw : p1 ≫ yonedaEquiv (πC.a ≫ qC) = p2 ≫ yonedaEquiv (πC.a ≫ qC) := by
      have h1 : yoneda.map p1 ≫ u1 = yoneda.map p2 ≫ u2 := sq3'.w
      have h2 := congrArg (fun α : yoneda.obj W3 ⟶ R => α ≫ qR) h1
      simp only [Category.assoc] at h2
      rw [hu1q, hu2q] at h2
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_comp, hmap]
      exact h2
    have hmono : Mono (Limits.pullback.lift p1 p2 hw) := by
      constructor
      intro Z k k' hk
      have e1 : k ≫ p1 = k' ≫ p1 := by
        have h := congrArg (fun m => m ≫ Limits.pullback.fst
          (yonedaEquiv (πC.a ≫ qC)) (yonedaEquiv (πC.a ≫ qC))) hk
        simpa using h
      have e2 : k ≫ p2 = k' ≫ p2 := by
        have h := congrArg (fun m => m ≫ Limits.pullback.snd
          (yonedaEquiv (πC.a ≫ qC)) (yonedaEquiv (πC.a ≫ qC))) hk
        simpa using h
      refine Limits.Types.ext_of_isPullback
        (sq3'.map ((evaluation _ _).obj (op Z))) (x₁ := k) (y₁ := k') ?_ ?_
      · exact e1
      · simpa using e2
    haveI := hmono
    exact ⟨⟨W3, aT, haT⟩, Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B
      (Limits.pullback.lift p1 p2 hw) (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπC hπC)⟩
  have hqU_s : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (z : R.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))),
      (yoneda.map (B.inclusion.map W.hom)).app
          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (s.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z) =
        qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z := by
    intro X z
    have hh := congrFun (congrArg (fun α => α.app
      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverS) z
    simpa using hh
  have hqU_t : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
      (z : R.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))),
      (yoneda.map (B.inclusion.map W.hom)).app
          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (t.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z) =
        qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z := by
    intro X z
    have hh := congrFun (congrArg (fun α => α.app
      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverT) z
    simpa using hh
  have hid_s : idR ≫ s = 𝟙 (yoneda.obj W.left.obj) := by
    apply eq_of_B hsheafU hsheafU (yoneda.map (B.inclusion.map W.hom)) πU hπU
    intro X x
    show s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) = x.1
    have hmem : idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS R qR).obj X := by
      apply memR_of_q
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hidRq) x.1
      simp only [NatTrans.comp_app, types_comp_apply] at hh
      rw [hh]
      exact (mem_spaceRestriction_iff B S hS (yoneda.obj W.left.obj)
        (yoneda.map (B.inclusion.map W.hom)) X x.1).1 x.2
    have h := hcompS X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
      x.1, hmem⟩
    rw [hidR_B X x hmem, heB_src] at h
    exact congrArg Subtype.val (hinjU X _ _ h)
  have hid_t : idR ≫ t = 𝟙 (yoneda.obj W.left.obj) := by
    apply eq_of_B hsheafU hsheafU (yoneda.map (B.inclusion.map W.hom)) πU hπU
    intro X x
    show t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) = x.1
    have hmem : idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS R qR).obj X := by
      apply memR_of_q
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hidRq) x.1
      simp only [NatTrans.comp_app, types_comp_apply] at hh
      rw [hh]
      exact (mem_spaceRestriction_iff B S hS (yoneda.obj W.left.obj)
        (yoneda.map (B.inclusion.map W.hom)) X x.1).1 x.2
    have h := hcompT X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
      x.1, hmem⟩
    rw [hidR_B X x hmem, heB_tgt] at h
    exact congrArg Subtype.val (hinjU X _ _ h)
  have hinv_s : invR ≫ s = t := by
    apply eq_of_B hR.isSheaf hsheafU qR πR hπR
    intro X x
    show s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
      t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1
    have hmem : invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS R qR).obj X := by
      apply memR_of_q
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hinvRq) x.1
      simp only [NatTrans.comp_app, types_comp_apply] at hh
      rw [hh]
      exact (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
    have h1 := hcompS X ⟨invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
      x.1, hmem⟩
    rw [hinvR_B X x hmem, hiB_src] at h1
    have h2 := hcompT X x
    exact congrArg Subtype.val (hinjU X _ _ (h1.trans h2.symm))
  have hinv_t : invR ≫ t = s := by
    apply eq_of_B hR.isSheaf hsheafU qR πR hπR
    intro X x
    show t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
      s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1
    have hmem : invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS R qR).obj X := by
      apply memR_of_q
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hinvRq) x.1
      simp only [NatTrans.comp_app, types_comp_apply] at hh
      rw [hh]
      exact (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
    have h1 := hcompT X ⟨invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
      x.1, hmem⟩
    rw [hinvR_B X x hmem, hiB_tgt] at h1
    have h2 := hcompS X x
    exact congrArg Subtype.val (hinjU X _ _ (h1.trans h2.symm))
  have hc_s : c ≫ s = sndC ≫ s := by
    apply eq_of_B hsheafC hsheafU qC πC hπC
    intro X p
    show s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1) =
      s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (sndC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1)
    rw [hsndC]
    have hpq : qC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1 =
        B.inclusion.map X.unop.hom :=
      (mem_spaceRestriction_iff B S hS _ qC X p.1).1 p.2
    have hq1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1.val.1 =
        B.inclusion.map X.unop.hom := by
      have hqc : qC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1 =
          qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1.val.1 := by
        have hqr : qC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1 =
            qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              (fstC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1) := rfl
        rw [hfstC] at hqr
        exact hqr
      rw [hqc] at hpq
      exact hpq
    have hq2 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1.val.2 =
        B.inclusion.map X.unop.hom := by
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hqCeq) p.1
      simp only [NatTrans.comp_app, types_comp_apply, hfstC, hsndC] at hh
      rw [← hh]
      exact hq1
    have hmem1 : p.1.val.1 ∈ (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ hq1
    have hmem2 : p.1.val.2 ∈ (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ hq2
    have hmemc : c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1 ∈
        (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ (by rw [hoverC X p.1]; exact hq1)
    have h1 := hcompS X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
      p.1, hmemc⟩
    have h2 := congrArg (G.source.hom.app X) (hcompC X p.1 hmem1 hmem2)
    have h3 := hGBcomp_src X ⟨(ιR.hom.app X ⟨p.1.val.1, hmem1⟩,
      ιR.hom.app X ⟨p.1.val.2, hmem2⟩), by
      show G.source.hom.app X (ιR.hom.app X ⟨p.1.val.1, hmem1⟩) =
        G.target.hom.app X (ιR.hom.app X ⟨p.1.val.2, hmem2⟩)
      rw [← hcompS X ⟨p.1.val.1, hmem1⟩, ← hcompT X ⟨p.1.val.2, hmem2⟩]
      exact congrArg _ (Subtype.ext p.1.property)⟩
    have h4 := hcompS X ⟨p.1.val.2, hmem2⟩
    have key : ιU.hom.app X ⟨s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1), by
        rw [mem_spaceRestriction_iff]
        rw [hqU_s]
        exact (mem_spaceRestriction_iff B S hS R qR X _).1 hmemc⟩ =
        ιU.hom.app X ⟨s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          p.1.val.2, by
          rw [mem_spaceRestriction_iff]
          rw [hqU_s]
          exact (mem_spaceRestriction_iff B S hS R qR X _).1 hmem2⟩ :=
      h1.trans (h2.trans (h3.trans h4.symm))
    exact congrArg Subtype.val (hinjU X _ _ key)
  have hc_t : c ≫ t = fstC ≫ t := by
    apply eq_of_B hsheafC hsheafU qC πC hπC
    intro X p
    show t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1) =
      t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (fstC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1)
    rw [hfstC]
    have hpq : qC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1 =
        B.inclusion.map X.unop.hom :=
      (mem_spaceRestriction_iff B S hS _ qC X p.1).1 p.2
    have hq1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1.val.1 =
        B.inclusion.map X.unop.hom := by
      have hqc : qC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1 =
          qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1.val.1 := by
        have hqr : qC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1 =
            qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              (fstC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1) := rfl
        rw [hfstC] at hqr
        exact hqr
      rw [hqc] at hpq
      exact hpq
    have hq2 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1.val.2 =
        B.inclusion.map X.unop.hom := by
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hqCeq) p.1
      simp only [NatTrans.comp_app, types_comp_apply, hfstC, hsndC] at hh
      rw [← hh]
      exact hq1
    have hmem1 : p.1.val.1 ∈ (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ hq1
    have hmem2 : p.1.val.2 ∈ (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ hq2
    have hmemc : c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1 ∈
        (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ (by rw [hoverC X p.1]; exact hq1)
    have h1 := hcompT X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
      p.1, hmemc⟩
    have h2 := congrArg (G.target.hom.app X) (hcompC X p.1 hmem1 hmem2)
    have h3 := hGBcomp_tgt X ⟨(ιR.hom.app X ⟨p.1.val.1, hmem1⟩,
      ιR.hom.app X ⟨p.1.val.2, hmem2⟩), by
      show G.source.hom.app X (ιR.hom.app X ⟨p.1.val.1, hmem1⟩) =
        G.target.hom.app X (ιR.hom.app X ⟨p.1.val.2, hmem2⟩)
      rw [← hcompS X ⟨p.1.val.1, hmem1⟩, ← hcompT X ⟨p.1.val.2, hmem2⟩]
      exact congrArg _ (Subtype.ext p.1.property)⟩
    have h4 := hcompT X ⟨p.1.val.1, hmem1⟩
    have key : ιU.hom.app X ⟨t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1), by
        rw [mem_spaceRestriction_iff]
        rw [hqU_t]
        exact (mem_spaceRestriction_iff B S hS R qR X _).1 hmemc⟩ =
        ιU.hom.app X ⟨t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          p.1.val.1, by
          rw [mem_spaceRestriction_iff]
          rw [hqU_t]
          exact (mem_spaceRestriction_iff B S hS R qR X _).1 hmem1⟩ :=
      h1.trans (h2.trans (h3.trans h4.symm))
    exact congrArg Subtype.val (hinjU X _ _ key)
  have hcq : c ≫ qR = fstC ≫ qR := by
    apply eq_of_B hsheafC
      ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _))
      qC πC hπC
    intro X p
    show qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1) =
      qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (fstC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) p.1)
    rw [hfstC]
    exact hoverC X p.1
  set idPairL : R ⟶ Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t :=
    (Limits.pullback.lift (t ≫ idR) (𝟙 R) (by
      simp only [Category.assoc, hid_s, Category.comp_id, Category.id_comp])) ≫ ePB.hom with hidPairLdef
  set idPairR : R ⟶ Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t :=
    (Limits.pullback.lift (𝟙 R) (s ≫ idR) (by
      simp only [Category.id_comp, Category.assoc, hid_t, Category.comp_id])) ≫ ePB.hom with hidPairRdef
  set invPairL : R ⟶ Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t :=
    (Limits.pullback.lift invR (𝟙 R) (by simp only [hinv_s, Category.id_comp])) ≫ ePB.hom with hinvPairLdef
  set invPairR : R ⟶ Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t :=
    (Limits.pullback.lift (𝟙 R) invR (by simp only [Category.id_comp, hinv_t])) ≫ ePB.hom with hinvPairRdef
  have hehom_fst : ePB.hom ≫ fstC = Limits.pullback.fst s t := by
    ext T y
    show fstC.app T (ePB.hom.app T y) = (Limits.pullback.fst s t).app T y
    rw [hfstC]
    have h := (hePB T (ePB.hom.app T y)).1
    have h2 : ePB.inv.app T (ePB.hom.app T y) = y := by
      have hh := congrFun (congrArg (fun α => α.app T) ePB.hom_inv_id) y
      simpa using hh
    rw [h2] at h
    exact h.symm
  have hehom_snd : ePB.hom ≫ sndC = Limits.pullback.snd s t := by
    ext T y
    show sndC.app T (ePB.hom.app T y) = (Limits.pullback.snd s t).app T y
    rw [hsndC]
    have h := (hePB T (ePB.hom.app T y)).2
    have h2 : ePB.inv.app T (ePB.hom.app T y) = y := by
      have hh := congrFun (congrArg (fun α => α.app T) ePB.hom_inv_id) y
      simpa using hh
    rw [h2] at h
    exact h.symm
  have hpair_fst : ∀ {D : SchemePresheaf.{u}}
      (φ : D ⟶ Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t)
      (f : D ⟶ R), φ ≫ fstC = f →
      ∀ (T : Scheme.{u}ᵒᵖ) (z : D.obj T), (φ.app T z).val.1 = f.app T z := by
    intro D φ f hf T z
    have h := congrFun (congrArg (fun α => α.app T) hf) z
    simp only [NatTrans.comp_app, types_comp_apply, hfstC] at h
    exact h
  have hpair_snd : ∀ {D : SchemePresheaf.{u}}
      (φ : D ⟶ Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t)
      (f : D ⟶ R), φ ≫ sndC = f →
      ∀ (T : Scheme.{u}ᵒᵖ) (z : D.obj T), (φ.app T z).val.2 = f.app T z := by
    intro D φ f hf T z
    have h := congrFun (congrArg (fun α => α.app T) hf) z
    simp only [NatTrans.comp_app, types_comp_apply, hsndC] at h
    exact h
  have hidPairL_fst : idPairL ≫ fstC = t ≫ idR := by
    rw [hidPairLdef, Category.assoc, hehom_fst, Limits.pullback.lift_fst]
  have hidPairL_snd : idPairL ≫ sndC = 𝟙 R := by
    rw [hidPairLdef, Category.assoc, hehom_snd, Limits.pullback.lift_snd]
  have hidPairR_fst : idPairR ≫ fstC = 𝟙 R := by
    rw [hidPairRdef, Category.assoc, hehom_fst, Limits.pullback.lift_fst]
  have hidPairR_snd : idPairR ≫ sndC = s ≫ idR := by
    rw [hidPairRdef, Category.assoc, hehom_snd, Limits.pullback.lift_snd]
  have hinvPairL_fst : invPairL ≫ fstC = invR := by
    rw [hinvPairLdef, Category.assoc, hehom_fst, Limits.pullback.lift_fst]
  have hinvPairL_snd : invPairL ≫ sndC = 𝟙 R := by
    rw [hinvPairLdef, Category.assoc, hehom_snd, Limits.pullback.lift_snd]
  have hinvPairR_fst : invPairR ≫ fstC = 𝟙 R := by
    rw [hinvPairRdef, Category.assoc, hehom_fst, Limits.pullback.lift_fst]
  have hinvPairR_snd : invPairR ≫ sndC = invR := by
    rw [hinvPairRdef, Category.assoc, hehom_snd, Limits.pullback.lift_snd]
  have hidCompL : idPairL ≫ c = 𝟙 R := by
    apply eq_of_B hR.isSheaf hR.isSheaf qR πR hπR
    intro X x
    show c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (idPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) = x.1
    have hmemt : t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS (yoneda.obj W.left.obj)
          (yoneda.map (B.inclusion.map W.hom))).obj X :=
      (mem_spaceRestriction_iff B S hS _ _ X _).2
        ((hqU_t X x.1).trans ((mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2))
    have hmemid_t : idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) ∈
        (spaceRestriction B S hS R qR).obj X := by
      apply memR_of_q
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hidRq)
        (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1)
      simp only [NatTrans.comp_app, types_comp_apply] at hh
      rw [hh, hqU_t]
      exact (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
    have hval1 : (idPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.1 =
        idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) := by
      simpa using hpair_fst idPairL (t ≫ idR) hidPairL_fst _ x.1
    have hval2 : (idPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.2 = x.1 := by
      simpa using hpair_snd idPairL (𝟙 R) hidPairL_snd _ x.1
    have hmem1 : (idPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.1 ∈ (spaceRestriction B S hS R qR).obj X := by
      rw [hval1]; exact hmemid_t
    have hmem2 : (idPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.2 ∈ (spaceRestriction B S hS R qR).obj X := by
      rw [hval2]; exact x.2
    have hmemc : c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (idPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) ∈
        (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ (by
        rw [hoverC X (idPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          x.1)]
        exact (mem_spaceRestriction_iff B S hS R qR X _).1 hmem1)
    have hι1 : ιR.hom.app X ⟨(idPairL.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩ =
        eB.app X (G.target.hom.app X (ιR.hom.app X x)) := by
      have step1 : ιR.hom.app X ⟨(idPairL.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩ =
          ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
            hmemid_t⟩ :=
        congrArg (fun z => ιR.hom.app X z) (Subtype.ext hval1)
      have step2 : ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
            hmemid_t⟩ =
          eB.app X (ιU.hom.app X ⟨t.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, hmemt⟩) :=
        hidR_B X ⟨t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1,
          hmemt⟩ hmemid_t
      have step3 : eB.app X (ιU.hom.app X ⟨t.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, hmemt⟩) =
          eB.app X (G.target.hom.app X (ιR.hom.app X x)) :=
        congrArg (fun z => eB.app X z) (hcompT X x)
      exact step1.trans (step2.trans step3)
    have hι2 : ιR.hom.app X ⟨(idPairL.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2, hmem2⟩ =
        ιR.hom.app X x :=
      congrArg (fun z => ιR.hom.app X z) (Subtype.ext hval2)
    have key : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (idPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1), hmemc⟩ =
        ιR.hom.app X x := by
      have kstep1 : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (idPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
            hmemc⟩ =
          G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X ⟨(idPairL.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩,
                ιR.hom.app X ⟨(idPairL.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                  hmem2⟩), by
                show G.source.hom.app X (ιR.hom.app X ⟨(idPairL.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1,
                    hmem1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(idPairL.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                    hmem2⟩)
                rw [hι1, hι2]
                exact heB_src X _⟩ :=
            hcompC X _ hmem1 hmem2
      have kstep2 : G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X ⟨(idPairL.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩,
                ιR.hom.app X ⟨(idPairL.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                  hmem2⟩), by
                show G.source.hom.app X (ιR.hom.app X ⟨(idPairL.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1,
                    hmem1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(idPairL.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                    hmem2⟩)
                rw [hι1, hι2]
                exact heB_src X _⟩ =
          G.toGroupoidInFunctors.comp.app X
              ⟨(eB.app X (G.target.hom.app X (ιR.hom.app X x)), ιR.hom.app X x),
                heB_src X _⟩ :=
            congrArg (fun z => G.toGroupoidInFunctors.comp.app X z) (Subtype.ext (Prod.ext hι1 hι2))
      have kstep3 : G.toGroupoidInFunctors.comp.app X
              ⟨(eB.app X (G.target.hom.app X (ιR.hom.app X x)), ιR.hom.app X x),
                heB_src X _⟩ =
          ιR.hom.app X x :=
hGBcomp_id_left X _ (heB_src X _)
      exact ((kstep1).trans kstep2).trans kstep3
    exact congrArg Subtype.val (hinjR X _ _ key)
  have hidCompR : idPairR ≫ c = 𝟙 R := by
    apply eq_of_B hR.isSheaf hR.isSheaf qR πR hπR
    intro X x
    show c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (idPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) = x.1
    have hmems : s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS (yoneda.obj W.left.obj)
          (yoneda.map (B.inclusion.map W.hom))).obj X :=
      (mem_spaceRestriction_iff B S hS _ _ X _).2
        ((hqU_s X x.1).trans ((mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2))
    have hmemid_s : idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) ∈
        (spaceRestriction B S hS R qR).obj X := by
      apply memR_of_q
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hidRq)
        (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1)
      simp only [NatTrans.comp_app, types_comp_apply] at hh
      rw [hh, hqU_s]
      exact (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
    have hval1 : (idPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.1 = x.1 := by
      simpa using hpair_fst idPairR (𝟙 R) hidPairR_fst _ x.1
    have hval2 : (idPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.2 =
        idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) := by
      simpa using hpair_snd idPairR (s ≫ idR) hidPairR_snd _ x.1
    have hmem1 : (idPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.1 ∈ (spaceRestriction B S hS R qR).obj X := by
      rw [hval1]; exact x.2
    have hmem2 : (idPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.2 ∈ (spaceRestriction B S hS R qR).obj X := by
      rw [hval2]; exact hmemid_s
    have hmemc : c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (idPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) ∈
        (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ (by
        rw [hoverC X (idPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          x.1)]
        exact (mem_spaceRestriction_iff B S hS R qR X _).1 hmem1)
    have hι1 : ιR.hom.app X ⟨(idPairR.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩ =
        ιR.hom.app X x :=
      congrArg (fun z => ιR.hom.app X z) (Subtype.ext hval1)
    have hι2 : ιR.hom.app X ⟨(idPairR.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2, hmem2⟩ =
        eB.app X (G.source.hom.app X (ιR.hom.app X x)) := by
      have istep1 : ιR.hom.app X ⟨(idPairR.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2, hmem2⟩ =
          ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
              hmemid_s⟩ :=
congrArg (fun z => ιR.hom.app X z) (Subtype.ext hval2)
      have istep2 : ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
              hmemid_s⟩ =
          eB.app X (ιU.hom.app X ⟨s.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, hmems⟩) :=
            hidR_B X ⟨s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1,
              hmems⟩ hmemid_s
      have istep3 : eB.app X (ιU.hom.app X ⟨s.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, hmems⟩) =
          eB.app X (G.source.hom.app X (ιR.hom.app X x)) :=
            congrArg (fun z => eB.app X z) (hcompS X x)
      exact ((istep1).trans istep2).trans istep3
    have key : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (idPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1), hmemc⟩ =
        ιR.hom.app X x := by
      have kstep1 : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (idPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
            hmemc⟩ =
          G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X ⟨(idPairR.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩,
                ιR.hom.app X ⟨(idPairR.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                  hmem2⟩), by
                show G.source.hom.app X (ιR.hom.app X ⟨(idPairR.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1,
                    hmem1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(idPairR.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                    hmem2⟩)
                rw [hι1, hι2]
                exact (heB_tgt X _).symm⟩ :=
            hcompC X _ hmem1 hmem2
      have kstep2 : G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X ⟨(idPairR.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩,
                ιR.hom.app X ⟨(idPairR.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                  hmem2⟩), by
                show G.source.hom.app X (ιR.hom.app X ⟨(idPairR.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1,
                    hmem1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(idPairR.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                    hmem2⟩)
                rw [hι1, hι2]
                exact (heB_tgt X _).symm⟩ =
          G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X x, eB.app X (G.source.hom.app X (ιR.hom.app X x))),
                (heB_tgt X _).symm⟩ :=
            congrArg (fun z => G.toGroupoidInFunctors.comp.app X z) (Subtype.ext (Prod.ext hι1 hι2))
      have kstep3 : G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X x, eB.app X (G.source.hom.app X (ιR.hom.app X x))),
                (heB_tgt X _).symm⟩ =
          ιR.hom.app X x :=
hGBcomp_id_right X _ (heB_tgt X _).symm
      exact ((kstep1).trans kstep2).trans kstep3
    exact congrArg Subtype.val (hinjR X _ _ key)
  have hinvCompL : invPairL ≫ c = s ≫ idR := by
    apply eq_of_B hR.isSheaf hR.isSheaf qR πR hπR
    intro X x
    show c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (invPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
      idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1)
    have hmems : s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS (yoneda.obj W.left.obj)
          (yoneda.map (B.inclusion.map W.hom))).obj X :=
      (mem_spaceRestriction_iff B S hS _ _ X _).2
        ((hqU_s X x.1).trans ((mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2))
    have hmemid_s : idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) ∈
        (spaceRestriction B S hS R qR).obj X := by
      apply memR_of_q
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hidRq)
        (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1)
      simp only [NatTrans.comp_app, types_comp_apply] at hh
      rw [hh, hqU_s]
      exact (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
    have hmeminv : invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS R qR).obj X := by
      apply memR_of_q
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hinvRq) x.1
      simp only [NatTrans.comp_app, types_comp_apply] at hh
      rw [hh]
      exact (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
    have hval1 : (invPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.1 =
        invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 :=
      hpair_fst invPairL invR hinvPairL_fst _ x.1
    have hval2 : (invPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.2 = x.1 := by
      simpa using hpair_snd invPairL (𝟙 R) hinvPairL_snd _ x.1
    have hmem1 : (invPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.1 ∈ (spaceRestriction B S hS R qR).obj X := by
      rw [hval1]; exact hmeminv
    have hmem2 : (invPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.2 ∈ (spaceRestriction B S hS R qR).obj X := by
      rw [hval2]; exact x.2
    have hmemc : c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (invPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) ∈
        (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ (by
        rw [hoverC X (invPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          x.1)]
        exact (mem_spaceRestriction_iff B S hS R qR X _).1 hmem1)
    have hι1 : ιR.hom.app X ⟨(invPairL.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩ =
        iB.app X (ιR.hom.app X x) := by
      have istepl1 : ιR.hom.app X ⟨(invPairL.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩ =
          ιR.hom.app X ⟨invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              x.1, hmeminv⟩ :=
congrArg (fun z => ιR.hom.app X z) (Subtype.ext hval1)
      have istepl2 : ιR.hom.app X ⟨invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              x.1, hmeminv⟩ =
          iB.app X (ιR.hom.app X x) :=
hinvR_B X x hmeminv
      exact (istepl1).trans istepl2
    have hι2 : ιR.hom.app X ⟨(invPairL.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2, hmem2⟩ =
        ιR.hom.app X x :=
      congrArg (fun z => ιR.hom.app X z) (Subtype.ext hval2)
    have hRHS : ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1), hmemid_s⟩ =
        eB.app X (G.source.hom.app X (ιR.hom.app X x)) := by
      have rstep1 : ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1), hmemid_s⟩ =
          eB.app X (ιU.hom.app X ⟨s.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, hmems⟩) :=
            hidR_B X ⟨s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1,
              hmems⟩ hmemid_s
      have rstep2 : eB.app X (ιU.hom.app X ⟨s.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, hmems⟩) =
          eB.app X (G.source.hom.app X (ιR.hom.app X x)) :=
            congrArg (fun z => eB.app X z) (hcompS X x)
      exact (rstep1).trans rstep2
    have key : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (invPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1), hmemc⟩ =
        ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1), hmemid_s⟩ := by
      have kstepl1 : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (invPairL.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
            hmemc⟩ =
          G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X ⟨(invPairL.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩,
                ιR.hom.app X ⟨(invPairL.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                  hmem2⟩), by
                show G.source.hom.app X (ιR.hom.app X ⟨(invPairL.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1,
                    hmem1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(invPairL.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                    hmem2⟩)
                rw [hι1, hι2]
                exact hiB_src X _⟩ :=
            hcompC X _ hmem1 hmem2
      have kstepl2 : G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X ⟨(invPairL.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩,
                ιR.hom.app X ⟨(invPairL.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                  hmem2⟩), by
                show G.source.hom.app X (ιR.hom.app X ⟨(invPairL.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1,
                    hmem1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(invPairL.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                    hmem2⟩)
                rw [hι1, hι2]
                exact hiB_src X _⟩ =
          G.toGroupoidInFunctors.comp.app X
              ⟨(iB.app X (ιR.hom.app X x), ιR.hom.app X x), hiB_src X _⟩ :=
            congrArg (fun z => G.toGroupoidInFunctors.comp.app X z) (Subtype.ext (Prod.ext hι1 hι2))
      have kstepl3 : G.toGroupoidInFunctors.comp.app X
              ⟨(iB.app X (ιR.hom.app X x), ιR.hom.app X x), hiB_src X _⟩ =
          eB.app X (G.source.hom.app X (ιR.hom.app X x)) :=
            hGBcomp_inv_left X _ (hiB_src X _)
      have kstepl4 : eB.app X (G.source.hom.app X (ιR.hom.app X x)) =
          ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              (s.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
              hmemid_s⟩ :=
hRHS.symm
      exact (((kstepl1).trans kstepl2).trans kstepl3).trans kstepl4
    exact congrArg Subtype.val (hinjR X _ _ key)
  have hinvCompR : invPairR ≫ c = t ≫ idR := by
    apply eq_of_B hR.isSheaf hR.isSheaf qR πR hπR
    intro X x
    show c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (invPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
      idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1)
    have hmemt : t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS (yoneda.obj W.left.obj)
          (yoneda.map (B.inclusion.map W.hom))).obj X :=
      (mem_spaceRestriction_iff B S hS _ _ X _).2
        ((hqU_t X x.1).trans ((mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2))
    have hmemid_t : idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) ∈
        (spaceRestriction B S hS R qR).obj X := by
      apply memR_of_q
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hidRq)
        (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1)
      simp only [NatTrans.comp_app, types_comp_apply] at hh
      rw [hh, hqU_t]
      exact (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
    have hmeminv : invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 ∈
        (spaceRestriction B S hS R qR).obj X := by
      apply memR_of_q
      have hh := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hinvRq) x.1
      simp only [NatTrans.comp_app, types_comp_apply] at hh
      rw [hh]
      exact (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
    have hval1 : (invPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.1 = x.1 := by
      simpa using hpair_fst invPairR (𝟙 R) hinvPairR_fst _ x.1
    have hval2 : (invPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.2 =
        invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 :=
      hpair_snd invPairR invR hinvPairR_snd _ x.1
    have hmem1 : (invPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.1 ∈ (spaceRestriction B S hS R qR).obj X := by
      rw [hval1]; exact x.2
    have hmem2 : (invPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        x.1).val.2 ∈ (spaceRestriction B S hS R qR).obj X := by
      rw [hval2]; exact hmeminv
    have hmemc : c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (invPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) ∈
        (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ (by
        rw [hoverC X (invPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          x.1)]
        exact (mem_spaceRestriction_iff B S hS R qR X _).1 hmem1)
    have hι1 : ιR.hom.app X ⟨(invPairR.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩ =
        ιR.hom.app X x :=
      congrArg (fun z => ιR.hom.app X z) (Subtype.ext hval1)
    have hι2 : ιR.hom.app X ⟨(invPairR.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2, hmem2⟩ =
        iB.app X (ιR.hom.app X x) := by
      have istepr1 : ιR.hom.app X ⟨(invPairR.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2, hmem2⟩ =
          ιR.hom.app X ⟨invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              x.1, hmeminv⟩ :=
congrArg (fun z => ιR.hom.app X z) (Subtype.ext hval2)
      have istepr2 : ιR.hom.app X ⟨invR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              x.1, hmeminv⟩ =
          iB.app X (ιR.hom.app X x) :=
hinvR_B X x hmeminv
      exact (istepr1).trans istepr2
    have hRHS : ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1), hmemid_t⟩ =
        eB.app X (G.target.hom.app X (ιR.hom.app X x)) := by
      have rstepr1 : ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1), hmemid_t⟩ =
          eB.app X (ιU.hom.app X ⟨t.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, hmemt⟩) :=
            hidR_B X ⟨t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1,
              hmemt⟩ hmemid_t
      have rstepr2 : eB.app X (ιU.hom.app X ⟨t.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, hmemt⟩) =
          eB.app X (G.target.hom.app X (ιR.hom.app X x)) :=
            congrArg (fun z => eB.app X z) (hcompT X x)
      exact (rstepr1).trans rstepr2
    have key : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
        (invPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1), hmemc⟩ =
        ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
          (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
          hmemid_t⟩ := by
      have kstepr1 : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            (invPairR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
            hmemc⟩ =
          G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X ⟨(invPairR.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩,
                ιR.hom.app X ⟨(invPairR.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                  hmem2⟩), by
                show G.source.hom.app X (ιR.hom.app X ⟨(invPairR.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1,
                    hmem1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(invPairR.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                    hmem2⟩)
                rw [hι1, hι2]
                exact (hiB_tgt X _).symm⟩ :=
            hcompC X _ hmem1 hmem2
      have kstepr2 : G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X ⟨(invPairR.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1, hmem1⟩,
                ιR.hom.app X ⟨(invPairR.app
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                  hmem2⟩), by
                show G.source.hom.app X (ιR.hom.app X ⟨(invPairR.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.1,
                    hmem1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(invPairR.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1).val.2,
                    hmem2⟩)
                rw [hι1, hι2]
                exact (hiB_tgt X _).symm⟩ =
          G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X x, iB.app X (ιR.hom.app X x)), (hiB_tgt X _).symm⟩ :=
            congrArg (fun z => G.toGroupoidInFunctors.comp.app X z) (Subtype.ext (Prod.ext hι1 hι2))
      have kstepr3 : G.toGroupoidInFunctors.comp.app X
              ⟨(ιR.hom.app X x, iB.app X (ιR.hom.app X x)), (hiB_tgt X _).symm⟩ =
          eB.app X (G.target.hom.app X (ιR.hom.app X x)) :=
            hGBcomp_inv_right X _ (hiB_tgt X _).symm
      have kstepr4 : eB.app X (G.target.hom.app X (ιR.hom.app X x)) =
          ιR.hom.app X ⟨idR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              (t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1),
              hmemid_t⟩ :=
hRHS.symm
      exact (((kstepr1).trans kstepr2).trans kstepr3).trans kstepr4
    exact congrArg Subtype.val (hinjR X _ _ key)
  set assocLPair : Limits.pullback sndC fstC ⟶
      Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t :=
    (Limits.pullback.lift (F3 ≫ c) (S3 ≫ sndC) (by
      calc (F3 ≫ c) ≫ s = F3 ≫ (c ≫ s) := Category.assoc _ _ _
        _ = F3 ≫ (sndC ≫ s) := by rw [hc_s]
        _ = (F3 ≫ sndC) ≫ s := (Category.assoc _ _ _).symm
        _ = (S3 ≫ fstC) ≫ s := by rw [hF3S3]
        _ = S3 ≫ (fstC ≫ s) := Category.assoc _ _ _
        _ = S3 ≫ (sndC ≫ t) := by rw [hCst]
        _ = (S3 ≫ sndC) ≫ t := (Category.assoc _ _ _).symm )) ≫ ePB.hom with hassocLdef
  set assocRPair : Limits.pullback sndC fstC ⟶
      Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t :=
    (Limits.pullback.lift (F3 ≫ fstC) (S3 ≫ c) (by
      calc (F3 ≫ fstC) ≫ s = F3 ≫ (fstC ≫ s) := Category.assoc _ _ _
        _ = F3 ≫ (sndC ≫ t) := by rw [hCst]
        _ = (F3 ≫ sndC) ≫ t := (Category.assoc _ _ _).symm
        _ = (S3 ≫ fstC) ≫ t := by rw [hF3S3]
        _ = S3 ≫ (fstC ≫ t) := Category.assoc _ _ _
        _ = S3 ≫ (c ≫ t) := by rw [hc_t]
        _ = (S3 ≫ c) ≫ t := (Category.assoc _ _ _).symm )) ≫ ePB.hom with hassocRdef
  have hassocL_fst : assocLPair ≫ fstC = F3 ≫ c := by
    rw [hassocLdef, Category.assoc, hehom_fst, Limits.pullback.lift_fst]
  have hassocL_snd : assocLPair ≫ sndC = S3 ≫ sndC := by
    rw [hassocLdef, Category.assoc, hehom_snd, Limits.pullback.lift_snd]
  have hassocR_fst : assocRPair ≫ fstC = F3 ≫ fstC := by
    rw [hassocRdef, Category.assoc, hehom_fst, Limits.pullback.lift_fst]
  have hassocR_snd : assocRPair ≫ sndC = S3 ≫ c := by
    rw [hassocRdef, Category.assoc, hehom_snd, Limits.pullback.lift_snd]

  have hassoc : assocLPair ≫ c = assocRPair ≫ c := by
    apply eq_of_B hsheafT hR.isSheaf qT πT hπT
    intro X z
    show c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1) = c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)
    have hbeq : (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2 = (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1 := by
      have hh := congrFun (congrArg (fun α => α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hF3S3) z.1
      simp only [NatTrans.comp_app, types_comp_apply, hsndC, hfstC] at hh
      exact hh
    have hzq : qC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1) = B.inclusion.map X.unop.hom :=
      (mem_spaceRestriction_iff B S hS _ qT X z.1).1 z.2
    have hq12_1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1 =
        B.inclusion.map X.unop.hom := by
      have hqr : qC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1) =
          qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (fstC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)) := rfl
      rw [hfstC] at hqr
      rw [hqr] at hzq
      exact hzq
    have hq12_2 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2 =
        B.inclusion.map X.unop.hom := by
      have hh := congrFun (congrArg (fun α => α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hqCeq) (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)
      simp only [NatTrans.comp_app, types_comp_apply, hfstC, hsndC] at hh
      rw [← hh]
      exact hq12_1
    have hq23_1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1 =
        B.inclusion.map X.unop.hom := by
      rw [← hbeq]
      exact hq12_2
    have hq23_2 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2 =
        B.inclusion.map X.unop.hom := by
      have hh := congrFun (congrArg (fun α => α.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hqCeq) (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)
      simp only [NatTrans.comp_app, types_comp_apply, hfstC, hsndC] at hh
      rw [← hh]
      exact hq23_1
    have hmema : (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1 ∈ (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ hq12_1
    have hmemb : (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2 ∈ (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ hq12_2
    have hmemb' : (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1 ∈ (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ hq23_1
    have hmemd : (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2 ∈ (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ hq23_2
    have ha1 : (assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1 =
        c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1) := by
      simpa using hpair_fst assocLPair (F3 ≫ c) hassocL_fst _ z.1
    have ha2 : (assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2 =
        sndC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1) := by
      simpa using hpair_snd assocLPair (S3 ≫ sndC) hassocL_snd _ z.1
    have hb1 : (assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1 =
        fstC.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1) := by
      simpa using hpair_fst assocRPair (F3 ≫ fstC) hassocR_fst _ z.1
    have hb2 : (assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2 =
        c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1) := by
      simpa using hpair_snd assocRPair (S3 ≫ c) hassocR_snd _ z.1
    have hmemL1 : (assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1 ∈
        (spaceRestriction B S hS R qR).obj X := by
      rw [ha1]
      exact memR_of_q X _ (by rw [hoverC X (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)]; exact hq12_1)
    have hmemL2 : (assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2 ∈
        (spaceRestriction B S hS R qR).obj X := by
      rw [ha2, hsndC]
      exact hmemd
    have hmemR1 : (assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1 ∈
        (spaceRestriction B S hS R qR).obj X := by
      rw [hb1, hfstC]
      exact hmema
    have hmemR2 : (assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2 ∈
        (spaceRestriction B S hS R qR).obj X := by
      rw [hb2]
      exact memR_of_q X _ (by rw [hoverC X (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)]; exact hq23_1)
    have hmemcL : c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1) ∈
        (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ (by
        rw [hoverC X (assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)]
        exact (mem_spaceRestriction_iff B S hS R qR X _).1 hmemL1)
    have hmemcR : c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1) ∈
        (spaceRestriction B S hS R qR).obj X :=
      memR_of_q X _ (by
        rw [hoverC X (assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)]
        exact (mem_spaceRestriction_iff B S hS R qR X _).1 hmemR1)
    have habG : G.source.hom.app X (ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩) =
        G.target.hom.app X (ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩) := by
      rw [← hcompS X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩,
        ← hcompT X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩]
      exact congrArg _ (Subtype.ext (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).property)
    have hbdG : G.source.hom.app X (ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemb'⟩) =
        G.target.hom.app X (ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩) := by
      rw [← hcompS X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemb'⟩,
        ← hcompT X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩]
      exact congrArg _ (Subtype.ext (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).property)
    have hbι : ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩ =
        ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemb'⟩ :=
      congrArg (fun z' => ιR.hom.app X z') (Subtype.ext hbeq)
    have hbdG' : G.source.hom.app X (ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩) =
        G.target.hom.app X (ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩) := by
      rw [hbι]
      exact hbdG
    have hιL1 : ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemL1⟩ =
        G.toGroupoidInFunctors.comp.app X
          ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩,
            ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩), habG⟩ := by
      have step1 : ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemL1⟩ =
          ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1),
            memR_of_q X _ (by rw [hoverC X (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)]; exact hq12_1)⟩ :=
        congrArg (fun z' => ιR.hom.app X z') (Subtype.ext ha1)
      have step2 : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1),
            memR_of_q X _ (by rw [hoverC X (F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)]; exact hq12_1)⟩ =
          G.toGroupoidInFunctors.comp.app X
            ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩,
              ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩), habG⟩ :=
        hcompC X _ hmema hmemb
      exact step1.trans step2
    have hιL2 : ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemL2⟩ =
        ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩ :=
      congrArg (fun z' => ιR.hom.app X z') (Subtype.ext (ha2.trans (hsndC _ _)))
    have hιR1 : ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemR1⟩ =
        ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩ :=
      congrArg (fun z' => ιR.hom.app X z') (Subtype.ext (hb1.trans (hfstC _ _)))
    have hιR2 : ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemR2⟩ =
        G.toGroupoidInFunctors.comp.app X
          ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩,
            ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩), hbdG'⟩ := by
      have step0 : ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemR2⟩ =
          ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1),
            memR_of_q X _ (by rw [hoverC X (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)]; exact hq23_1)⟩ :=
        congrArg (fun z' => ιR.hom.app X z') (Subtype.ext hb2)
      have step1 : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1),
            memR_of_q X _ (by rw [hoverC X (S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1)]; exact hq23_1)⟩ =
          G.toGroupoidInFunctors.comp.app X
            ⟨(ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemb'⟩,
              ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩), hbdG⟩ :=
        hcompC X _ hmemb' hmemd
      have step2 : G.toGroupoidInFunctors.comp.app X
            ⟨(ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemb'⟩,
              ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩), hbdG⟩ =
          G.toGroupoidInFunctors.comp.app X
            ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩,
              ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩), hbdG'⟩ :=
        congrArg (fun z' => G.toGroupoidInFunctors.comp.app X z')
          (Subtype.ext (Prod.ext hbι.symm rfl))
      exact step0.trans (step1.trans step2)
    have h1G : G.source.hom.app X (G.toGroupoidInFunctors.comp.app X
          ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩,
            ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩), habG⟩) =
        G.target.hom.app X (ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩) :=
      (hGBcomp_src X _).trans hbdG'
    have h2G : G.source.hom.app X (ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩) =
        G.target.hom.app X (G.toGroupoidInFunctors.comp.app X
          ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩,
            ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩), hbdG'⟩) :=
habG.trans (hGBcomp_tgt X ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩, ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩), hbdG'⟩).symm
    have key : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1), hmemcL⟩ =
        ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1), hmemcR⟩ := by
      have step1 : ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1), hmemcL⟩ =
          G.toGroupoidInFunctors.comp.app X
            ⟨(ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemL1⟩,
              ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemL2⟩), by
              show G.source.hom.app X (ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1,
                hmemL1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2,
                hmemL2⟩)
              rw [hιL1, hιL2]
              exact h1G⟩ :=
        hcompC X _ hmemL1 hmemL2
      have step2 : G.toGroupoidInFunctors.comp.app X
            ⟨(ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemL1⟩,
              ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemL2⟩), by
              show G.source.hom.app X (ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1,
                hmemL1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(assocLPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2,
                hmemL2⟩)
              rw [hιL1, hιL2]
              exact h1G⟩ =
          G.toGroupoidInFunctors.comp.app X
            ⟨(G.toGroupoidInFunctors.comp.app X
                ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩,
                  ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩), habG⟩,
              ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩), h1G⟩ :=
        congrArg (fun z' => G.toGroupoidInFunctors.comp.app X z')
          (Subtype.ext (Prod.ext hιL1 hιL2))
      have step3 : G.toGroupoidInFunctors.comp.app X
            ⟨(G.toGroupoidInFunctors.comp.app X
                ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩,
                  ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩), habG⟩,
              ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩), h1G⟩ =
          G.toGroupoidInFunctors.comp.app X
            ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩,
              G.toGroupoidInFunctors.comp.app X
                ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩,
                  ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩), hbdG'⟩), h2G⟩ :=
        hGBcomp_assoc X _ _ _ habG hbdG' h1G h2G
      have step4 : G.toGroupoidInFunctors.comp.app X
            ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmema⟩,
              G.toGroupoidInFunctors.comp.app X
                ⟨(ιR.hom.app X ⟨(F3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemb⟩,
                  ιR.hom.app X ⟨(S3.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemd⟩), hbdG'⟩), h2G⟩ =
          G.toGroupoidInFunctors.comp.app X
            ⟨(ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemR1⟩,
              ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemR2⟩), by
              show G.source.hom.app X (ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1,
                hmemR1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2,
                hmemR2⟩)
              rw [hιR1, hιR2]
              exact h2G⟩ :=
        congrArg (fun z' => G.toGroupoidInFunctors.comp.app X z')
          (Subtype.ext (Prod.ext hιR1.symm hιR2.symm))
      have step5 : G.toGroupoidInFunctors.comp.app X
            ⟨(ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1, hmemR1⟩,
              ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2, hmemR2⟩), by
              show G.source.hom.app X (ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.1,
                hmemR1⟩) = G.target.hom.app X (ιR.hom.app X ⟨(assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1).val.2,
                hmemR2⟩)
              rw [hιR1, hιR2]
              exact h2G⟩ =
          ιR.hom.app X ⟨c.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) (assocRPair.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) z.1), hmemcR⟩ :=
        (hcompC X _ hmemR1 hmemR2).symm
      exact step1.trans (step2.trans (step3.trans (step4.trans step5)))
    exact congrArg Subtype.val (hinjR X _ _ key)
  intro T
  exact ⟨Stacks.Deformation.PointwiseGroupoid.ofSetData
    { source := s.app T
      target := t.app T
      comp := fun p => c.app T p
      identity := idR.app T
      inverse := invR.app T
      source_identity := by
        intro x
        have h := congrFun (congrArg (fun α => α.app T) hid_s) x
        simpa using h
      target_identity := by
        intro x
        have h := congrFun (congrArg (fun α => α.app T) hid_t) x
        simpa using h
      source_inverse := by
        intro a
        have h := congrFun (congrArg (fun α => α.app T) hinv_s) a
        simpa using h
      target_inverse := by
        intro a
        have h := congrFun (congrArg (fun α => α.app T) hinv_t) a
        simpa using h
      source_comp := by
        intro p
        have h := congrFun (congrArg (fun α => α.app T) hc_s) p
        simpa [hsndC] using h
      target_comp := by
        intro p
        have h := congrFun (congrArg (fun α => α.app T) hc_t) p
        simpa [hfstC] using h
      comp_identity_left := by
        intro a
        have h := congrFun (congrArg (fun α => α.app T) hidCompL) a
        simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app,
          types_id_apply] at h
        have hval : idPairL.app T a =
            ⟨(idR.app T (t.app T a), a), by
              show s.app T (idR.app T (t.app T a)) = t.app T a
              have hh := congrFun (congrArg (fun α => α.app T) hid_s) (t.app T a)
              simpa using hh⟩ := by
          apply Subtype.ext
          apply Prod.ext
          · simpa using hpair_fst idPairL (t ≫ idR) hidPairL_fst T a
          · simpa using hpair_snd idPairL (𝟙 R) hidPairL_snd T a
        exact (congrArg (fun z' => c.app T z') hval).symm.trans h
      comp_identity_right := by
        intro a
        have h := congrFun (congrArg (fun α => α.app T) hidCompR) a
        simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app,
          types_id_apply] at h
        have hval : idPairR.app T a =
            ⟨(a, idR.app T (s.app T a)), by
              show s.app T a = t.app T (idR.app T (s.app T a))
              have hh := congrFun (congrArg (fun α => α.app T) hid_t) (s.app T a)
              simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app,
                types_id_apply] at hh
              exact hh.symm⟩ := by
          apply Subtype.ext
          apply Prod.ext
          · simpa using hpair_fst idPairR (𝟙 R) hidPairR_fst T a
          · simpa using hpair_snd idPairR (s ≫ idR) hidPairR_snd T a
        exact (congrArg (fun z' => c.app T z') hval).symm.trans h
      comp_assoc := by
        intro a b d hab hbd
        have hcond : (yonedaEquiv.symm (⟨(a, b), hab⟩ : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj T)) ≫ sndC =
            (yonedaEquiv.symm (⟨(b, d), hbd⟩ : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj T)) ≫ fstC := by
          apply yonedaEquiv.injective
          simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
          rw [hsndC, hfstC]
        let z : (Limits.pullback sndC fstC).obj T :=
          (Limits.pullback.lift ((yonedaEquiv.symm (⟨(a, b), hab⟩ : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj T)))
            ((yonedaEquiv.symm (⟨(b, d), hbd⟩ : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj T))) hcond).app T (𝟙 T.unop)
        have hF3z : F3.app T z = ⟨(a, b), hab⟩ := by
          have h := congrFun (congrArg (fun α => α.app T)
            (Limits.pullback.lift_fst _ _ hcond)) (𝟙 T.unop)
          simp only [NatTrans.comp_app, types_comp_apply] at h
          show (Limits.pullback.fst sndC fstC).app T
            ((Limits.pullback.lift _ _ hcond).app T (𝟙 T.unop)) = ⟨(a, b), hab⟩
          rw [h]
          rw [show (yonedaEquiv.symm (⟨(a, b), hab⟩ :
              (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj T)).app T
              (𝟙 T.unop) =
              (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).map
                (𝟙 T.unop).op (⟨(a, b), hab⟩ :
                  (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj T)
              from rfl]
          simp
        have hS3z : S3.app T z = ⟨(b, d), hbd⟩ := by
          have h := congrFun (congrArg (fun α => α.app T)
            (Limits.pullback.lift_snd _ _ hcond)) (𝟙 T.unop)
          simp only [NatTrans.comp_app, types_comp_apply] at h
          show (Limits.pullback.snd sndC fstC).app T
            ((Limits.pullback.lift _ _ hcond).app T (𝟙 T.unop)) = ⟨(b, d), hbd⟩
          rw [h]
          rw [show (yonedaEquiv.symm (⟨(b, d), hbd⟩ :
              (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj T)).app T
              (𝟙 T.unop) =
              (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).map
                (𝟙 T.unop).op (⟨(b, d), hbd⟩ :
                  (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj T)
              from rfl]
          simp
        have h := congrFun (congrArg (fun α => α.app T) hassoc) z
        simp only [NatTrans.comp_app, types_comp_apply] at h
        have hzL : assocLPair.app T z =
            ⟨(c.app T ⟨(a, b), hab⟩, d), by
              show s.app T (c.app T ⟨(a, b), hab⟩) = t.app T d
              have hh := congrFun (congrArg (fun α => α.app T) hc_s) ⟨(a, b), hab⟩
              simp only [NatTrans.comp_app, types_comp_apply, hsndC] at hh
              rw [hh]
              exact hbd⟩ := by
          apply Subtype.ext
          apply Prod.ext
          · have hh := hpair_fst assocLPair (F3 ≫ c) hassocL_fst T z
            simp only [NatTrans.comp_app, types_comp_apply] at hh
            rw [hF3z] at hh
            exact hh
          · have hh := hpair_snd assocLPair (S3 ≫ sndC) hassocL_snd T z
            simp only [NatTrans.comp_app, types_comp_apply] at hh
            rw [hS3z, hsndC] at hh
            exact hh
        have hzR : assocRPair.app T z =
            ⟨(a, c.app T ⟨(b, d), hbd⟩), by
              show s.app T a = t.app T (c.app T ⟨(b, d), hbd⟩)
              have hh := congrFun (congrArg (fun α => α.app T) hc_t) ⟨(b, d), hbd⟩
              simp only [NatTrans.comp_app, types_comp_apply, hfstC] at hh
              rw [hh]
              exact hab⟩ := by
          apply Subtype.ext
          apply Prod.ext
          · have hh := hpair_fst assocRPair (F3 ≫ fstC) hassocR_fst T z
            simp only [NatTrans.comp_app, types_comp_apply] at hh
            rw [hF3z, hfstC] at hh
            exact hh
          · have hh := hpair_snd assocRPair (S3 ≫ c) hassocR_snd T z
            simp only [NatTrans.comp_app, types_comp_apply] at hh
            rw [hS3z] at hh
            exact hh
        rw [hzL, hzR] at h
        exact h
      comp_inverse_left := by
        intro a
        have h := congrFun (congrArg (fun α => α.app T) hinvCompL) a
        simp only [NatTrans.comp_app, types_comp_apply] at h
        have hval : invPairL.app T a =
            ⟨(invR.app T a, a), by
              show s.app T (invR.app T a) = t.app T a
              have hh := congrFun (congrArg (fun α => α.app T) hinv_s) a
              simpa using hh⟩ := by
          apply Subtype.ext
          apply Prod.ext
          · simpa using hpair_fst invPairL invR hinvPairL_fst T a
          · simpa using hpair_snd invPairL (𝟙 R) hinvPairL_snd T a
        exact (congrArg (fun z' => c.app T z') hval).symm.trans h
      comp_inverse_right := by
        intro a
        have h := congrFun (congrArg (fun α => α.app T) hinvCompR) a
        simp only [NatTrans.comp_app, types_comp_apply] at h
        have hval : invPairR.app T a =
            ⟨(a, invR.app T a), by
              show s.app T a = t.app T (invR.app T a)
              have hh := congrFun (congrArg (fun α => α.app T) hinv_t) a
              simp only [NatTrans.comp_app, types_comp_apply] at hh
              exact hh.symm⟩ := by
          apply Subtype.ext
          apply Prod.ext
          · simpa using hpair_fst invPairR (𝟙 R) hinvPairR_fst T a
          · simpa using hpair_snd invPairR invR hinvPairR_snd T a
        exact (congrArg (fun z' => c.app T z') hval).symm.trans h }⟩

/-- The extended source and target are smooth: smoothness is read on the étale presentation
of `R` by a scheme of `B`, where it is the smoothness of the source and target of `G`. -/
private theorem smooth_of_extension_source_target
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A}
    (hGsm : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.IsSmooth B S hS G)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (R : SchemePresheaf.{u}) (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (qR : R ⟶ yoneda.obj S) (πR : EtalePresentation R) (hπR : B.Contains πR.U)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (hoverS : s ≫ yoneda.map (B.inclusion.map W.hom) = qR)
    (hoverT : t ≫ yoneda.map (B.inclusion.map W.hom) = qR)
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
        G.target.hom.app X (ιR.hom.app X x)) :
    HoldsViaSome @Smooth s ∧ HoldsViaSome @Smooth t := by
  classical
  obtain ⟨eU, heUinv⟩ := exists_iso_spaceRestriction_yoneda B S hS W
  have hmap : ∀ {X Y : Scheme.{u}} (h : yoneda.obj X ⟶ yoneda.obj Y),
      yoneda.map (yonedaEquiv h) = h := fun h =>
    yonedaEquiv.injective (by rw [yonedaEquiv_yoneda_map])
  set U' : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hπR (yonedaEquiv (πR.a ≫ qR)) with hU'def
  have hx0mem : (yonedaEquiv πR.a : R.obj (op πR.U)) ∈ (spaceRestriction B S hS R qR).obj (op U') :=
    (mem_spaceRestriction_iff B S hS R qR (op U') _).2 rfl
  set x0 : (spaceRestriction B S hS R qR).toFunctor.obj (op U') :=
    ⟨(yonedaEquiv πR.a : R.obj (op πR.U)), hx0mem⟩ with hx0def
  set c0 : yoneda.obj U' ⟶ (spaceRestriction B S hS R qR).toFunctor :=
    yonedaEquiv.symm x0 with hc0def
  haveI : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  haveI : MorphismProperty.RespectsIso (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.RespectsIso.inverseImage _ _
  have isPullback_of_app : ∀ {P X₂ X₃ X₄ : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
      {t : P ⟶ X₂} {l : P ⟶ X₃} {r : X₂ ⟶ X₄}
      {b : X₃ ⟶ X₄}, t ≫ r = l ≫ b →
      (∀ T, IsPullback (t.app T) (l.app T) (r.app T) (b.app T)) →
      IsPullback t l r b := by
    intro P X₂ X₃ X₄ t l r b w h
    refine IsPullback.of_isLimit' ⟨w⟩ ?_
    apply Limits.evaluationJointlyReflectsLimits
    intro T
    refine Limits.IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_ (h T).isLimit
    · exact Limits.cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · refine Limits.Cone.ext (Iso.refl _) ?_
      rintro (_ | _ | _)
      all_goals cat_disch
  have hmorph : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y),
      f ≫ B.inclusion.map Y.hom = B.inclusion.map X.hom →
      ∃ g : X ⟶ Y, (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g = f :=
    fun {X Y} f hf => ⟨Over.homMk (ObjectProperty.homMk f) (by
      apply B.inclusion.map_injective
      rw [Functor.map_comp]
      exact hf), rfl⟩
  have hc0app : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (v : Y ⟶ U'),
      (c0.app (op Y) v).1 = πR.a.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v) := by
    intro Y v
    have e1 : c0.app (op Y) v =
        (spaceRestriction B S hS R qR).toFunctor.map v.op x0 := by
      rw [hc0def]
      rfl
    rw [e1]
    show R.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op (yonedaEquiv πR.a) =
      πR.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v)
    have e2 := πR.a.naturality_apply ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op
      (𝟙 πR.U)
    have e3 : yonedaEquiv πR.a = πR.a.app (op πR.U) (𝟙 πR.U) := rfl
    rw [e3]
    exact e2.symm
  have hc0et : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) c0 := by
    refine MorphismProperty.relative.of_exists (fun {X} g => ?_)
    have hg_app : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (v : Y ⟶ X),
        (g.app (op Y) v).1 = R.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op
          (yonedaEquiv g).1 := by
      intro Y v
      have e := g.naturality_apply v.op (𝟙 X)
      change g.app (op Y) v =
        (spaceRestriction B S hS R qR).toFunctor.map v.op (g.app (op X) (𝟙 X)) at e
      rw [e]
      rfl
    have hxmem : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X)) (yonedaEquiv g).1 =
        B.inclusion.map X.hom :=
      (mem_spaceRestriction_iff B S hS R qR (op X) (yonedaEquiv g).1).1 (yonedaEquiv g).2
    set gall : yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X) ⟶ R :=
      yonedaEquiv.symm (yonedaEquiv g).1 with hgalldef
    set hr := πR.isEtaleAtlas.relativelyRepresentable with hrdef
    set W_sch := hr.pullback gall with hWdef
    set fst_sch := hr.fst' gall with hfstdef
    set snd_sch := hr.snd gall with hsnddef
    have hpbW : IsPullback (yoneda.map fst_sch) (yoneda.map snd_sch) πR.a gall :=
      hr.isPullback' gall
    have hgallq : gall ≫ qR = yoneda.map (B.inclusion.map X.hom) := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, hgalldef, Equiv.apply_symm_apply]
      exact hxmem
    have haq : πR.a ≫ qR = yoneda.map (yonedaEquiv (πR.a ≫ qR)) := (hmap _).symm
    have hkey : fst_sch ≫ yonedaEquiv (πR.a ≫ qR) =
        snd_sch ≫ B.inclusion.map X.hom := by
      have h1 : yoneda.map fst_sch ≫ (πR.a ≫ qR) = yoneda.map snd_sch ≫ (gall ≫ qR) := by
        rw [← Category.assoc, ← Category.assoc, hpbW.w]
      rw [haq, hgallq, ← yoneda.map_comp, ← yoneda.map_comp] at h1
      exact yoneda.map_injective h1
    have hmono : Mono (Limits.pullback.lift snd_sch fst_sch hkey.symm) := by
      constructor
      intro Z k k' hk
      have e1 : k ≫ fst_sch = k' ≫ fst_sch := by
        have h := congrArg (fun m => m ≫ Limits.pullback.snd (B.inclusion.map X.hom)
          (yonedaEquiv (πR.a ≫ qR))) hk
        simpa using h
      have e2 : k ≫ snd_sch = k' ≫ snd_sch := by
        have h := congrArg (fun m => m ≫ Limits.pullback.fst (B.inclusion.map X.hom)
          (yonedaEquiv (πR.a ≫ qR))) hk
        simpa using h
      refine Limits.Types.ext_of_isPullback (hpbW.map ((evaluation _ _).obj (op Z)))
        (x₁ := k) (y₁ := k') ?_ ?_
      · simpa using e1
      · simpa using e2
    haveI := hmono
    have hW : B.Contains W_sch := Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B
      (Limits.pullback.lift snd_sch fst_sch hkey.symm)
      (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt (B.inclusion.map X.hom) (yonedaEquiv (πR.a ≫ qR))
        X.left.property hπR)
    set W_B := Stacks.AlgebraicGeometry.siteObject B S hS hW (snd_sch ≫ B.inclusion.map X.hom) with hWBdef
    obtain ⟨fstB, hfstB⟩ := hmorph (X := W_B) (Y := U') fst_sch (show fst_sch ≫ B.inclusion.map U'.hom =
        B.inclusion.map W_B.hom from hkey)
    obtain ⟨sndB, hsndB⟩ := hmorph (X := W_B) (Y := X) snd_sch (show snd_sch ≫ B.inclusion.map X.hom =
        B.inclusion.map W_B.hom from rfl)
    have hgall1 : gall.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))
        (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X)) = (yonedaEquiv g).1 := by
      show R.map (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X)).op (yonedaEquiv g).1 = _
      simp
    have hwpt : πR.a.app (op W_sch) fst_sch = R.map snd_sch.op (yonedaEquiv g).1 := by
      have h := congrArg yonedaEquiv hpbW.w
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] at h
      rw [h]
      have e := gall.naturality_apply snd_sch.op
        (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))
      change gall.app (op W_sch) snd_sch =
        R.map snd_sch.op (gall.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))
          (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))) at e
      rw [hgall1] at e
      exact e
    have hw_eq : yoneda.map fstB ≫ c0 = yoneda.map sndB ≫ g := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      apply Subtype.ext
      rw [hc0app, hfstB, hg_app, hsndB]
      exact hwpt
    refine ⟨W_B, yoneda.map fstB, sndB, ?_, ?_⟩
    · refine isPullback_of_app hw_eq (fun X' => ?_)
      have hY := hpbW.map ((evaluation _ _).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X'.unop)))
      rw [Limits.Types.isPullback_iff]
      refine ⟨congrArg (fun φ => φ.app X') hw_eq, ?_, ?_⟩
      · rintro h h' ⟨e1, e2⟩
        change h ≫ fstB = h' ≫ fstB at e1
        change h ≫ sndB = h' ≫ sndB at e2
        apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
        refine Limits.Types.ext_of_isPullback hY (x₁ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)
          (y₁ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h') ?_ ?_
        · change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h ≫ fst_sch =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h' ≫ fst_sch
          rw [← hfstB, ← Functor.map_comp, ← Functor.map_comp]
          exact congrArg _ e1
        · change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h ≫ snd_sch =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h' ≫ snd_sch
          rw [← hsndB, ← Functor.map_comp, ← Functor.map_comp]
          exact congrArg _ e2
      · intro v1 v2 e
        have heqF : πR.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X'.unop))
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1) =
            R.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2).op (yonedaEquiv g).1 := by
          have hval := congrArg Subtype.val e
          rwa [hc0app, hg_app] at hval
        have heq : πR.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X'.unop))
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1) =
            gall.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X'.unop))
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2) := heqF
        obtain ⟨l_sch, hl1, hl2⟩ := Limits.Types.exists_of_isPullback hY
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2) heq
        change l_sch ≫ fst_sch = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1 at hl1
        change l_sch ≫ snd_sch = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2 at hl2
        have hl_over : l_sch ≫ B.inclusion.map W_B.hom =
            B.inclusion.map X'.unop.hom := by
          show l_sch ≫ (snd_sch ≫ B.inclusion.map X.hom) = _
          rw [← Category.assoc, hl2]
          have hmap2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2 = B.inclusion.map v2.left := rfl
          rw [hmap2, ← B.inclusion.map_comp, Over.w v2]
        obtain ⟨l_B, hl_B⟩ := hmorph (X := X'.unop) (Y := W_B) l_sch hl_over
        refine ⟨l_B, ?_, ?_⟩
        · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
          show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (l_B ≫ fstB) =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1
          rw [Functor.map_comp, hl_B, hfstB]
          exact hl1
        · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
          show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (l_B ≫ sndB) =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2
          rw [Functor.map_comp, hl_B, hsndB]
          exact hl2
    · show Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map sndB)
      rw [hsndB]
      exact πR.isEtaleAtlas.etale_snd gall
  have presheaf_postcomp : ∀ {F G H : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
      (e : G ≅ H), MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) f →
      MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) (f ≫ e.hom) := by
    intro F G H f e hf
    refine MorphismProperty.relative.of_exists fun T g => ?_
    let X := hf.rep.pullback (g ≫ e.inv)
    let p₁ : yoneda.obj X ⟶ F := hf.rep.fst (g ≫ e.inv)
    let p₂ : X ⟶ T := hf.rep.snd (g ≫ e.inv)
    have hpb : IsPullback p₁ (yoneda.map p₂) f (g ≫ e.inv) := hf.rep.isPullback (g ≫ e.inv)
    refine ⟨X, p₁, p₂, ?_, hf.property_snd (g ≫ e.inv)⟩
    have hcomm : p₁ ≫ f ≫ e.hom = yoneda.map p₂ ≫ g := by
      rw [← Category.assoc, hpb.w, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk p₁ (yoneda.map p₂) hcomm)
      (Limits.PullbackCone.isLimitAux' _ fun s => ?_)
    have hs : s.fst ≫ f = s.snd ≫ g ≫ e.inv := by
      rw [← Category.assoc]
      exact (Iso.eq_comp_inv e).2 (by rw [Category.assoc]; exact s.condition)
    refine ⟨hpb.lift s.fst s.snd hs, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _,
      fun hl₁ hl₂ => hpb.hom_ext (hl₁.trans (hpb.lift_fst _ _ _).symm)
        (hl₂.trans (hpb.lift_snd _ _ _).symm)⟩
  have aux : ∀ (m : R ⟶ yoneda.obj W.left.obj)
      (f : G.arrows.obj ⟶ G.objects.obj)
      (hoverm : m ≫ yoneda.map (B.inclusion.map W.hom) = qR),
      (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
          (x : (spaceRestriction B S hS R qR).toFunctor.obj X),
        ιU.hom.app X ⟨m.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1, by
          rw [mem_spaceRestriction_iff]
          show (yoneda.map (B.inclusion.map W.hom)).app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
              (m.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) =
            B.inclusion.map X.unop.hom
          have h1 : qR.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 =
              B.inclusion.map X.unop.hom := (mem_spaceRestriction_iff B S hS R qR X x.1).1 x.2
          have h2 := congrFun (congrArg (fun α => α.app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) hoverm) x.1
          simpa using h2.trans h1⟩ =
          f.app X (ιR.hom.app X x)) →
      Stacks.AlgebraicGeometry.Space.IsSmooth B S hS f → Smooth (yoneda.preimage (πR.a ≫ m)) := by
    intro m f hoverm hcompm hfm
    set hs_eq : πR.U ⟶ W.left.obj :=
      m.app (op πR.U) (yonedaEquiv πR.a) with hsdef
    have hoverU : hs_eq ≫ B.inclusion.map W.hom = B.inclusion.map U'.hom := by
      have h1 := congrFun (congrArg (fun α => α.app (op πR.U)) hoverm) (yonedaEquiv πR.a)
      rw [NatTrans.comp_app] at h1
      exact h1
    set h : U' ⟶ W := Over.homMk (ObjectProperty.homMk hs_eq) (by
      apply B.inclusion.map_injective
      rw [Functor.map_comp]
      exact hoverU) with hhdef
    have hhmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h = hs_eq := by
      show B.inclusion.map h.left = hs_eq
      have hleft : h.left = ObjectProperty.homMk hs_eq := rfl
      rw [hleft]
      simp
    set aR : yoneda.obj U' ⟶ G.arrows.obj := c0 ≫ ιR.hom with haRdef
    have haR : MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) aR :=
      presheaf_postcomp c0 ιR hc0et
    set bchart : yoneda.obj W ⟶ G.objects.obj := eU.inv ≫ ιU.hom with hbdef
    have hb : MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) bchart := by
      haveI : IsIso bchart := by
        rw [hbdef]
        infer_instance
      haveI : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)).ContainsIdentities :=
        ⟨fun X => by
          show Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 X))
          rw [CategoryTheory.Functor.map_id]
          infer_instance⟩
      exact Stacks.CategoryTheory.MorphismProperty.presheaf_of_isIso _ _
    have hsq : yoneda.map h ≫ bchart = aR ≫ f := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      have hsub : eU.inv.app (op U') h =
          (⟨hs_eq, by
            rw [mem_spaceRestriction_iff]
            exact hoverU⟩ :
            (spaceRestriction B S hS (yoneda.obj W.left.obj)
              (yoneda.map (B.inclusion.map W.hom))).toFunctor.obj (op U')) := by
        apply Subtype.ext
        rw [heUinv, hhmap]
      calc (eU.inv ≫ ιU.hom).app (op U') h
          = ιU.hom.app (op U') ⟨hs_eq, by
              rw [mem_spaceRestriction_iff]
              exact hoverU⟩ := by
            show ιU.hom.app (op U') (eU.inv.app (op U') h) = _
            rw [hsub]
        _ = f.app (op U') (ιR.hom.app (op U') x0) := hcompm (op U') x0
        _ = f.app (op U') (yonedaEquiv aR) := by
            congr 1
            simp [haRdef, hc0def, yonedaEquiv_comp]
    have hpre : yoneda.preimage (πR.a ≫ m) = hs_eq := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage]
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      rfl
    rw [hpre, ← hhmap]
    exact hfm U' W aR bchart h haR hb hsq
  exact ⟨⟨πR, aux s G.source.hom hoverS hcompS hGsm.1⟩,
    ⟨πR, aux t G.target.hom hoverT hcompT hGsm.2⟩⟩

/-- D2 (extension of the presenting groupoid to all schemes, Stacks 04X3 for spaces):
the arrow space of `G` extends to a TauCeti algebraic space `R` on all schemes, with an
étale presentation by a scheme of `B` (by
`def.stack_layer.stacks_bridge.space_restriction_ess_surj`), the object space extends as the
functor of points of the atlas scheme `W`, and source, target and composition extend by
fullness (`def.stack_layer.stacks_bridge.space_restriction_full`), compatibly with their
restrictions to `B`; the extended source and target are smooth (smoothness reflects along
the restriction, by the property bridges for spaces). -/
private theorem exists_extension_groupoid
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A}
    (hGsm : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.IsSmooth B S hS G)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (isoU : G.objects.obj ≅ yoneda.obj W) :
    ∃ (R : SchemePresheaf.{u}) (_ : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
      (qR : R ⟶ yoneda.obj S) (πR : EtalePresentation R),
      B.Contains πR.U ∧
      ∃ (s t : R ⟶ yoneda.obj W.left.obj)
        (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
        (_ : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
          (s.app T) (t.app T) (fun p => c.app T p)))
        (_ : HoldsViaSome @Smooth s) (_ : HoldsViaSome @Smooth t)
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
            G.target.hom.app X (ιR.hom.app X x)),
        ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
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
                exact congrArg _ (Subtype.ext p.property)⟩ := by
  obtain ⟨R, hR, qR, πR, hπR, s, t, hoverS, hoverT, ιU, ιR, ⟨hcompS, hcompT⟩⟩ :=
    exists_extension_source_target B S hS W isoU
  obtain ⟨c, hoverC, hcompC⟩ :=
    exists_extension_comp B S hS W R hR qR πR hπR s t hoverS hoverT ιU ιR hcompS hcompT
  have hpt := pointwise_of_extension_comp B S hS W R hR qR πR hπR s t c hoverS hoverT
    hoverC ιU ιR hcompS hcompT hcompC
  obtain ⟨hsmS, hsmT⟩ := smooth_of_extension_source_target B S hS hGsm W R hR qR πR hπR
    s t hoverS hoverT ιU ιR hcompS hcompT
  exact ⟨R, hR, qR, πR, hπR, s, t, c, hpt, hsmS, hsmT, hoverS, hoverT, hoverC, ιU, ιR,
    hcompS, hcompT, hcompC⟩

/-- The specification of the quotient stack of a groupoid object in presheaves on schemes
and of its atlas map from the scheme of objects: the underlying pseudofunctor is the
stackification of the groupoid prestack, and the atlas map is the canonical map from the
discrete pseudofunctor of the object presheaf, whose components and naturality are the
identity sections. -/
private def bridgeAtlasSpec (S : Scheme.{u}) (Wsch : Scheme.{u})
    (G : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u})
    [G.toPseudofunctor.{u+1}.IsPrestack Scheme.fppfTopology]
    (hGX : G.X = yoneda.obj Wsch) (𝒳 : StackOver S)
    (A0 : (schemeStack Wsch).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor) : Prop :=
  ∃ (e : 𝒳.X.toSchPseudofunctor =
      (TauCeti.Stack.stackification.{u} Scheme.fppfTopology G.toPseudofunctor.{u+1} :
        SchPseudofunctor.{u}))
    (α : (Pseudofunctor.ofPresheaf.{u+1} G.X).StrongTrans G.toPseudofunctor.{u+1}),
    (∀ (b : Scheme.{u}ᵒᵖ) (w : G.X.obj b),
      TauCeti.CategoryTheory.GroupoidObject.Fiber.as
        ((α.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w))) = w) ∧
    (∀ (b : Scheme.{u}ᵒᵖ) {x y} (f : x ⟶ y),
      TauCeti.CategoryTheory.GroupoidObject.Fiber.Hom.arr
        ((α.app ⟨b⟩).toFunctor.map f) = G.e.app b x.down.as) ∧
    (∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : G.X.obj b),
      TauCeti.CategoryTheory.GroupoidObject.Fiber.Hom.arr
        ((α.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk w))) =
          G.e.app b' (G.X.map u w)) ∧
    (congrArg Pseudofunctor.ofPresheaf.{u+1} hGX ▸
      cast (congrArg (fun H : SchPseudofunctor.{u} =>
        (Pseudofunctor.ofPresheaf.{u+1} G.X).StrongTrans H) e.symm)
        (α.vcomp (TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
          G.toPseudofunctor.{u+1})) :
        (Pseudofunctor.ofPresheaf.{u+1} (yoneda.obj Wsch)).StrongTrans
          𝒳.X.toSchPseudofunctor) = A0

private theorem exists_groupoidObject_of_pointwise (Wsch : Scheme.{u})
    (R : SchemePresheaf.{u}) (s t : R ⟶ yoneda.obj Wsch)
    (c : Stacks.Deformation.composableArrows (yoneda.obj Wsch) R s t ⟶ R)
    (hpt : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p))) :
    ∃ (G : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u})
      (hGX : G.X = yoneda.obj Wsch) (hGR : G.R = R),
      (∀ (T : Scheme.{u}ᵒᵖ) (a : R.obj T),
        cast (congrFun (congrArg Functor.obj hGX) T)
          (G.s.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm a)) = s.app T a) ∧
      (∀ (T : Scheme.{u}ᵒᵖ) (a : R.obj T),
        cast (congrFun (congrArg Functor.obj hGX) T)
          (G.t.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm a)) = t.app T a) ∧
      ∀ {T : Scheme.{u}ᵒᵖ} (f g : R.obj T) (h : t.app T f = s.app T g),
        ∃ (h' : G.t.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm f) =
          G.s.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm g)),
          cast (congrFun (congrArg Functor.obj hGR) T)
            (G.c (cast (congrFun (congrArg Functor.obj hGR) T).symm f)
              (cast (congrFun (congrArg Functor.obj hGR) T).symm g) h') =
            c.app T ⟨(g, f), h.symm⟩ := by
  classical
  let P : ∀ T : Scheme.{u}ᵒᵖ, Stacks.Deformation.PointwiseGroupoid (s.app T) (t.app T)
      (fun p => c.app T p) := fun T => Classical.choice (hpt T)
  have hmap_c : ∀ {U V : Scheme.{u}ᵒᵖ} (φ : U ⟶ V) (f g : R.obj U)
      (h : t.app U f = s.app U g),
      R.map φ (c.app U ⟨(g, f), h.symm⟩) =
        c.app V ⟨(R.map φ g, R.map φ f), by
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]⟩ := by
    intro U V φ f g h
    have hn := (NatTrans.naturality_apply c φ ⟨(g, f), h.symm⟩).symm
    exact hn
  have e_nat : ∀ {U V : Scheme.{u}ᵒᵖ} (φ : U ⟶ V) (x : (yoneda.obj Wsch).obj U),
      R.map φ ((P U).identityArrow x) =
        (P V).identityArrow ((yoneda.obj Wsch).map φ x) := by
    intro U V φ x
    set y := (yoneda.obj Wsch).map φ x with hy
    set a := R.map φ ((P U).identityArrow x) with ha
    have hs_a : s.app V a = y := by
      rw [ha, NatTrans.naturality_apply, (P U).source_identityArrow]
    have ht_a : t.app V a = y := by
      rw [ha, NatTrans.naturality_apply, (P U).target_identityArrow]
    have hcomp_aa : c.app V ⟨(a, a), by rw [hs_a, ht_a]⟩ = a := by
      have hU : c.app U ⟨((P U).identityArrow x, (P U).identityArrow x), by
          rw [(P U).source_identityArrow, (P U).target_identityArrow]⟩ =
          (P U).identityArrow x :=
        (P U).comp_identityArrow_fst _ x ((P U).target_identityArrow x) _
      have hr := hmap_c φ ((P U).identityArrow x) ((P U).identityArrow x) (by
        rw [(P U).target_identityArrow, (P U).source_identityArrow])
      rw [hU] at hr
      exact hr.symm
    letI := (P V).groupoid
    have hαα : (P V).homOf a hs_a ht_a ≫ (P V).homOf a hs_a ht_a =
        (P V).homOf a hs_a ht_a := by
      have h := (P V).homOf_comp a a (by rw [hs_a, ht_a]) hs_a ht_a hs_a ht_a
        (by rw [hcomp_aa]; exact hs_a) (by rw [hcomp_aa]; exact ht_a)
      refine h.trans ?_
      exact (P V).homOf_congr hcomp_aa _ _ _ _
    have hα : (P V).homOf a hs_a ht_a = 𝟙 y := by
      have h := congrArg (fun f => f ≫ Groupoid.inv ((P V).homOf a hs_a ht_a)) hαα
      simp only [Category.assoc, Groupoid.comp_inv, Category.comp_id] at h
      exact h
    exact (P V).eq_of_homOf_eq (hα.trans
      ((P V).homOf_identityArrow ((P V).source_identityArrow y)
        ((P V).target_identityArrow y)).symm)
  have i_nat : ∀ {U V : Scheme.{u}ᵒᵖ} (φ : U ⟶ V) (f : R.obj U),
      R.map φ ((P U).inverseArrow f) = (P V).inverseArrow (R.map φ f) := by
    intro U V φ f
    set f' := R.map φ f with hf'
    set a' := R.map φ ((P U).inverseArrow f) with ha'
    have hs_f' : s.app V f' = (yoneda.obj Wsch).map φ (s.app U f) :=
      NatTrans.naturality_apply s φ f
    have ht_f' : t.app V f' = (yoneda.obj Wsch).map φ (t.app U f) :=
      NatTrans.naturality_apply t φ f
    have hs_a' : s.app V a' = t.app V f' := by
      rw [ha', NatTrans.naturality_apply, (P U).source_inverseArrow, ← ht_f']
    have ht_a' : t.app V a' = s.app V f' := by
      rw [ha', NatTrans.naturality_apply, (P U).target_inverseArrow, ← hs_f']
    have hcomp : c.app V ⟨(a', f'), by rw [hs_a']⟩ =
        (P V).identityArrow (s.app V f') := by
      have hU : c.app U ⟨((P U).inverseArrow f, f), (P U).source_inverseArrow f⟩ =
          (P U).identityArrow (s.app U f) :=
        (P U).comp_inverseArrow_fst f _
      have hr := hmap_c φ f ((P U).inverseArrow f) (by
        rw [(P U).source_inverseArrow])
      rw [hU, e_nat φ (s.app U f), ← hs_f'] at hr
      exact hr.symm
    letI := (P V).groupoid
    have huv : (P V).homOf f' rfl rfl ≫ (P V).homOf a' hs_a' ht_a' =
        𝟙 (s.app V f') := by
      have h := (P V).homOf_comp a' f' (by rw [hs_a']) rfl rfl hs_a' ht_a'
        (by rw [hcomp]; exact (P V).source_identityArrow _)
        (by rw [hcomp]; exact (P V).target_identityArrow _)
      refine h.trans ?_
      refine ((P V).homOf_congr hcomp
        (by rw [hcomp]; exact (P V).source_identityArrow _)
        (by rw [hcomp]; exact (P V).target_identityArrow _)
        ((P V).source_identityArrow _) ((P V).target_identityArrow _)).trans ?_
      exact (P V).homOf_identityArrow ((P V).source_identityArrow _)
        ((P V).target_identityArrow _)
    have hv : (P V).homOf a' hs_a' ht_a' =
        Groupoid.inv ((P V).homOf f' rfl rfl) := by
      calc (P V).homOf a' hs_a' ht_a'
          = (Groupoid.inv ((P V).homOf f' rfl rfl) ≫ (P V).homOf f' rfl rfl) ≫
            (P V).homOf a' hs_a' ht_a' := by simp
        _ = Groupoid.inv ((P V).homOf f' rfl rfl) ≫
            ((P V).homOf f' rfl rfl ≫ (P V).homOf a' hs_a' ht_a') :=
          Category.assoc _ _ _
        _ = Groupoid.inv ((P V).homOf f' rfl rfl) := by rw [huv, Category.comp_id]
    exact (P V).eq_of_homOf_eq (hv.trans
      ((P V).homOf_inverseArrow f' rfl rfl ((P V).source_inverseArrow f')
        ((P V).target_inverseArrow f')).symm)
  let eα : yoneda.obj Wsch ⟶ R :=
    { app := fun T => ↾fun x => (P T).identityArrow x
      naturality := by
        intro U V φ
        ext x
        exact (e_nat φ x).symm }
  let iα : R ⟶ R :=
    { app := fun T => ↾fun a => (P T).inverseArrow a
      naturality := by
        intro U V φ
        ext a
        exact (i_nat φ a).symm }
  let G : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u} :=
    { X := yoneda.obj Wsch
      R := R
      s := s
      t := t
      e := eα
      i := iα
      c := fun {T} f g h => c.app T ⟨(g, f), h.symm⟩
      map_c := by
        intro U V φ f g h
        exact hmap_c φ f g h
      s_e := by
        intro T x
        exact (P T).source_identityArrow x
      t_e := by
        intro T x
        exact (P T).target_identityArrow x
      s_c := by
        intro T f g h
        exact (P T).source_comp g f h.symm
      t_c := by
        intro T f g h
        exact (P T).target_comp g f h.symm
      e_c := by
        intro T f
        exact (P T).comp_identityArrow_snd f _ rfl _
      c_e := by
        intro T f
        exact (P T).comp_identityArrow_fst f _ rfl _
      c_assoc := by
        intro T f g k h₁ h₂
        exact ((P T).comp_assoc k g f h₂.symm h₁.symm _ _).symm
      s_i := by
        intro T f
        exact (P T).source_inverseArrow f
      t_i := by
        intro T f
        exact (P T).target_inverseArrow f
      c_i := by
        intro T f
        exact (P T).comp_inverseArrow_fst f _
      i_c := by
        intro T f
        exact (P T).comp_inverseArrow_snd f _ }
  refine ⟨G, rfl, rfl, ?_, ?_, ?_⟩
  · intro T a
    rfl
  · intro T a
    rfl
  · intro T f g h
    exact ⟨h, rfl⟩

open CategoryTheory.Pseudofunctor.StrongTrans in
attribute [local instance] CategoryTheory.uliftCategory in
private theorem exists_stackOver_atlasMap_of_groupoidObject
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (R : SchemePresheaf.{u})
    (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (qR : R ⟶ yoneda.obj S)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (hoverS : s ≫ yoneda.map (B.inclusion.map W.hom) = qR)
    (hoverT : t ≫ yoneda.map (B.inclusion.map W.hom) = qR)
    (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
    (hpt : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p)))
    (G : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u})
    (hGX : G.X = yoneda.obj W.left.obj) (hGR : G.R = R)
    (hGs : ∀ (T : Scheme.{u}ᵒᵖ) (a : R.obj T),
      cast (congrFun (congrArg Functor.obj hGX) T)
        (G.s.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm a)) = s.app T a)
    (hGt : ∀ (T : Scheme.{u}ᵒᵖ) (a : R.obj T),
      cast (congrFun (congrArg Functor.obj hGX) T)
        (G.t.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm a)) = t.app T a)
    (hGc : ∀ {T : Scheme.{u}ᵒᵖ} (f g : R.obj T) (h : t.app T f = s.app T g),
      ∃ (h' : G.t.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm f) =
        G.s.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm g)),
        cast (congrFun (congrArg Functor.obj hGR) T)
          (G.c (cast (congrFun (congrArg Functor.obj hGR) T).symm f)
            (cast (congrFun (congrArg Functor.obj hGR) T).symm g) h') =
          c.app T ⟨(g, f), h.symm⟩)
    [G.toPseudofunctor.{u+1}.IsPrestack Scheme.fppfTopology] :
    ∃ (𝒳 : StackOver S)
      (A0 : (schemeStack W.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor),
      bridgeAtlasSpec S W.left.obj G hGX 𝒳 A0 ∧
        𝒳.str ((A0.app ⟨op W.left.obj⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.left.obj ⟶ W.left.obj)) from
            ⟨⟨𝟙 W.left.obj⟩⟩)) = B.inclusion.map W.hom := by
  cases G with
  | mk X R' s' t' e' i' c' mc se te sc tc ec ce ca si ti ci ic =>
    have hX : X = yoneda.obj W.left.obj := hGX
    subst hX
    have hR2 : R' = R := hGR
    subst hR2
    simp only [cast_eq] at hGs hGt
    set G : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u} :=
      ⟨yoneda.obj W.left.obj, R', s', t', e', i', c', mc, se, te, sc, tc, ec, ce, ca, si, ti, ci, ic⟩
    set h : W.left.obj ⟶ S := B.inclusion.map W.hom with hh
    have hst : ∀ (b : Scheme.{u}ᵒᵖ) (a : G.R.obj b),
        (G.s.app b a : unop b ⟶ W.left.obj) ≫ h = (G.t.app b a : unop b ⟶ W.left.obj) ≫ h := by
      intro b a
      have h1 := congrFun (congrArg (fun α => (α.app b : _ → _)) hoverS) a
      have h2 := congrFun (congrArg (fun α => (α.app b : _ → _)) hoverT) a
      have h3 : G.s.app b a = s.app b a := hGs b a
      have h4 : G.t.app b a = t.app b a := hGt b a
      rw [h3, h4]
      exact h1.trans h2.symm
    let F := G.toPseudofunctor.{u+1}
    let θapp : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
        F.obj b ⟶ (schemeStack S).toSchPseudofunctor.obj b := fun b =>
      Functor.toCatHom
        { obj := fun x => (Pseudofunctor.ofPresheaf.objEquiv.{u+1} (P := yoneda.obj S) b.as).symm
            ((x.as : unop b.as ⟶ W.left.obj) ≫ h)
          map := fun {x y} f => Pseudofunctor.ofPresheaf.homMk (by
            have hf1 : (G.s.app b.as f.arr : unop b.as ⟶ W.left.obj) = x.as := f.s_arr
            have hf2 : (G.t.app b.as f.arr : unop b.as ⟶ W.left.obj) = y.as := f.t_arr
            simp only [Equiv.apply_symm_apply]
            rw [← hf1, ← hf2]
            exact hst b.as f.arr)
          map_id := fun _ => Subsingleton.elim _ _
          map_comp := fun _ _ => Subsingleton.elim _ _ }
    have hsub : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x y : (schemeStack S).toSchPseudofunctor.obj b), Subsingleton (x ⟶ y) := by
      intro b x y
      show Subsingleton (@Quiver.Hom (ULift.{u+1} (Discrete ((yoneda.obj S).obj b.as))) _ x y)
      infer_instance
    let θ : F.StrongTrans (schemeStack S).toSchPseudofunctor :=
      { app := θapp
        naturality := fun {a b} g => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => Pseudofunctor.ofPresheaf.isoMk (by
            refine Eq.trans ?_ (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
              (P := yoneda.obj S) g ((θapp a).toFunctor.obj x)).symm
            change Pseudofunctor.ofPresheaf.objEquiv b.as
                ((Pseudofunctor.ofPresheaf.objEquiv.{u+1} (P := yoneda.obj S) b.as).symm
                  ((((F.map g).toFunctor.obj x).as : unop b.as ⟶ W.left.obj) ≫ h)) =
              (yoneda.obj S).map g.as (Pseudofunctor.ofPresheaf.objEquiv a.as
                ((Pseudofunctor.ofPresheaf.objEquiv.{u+1} (P := yoneda.obj S) a.as).symm
                  ((x.as : unop a.as ⟶ W.left.obj) ≫ h)))
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_obj_as]
            exact Category.assoc _ _ _))
          (fun _ => (hsub _ _ _).elim _ _))
        naturality_naturality := fun _ => by ext; exact (hsub _ _ _).elim _ _
        naturality_id := fun _ => by ext; exact (hsub _ _ _).elim _ _
        naturality_comp := fun _ _ => by ext; exact (hsub _ _ _).elim _ _ }
    have hstack : (TauCeti.Stack.stackification.{u} Scheme.fppfTopology F).IsStack
        Scheme.fppfTopology := by
      apply TauCeti.Stack.isStack_stackification
      intro U T hT
      have : Precoverage.Small.{u} Scheme.fppfPrecoverage :=
        inferInstanceAs (Precoverage.Small.{u} (Scheme.precoverage _))
      exact Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hT
    let X0 : StackInGroupoids.{u} :=
      { toSchPseudofunctor := TauCeti.Stack.stackification.{u} Scheme.fppfTopology F
        isGroupoid := fun T => by infer_instance
        isStack := hstack }
    let unit := TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology F
    let P := CategoryTheory.Bicategory.precomp (schemeStack S).toSchPseudofunctor unit
    let β := P.objPreimage θ
    have iβ : P.obj β ≅ θ := P.objObjPreimageIso θ
    let x0 : F.obj (.mk (op W.left.obj)) := ⟨𝟙 W.left.obj⟩
    let α : (Pseudofunctor.ofPresheaf.{u + 1} G.X).StrongTrans F :=
      (Pseudofunctor.yonedaPullback.{u + 1} F W.left.obj).obj x0
    have hobj : ∀ (b : Scheme.{u}ᵒᵖ) (w : G.X.obj b),
        ((α.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w))).as = w := by
      intro b w
      change ((F.map (Pseudofunctor.ofPresheaf.objEquiv.{u+1} (P := yoneda.obj W.left.obj) b
          (ULift.up (Discrete.mk w))).op.toLoc).toFunctor.obj x0).as = w
      rw [TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_obj_as]
      exact Category.comp_id (w : unop b ⟶ W.left.obj)
    refine ⟨⟨X0, β⟩, α.vcomp unit, ⟨rfl, α, hobj, ?_, ?_, rfl⟩, ?_⟩
    · intro b x y f
      have hxy : x = y := ULift.ext (Discrete.ext (Discrete.eq_of_hom f))
      subst hxy
      have hf : f = 𝟙 x := Subsingleton.elim _ _
      rw [hf, CategoryTheory.Functor.map_id]
      exact (TauCeti.CategoryTheory.GroupoidObject.Fiber.id_arr _).trans
        (congrArg (G.e.app b) (hobj b x.down.as))
    · intro b b' v w
      change (((F.mapComp' (Pseudofunctor.ofPresheaf.objEquiv.{u+1} (P := yoneda.obj W.left.obj) b
          (ULift.up (Discrete.mk w))).op.toLoc v.toLoc _
          (Pseudofunctor.toLoc_op_ofPresheaf_objEquiv_comp W.left.obj
            (ULift.up (Discrete.mk w)) v.toLoc)).hom.toNatTrans.app x0).arr) = _
      rw [TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_mapComp', eqToIso.hom]
      refine Eq.trans (congrArg TauCeti.CategoryTheory.GroupoidObject.Fiber.Hom.arr
        (Cat.eqToHom_app _ _ _ _)) ?_
      refine Eq.trans (TauCeti.CategoryTheory.GroupoidObject.Fiber.eqToHom_arr _) ?_
      exact congrArg (G.e.app b')
        (hobj b' ((yoneda.obj W.left.obj).map v ((w : unop b ⟶ W.left.obj))))
    · have k := Pseudofunctor.ofPresheaf.eq_of_hom
        ((iβ.hom.as.app ⟨op W.left.obj⟩).toNatTrans.app ((α.app ⟨op W.left.obj⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 W.left.obj)))))
      refine k.trans ?_
      change Pseudofunctor.ofPresheaf.objEquiv (op W.left.obj)
          ((Pseudofunctor.ofPresheaf.objEquiv.{u+1} (P := yoneda.obj S) (op W.left.obj)).symm
            ((((α.app ⟨op W.left.obj⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 W.left.obj)))).as : W.left.obj ⟶ W.left.obj) ≫ h)) = h
      rw [Equiv.apply_symm_apply, hobj (op W.left.obj) (𝟙 W.left.obj)]
      exact Category.id_comp h

private theorem atlasMap_isLocallyEssSurj_of_groupoidObject
    (S : Scheme.{u}) (Wsch : Scheme.{u})
    (G : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u})
    (hGX : G.X = yoneda.obj Wsch)
    [G.toPseudofunctor.{u+1}.IsPrestack Scheme.fppfTopology]
    (𝒳 : StackOver S)
    (A0 : (schemeStack Wsch).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hspec : bridgeAtlasSpec S Wsch G hGX 𝒳 A0) :
    A0.IsLocallyEssSurj Scheme.fppfTopology := by
  obtain ⟨e, α, hobj, -, -, hA⟩ := hspec
  have hαess : ∀ U : Scheme.{u}, ((α.app ⟨op U⟩).toFunctor).EssSurj := by
    intro U
    refine ⟨fun y => ⟨ULift.up (Discrete.mk y.as),
      ⟨eqToIso (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (hobj (op U) y.as))⟩⟩⟩
  haveI : α.IsLocallyEssSurj Scheme.fppfTopology :=
    α.isLocallyEssSurj_of_essSurj hαess
  have hcomp : (α.vcomp (TauCeti.Stack.toStackification.{u, u, u + 1}
      Scheme.fppfTopology G.toPseudofunctor.{u+1})).IsLocallyEssSurj
      Scheme.fppfTopology :=
    CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_comp α
      (TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
        G.toPseudofunctor.{u+1})
  have htrans : ∀ {Y : SchPseudofunctor.{u}}
      (e' : Y = TauCeti.Stack.stackification.{u} Scheme.fppfTopology
        G.toPseudofunctor.{u+1})
      {X0 : SchemePresheaf.{u}} (hX : X0 = yoneda.obj Wsch)
      (η : (Pseudofunctor.ofPresheaf.{u+1} X0).StrongTrans G.toPseudofunctor.{u+1})
      (η' : (Pseudofunctor.ofPresheaf.{u+1} (yoneda.obj Wsch)).StrongTrans Y),
      η' = (congrArg Pseudofunctor.ofPresheaf.{u+1} hX ▸
        cast (congrArg (fun H : SchPseudofunctor.{u} =>
          (Pseudofunctor.ofPresheaf.{u+1} X0).StrongTrans H) e'.symm)
          (η.vcomp (TauCeti.Stack.toStackification.{u, u, u + 1}
            Scheme.fppfTopology G.toPseudofunctor.{u+1}))) →
      (η'.IsLocallyEssSurj Scheme.fppfTopology
        ↔ (η.vcomp (TauCeti.Stack.toStackification.{u, u, u + 1}
            Scheme.fppfTopology G.toPseudofunctor.{u+1})).IsLocallyEssSurj
            Scheme.fppfTopology) := by
    intro Y e' X0 hX η η' hη'
    subst e'
    subst hX
    subst hη'
    exact Iff.rfl
  rw [← hA]
  exact (htrans e hGX α _ rfl).mpr hcomp

/-- The chosen-object functor from the discrete iso-class presheaf of the fibres of
`h_S ×_𝒳 h_T` to those fibres is an equivalence at every scheme, compatible with
restriction: the functor data needed for a `SpaceRep` of the 2-fibre product. -/
private theorem exists_equiv_coproductFibreIsoPresheaf
    {S T : Scheme.{u}} {𝒳 : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans 𝒳.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.toSchPseudofunctor) :
    ∃ E : ∀ b : Scheme.{u}ᵒᵖ,
        (Pseudofunctor.ofPresheaf.{u + 1} (coproductFibreIsoPresheaf a t)).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor,
      (∀ b, (E b).IsEquivalence) ∧
      (∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        Nonempty (((Pseudofunctor.ofPresheaf.{u + 1} (coproductFibreIsoPresheaf a t)).map
            u.toLoc).toFunctor ⋙ E b' ≅
          E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u)) ∧
      ∀ (b : Scheme.{u}ᵒᵖ) (x : (coproductFibreIsoPresheaf a t).obj b),
        (E b).obj (ULift.up (Discrete.mk x)) = coproductFibreObjOfIsoClass a t x := by
  classical
  let E : ∀ b : Scheme.{u}ᵒᵖ,
      (Pseudofunctor.ofPresheaf.{u + 1} (coproductFibreIsoPresheaf a t)).obj ⟨b⟩ ⥤
        Limits.CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun b => {
      obj := fun x => coproductFibreObjOfIsoClass a t x.down.as
      map := fun {x y} f =>
        eqToHom (congrArg (coproductFibreObjOfIsoClass a t) (Discrete.eq_of_hom f))
      map_id := fun x => by
        haveI := coproductFibrePullback_subsingleton_hom
          (coproductFibreObjOfIsoClass a t x.down.as)
          (coproductFibreObjOfIsoClass a t x.down.as)
        exact Subsingleton.elim _ _
      map_comp := fun {x y z} f g => by
        haveI := coproductFibrePullback_subsingleton_hom
          (coproductFibreObjOfIsoClass a t x.down.as)
          (coproductFibreObjOfIsoClass a t z.down.as)
        exact Subsingleton.elim _ _ }
  refine ⟨E, fun b => ?_, ?_, fun b x => rfl⟩
  · refine ⟨⟨fun _ => Subsingleton.elim _ _⟩, ⟨fun ψ => ?_⟩, ⟨fun c => ?_⟩⟩
    · haveI : IsIso ψ := coproductFibrePullback_nonemptyIso_of_hom ψ
      rename_i X Y
      have hxy : X.down.as = Y.down.as := by
        rw [← isoClass_coproductFibreObjOfIsoClass a t X.down.as,
          ← isoClass_coproductFibreObjOfIsoClass a t Y.down.as]
        refine (isoClass_eq_iff _ _ _).mpr ⟨?_⟩
        exact asIso ψ
      haveI : Subsingleton ((E b).obj X ⟶ (E b).obj Y) :=
        coproductFibrePullback_subsingleton_hom _ _
      refine ⟨eqToHom ?_, Subsingleton.elim _ _⟩
      cases X; cases Y
      exact congrArg (fun z : (coproductFibreIsoPresheaf a t).obj b =>
        ULift.up (Discrete.mk z)) hxy
    · refine ⟨ULift.up (Discrete.mk (isoClass
        (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
        (fun b => twoFibreProductMapId a t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl) c)), ?_⟩
      exact (isoClass_eq_iff _ _ _).mp
        (isoClass_coproductFibreObjOfIsoClass a t _)
  · intro b b' u
    have hIso : ∀ (x : (Pseudofunctor.ofPresheaf.{u + 1}
        (coproductFibreIsoPresheaf a t)).obj ⟨b⟩),
        Nonempty ((((Pseudofunctor.ofPresheaf.{u + 1}
            (coproductFibreIsoPresheaf a t)).map u.toLoc).toFunctor ⋙
          E b').obj x ≅ ((E b ⋙
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u).obj x)) := by
      intro x
      have heq : isoClass
              (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
              (fun b => twoFibreProductMapId a t b)
              (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl)
            (coproductFibreObjOfIsoClass a t
              ((coproductFibreIsoPresheaf a t).map u x.down.as)) =
          isoClass
              (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
              (fun b => twoFibreProductMapId a t b)
              (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl)
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u).obj
              (coproductFibreObjOfIsoClass a t x.down.as)) := by
        rw [isoClass_coproductFibreObjOfIsoClass]
        conv_lhs => rw [← isoClass_coproductFibreObjOfIsoClass a t x.down.as]
        exact map_coproductFibreObjOfIsoClass a t u x.down.as
      obtain ⟨e⟩ := (isoClass_eq_iff _ _ _).mp heq
      exact ⟨e⟩
    refine ⟨NatIso.ofComponents (fun x => Classical.choice (hIso x)) ?_⟩
    intro X Y f
    haveI : Subsingleton ((((Pseudofunctor.ofPresheaf.{u + 1}
        (coproductFibreIsoPresheaf a t)).map u.toLoc).toFunctor ⋙ E b').obj X ⟶
        ((E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u).obj Y)) :=
      coproductFibrePullback_subsingleton_hom _ _
    exact Subsingleton.elim _ _

private theorem exists_spaceRep_atlasMap_of_groupoidObject
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (R : SchemePresheaf.{u})
    (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (πR : EtalePresentation R)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
    (hpt : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p)))
    (G : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u})
    (hGX : G.X = yoneda.obj W.left.obj) (hGR : G.R = R)
    (hGs : ∀ (T : Scheme.{u}ᵒᵖ) (a : R.obj T),
      cast (congrFun (congrArg Functor.obj hGX) T)
        (G.s.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm a)) = s.app T a)
    (hGt : ∀ (T : Scheme.{u}ᵒᵖ) (a : R.obj T),
      cast (congrFun (congrArg Functor.obj hGX) T)
        (G.t.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm a)) = t.app T a)
    (hGc : ∀ {T : Scheme.{u}ᵒᵖ} (f g : R.obj T) (h : t.app T f = s.app T g),
      ∃ (h' : G.t.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm f) =
        G.s.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm g)),
        cast (congrFun (congrArg Functor.obj hGR) T)
          (G.c (cast (congrFun (congrArg Functor.obj hGR) T).symm f)
            (cast (congrFun (congrArg Functor.obj hGR) T).symm g) h') =
          c.app T ⟨(g, f), h.symm⟩)
    [G.toPseudofunctor.{u+1}.IsPrestack Scheme.fppfTopology]
    (𝒳 : StackOver S)
    (A0 : (schemeStack W.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hspec : bridgeAtlasSpec S W.left.obj G hGX 𝒳 A0) :
    ∃ (Rrep : SpaceRep A0 A0) (eR : Rrep.space ≅ R) (π : EtalePresentation Rrep.space)
      (hcompat : (∀ (b : Scheme.{u}ᵒᵖ) (r : R.obj b),
        ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b r)))).fst =
          ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b (s.app b r))) ∧
        ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b r)))).snd =
          ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b (t.app b r)))))
      (hcompcompat : (∀ (b : Scheme.{u}ᵒᵖ)
        (p : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t).obj b),
        ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b (c.app b p))))).iso.hom =
          eqToHom (congrArg (fun z => (A0.app ⟨b⟩).toFunctor.obj z) ((hcompat b (c.app b p)).1.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) ((Classical.choice (hpt b)).source_comp p.val.1 p.val.2 p.property)).trans (hcompat b p.val.2).1.symm))) ≫
            ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b p.val.2)))).iso.hom ≫
            eqToHom (congrArg (fun z => (A0.app ⟨b⟩).toFunctor.obj z) ((hcompat b p.val.2).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) (p.property.symm)).trans (hcompat b p.val.1).1.symm))) ≫
            ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b p.val.1)))).iso.hom ≫
            eqToHom (congrArg (fun z => (A0.app ⟨b⟩).toFunctor.obj z) ((hcompat b p.val.1).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) (((Classical.choice (hpt b)).target_comp p.val.1 p.val.2 p.property).symm)).trans (hcompat b (c.app b p)).2.symm))))),
      π.U = πR.U := by
  cases G with
  | mk X R' s' t' e' i' c' mc se te sc tc ec ce ca si ti ci ic =>
    have hX : X = yoneda.obj W.left.obj := hGX
    subst hX
    have hR2 : R' = R := hGR
    subst hR2
    simp only [cast_eq] at hGs hGt
    set G : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u} :=
      ⟨yoneda.obj W.left.obj, R', s', t', e', i', c', mc, se, te, sc, tc, ec, ce, ca, si, ti, ci, ic⟩
    obtain ⟨e, α, hobj, -, hnat, hA⟩ := hspec
    have core : ∀ {Y : SchPseudofunctor.{u}}
        (eY : Y = TauCeti.Stack.stackification.{u} Scheme.fppfTopology
          G.toPseudofunctor.{u+1})
        {X0 : SchemePresheaf.{u}} (hX0 : X0 = yoneda.obj W.left.obj)
        (η : (Pseudofunctor.ofPresheaf.{u+1} X0).StrongTrans G.toPseudofunctor.{u+1})
        (η' : (Pseudofunctor.ofPresheaf.{u+1} (yoneda.obj W.left.obj)).StrongTrans Y),
        η' = (congrArg Pseudofunctor.ofPresheaf.{u+1} hX0 ▸
          cast (congrArg (fun H : SchPseudofunctor.{u} =>
            (Pseudofunctor.ofPresheaf.{u+1} X0).StrongTrans H) eY.symm)
            (η.vcomp (TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
              G.toPseudofunctor.{u+1}))) →
        (∀ (b : Scheme.{u}ᵒᵖ) (w : X0.obj b),
          TauCeti.CategoryTheory.GroupoidObject.Fiber.as
            ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w))) =
          cast (congrFun (congrArg Functor.obj hX0) b) w) →
        (∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : X0.obj b),
          TauCeti.CategoryTheory.GroupoidObject.Fiber.Hom.arr
            ((η.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk w))) =
          G.e.app b' (G.X.map u
            (cast (congrFun (congrArg Functor.obj hX0) b) w))) →
        ∃ (Rrep : SpaceRep η' η') (eR : Rrep.space ≅ R') (π : EtalePresentation Rrep.space)
          (hcompat : (∀ (b : Scheme.{u}ᵒᵖ) (r : R'.obj b),
            ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b r)))).fst =
              ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b (s.app b r))) ∧
            ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b r)))).snd =
              ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b (t.app b r)))))
          (hcompcompat : (∀ (b : Scheme.{u}ᵒᵖ)
            (p : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R' s t).obj b),
            ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b (c.app b p))))).iso.hom =
              eqToHom (congrArg (fun z => (η'.app ⟨b⟩).toFunctor.obj z) ((hcompat b (c.app b p)).1.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) ((Classical.choice (hpt b)).source_comp p.val.1 p.val.2 p.property)).trans (hcompat b p.val.2).1.symm))) ≫
                ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b p.val.2)))).iso.hom ≫
                eqToHom (congrArg (fun z => (η'.app ⟨b⟩).toFunctor.obj z) ((hcompat b p.val.2).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) (p.property.symm)).trans (hcompat b p.val.1).1.symm))) ≫
                ((Rrep.equiv b).obj (ULift.up (Discrete.mk (eR.inv.app b p.val.1)))).iso.hom ≫
                eqToHom (congrArg (fun z => (η'.app ⟨b⟩).toFunctor.obj z) ((hcompat b p.val.1).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) (((Classical.choice (hpt b)).target_comp p.val.1 p.val.2 p.property).symm)).trans (hcompat b (c.app b p)).2.symm))))),
          π.U = πR.U := by
      intro Y eY X0 hX0 η η' hη' hobjη hnatη
      subst eY
      subst hX0
      subst hη'
      have hobjη' : ∀ (b : Scheme.{u}ᵒᵖ) (w : (yoneda.obj W.left.obj).obj b),
          TauCeti.CategoryTheory.GroupoidObject.Fiber.as
            ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w))) = w := hobjη
      have hnatη' : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
          (w : (yoneda.obj W.left.obj).obj b),
          TauCeti.CategoryTheory.GroupoidObject.Fiber.Hom.arr
            ((η.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk w))) =
          G.e.app b' (G.X.map u w) := hnatη
      let ψOf : ∀ (b : Scheme.{u}ᵒᵖ) {x y : (yoneda.obj W.left.obj).obj b} (r : R'.obj b)
          (hx : s.app b r = x) (hy : t.app b r = y),
          ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ⟶
            ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk y))) :=
        fun b {x y} r hx hy => ⟨r, by
          rw [hobjη' b x]; exact (hGs b r).trans hx, by
          rw [hobjη' b y]; exact (hGt b r).trans hy⟩
      have hψarr : ∀ (b : Scheme.{u}ᵒᵖ) {x y : (yoneda.obj W.left.obj).obj b} (r : R'.obj b)
          (hx : s.app b r = x) (hy : t.app b r = y), (ψOf b r hx hy).arr = r :=
        fun b {x y} r hx hy => rfl
      let ψOfInv : ∀ (b : Scheme.{u}ᵒᵖ) {x y : (yoneda.obj W.left.obj).obj b} (r : R'.obj b)
          (hx : t.app b r = x) (hy : s.app b r = y),
          ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ⟶
            ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk y))) :=
        fun b {x y} r hx hy => ⟨G.i.app b r, by
          rw [hobjη' b x]; exact (G.s_i r).trans ((hGt b r).trans hx), by
          rw [hobjη' b y]; exact (G.t_i r).trans ((hGs b r).trans hy)⟩
      have hψinvArr : ∀ (b : Scheme.{u}ᵒᵖ) {x y : (yoneda.obj W.left.obj).obj b} (r : R'.obj b)
          (hx : t.app b r = x) (hy : s.app b r = y), (ψOfInv b r hx hy).arr = G.i.app b r :=
        fun b {x y} r hx hy => rfl
      let unitη := TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
        G.toPseudofunctor.{u+1}
      let isoR : ∀ (b : Scheme.{u}ᵒᵖ) (r : R'.obj b),
          ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (s.app b r))) ≅
            ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r))) :=
        fun b r => ⟨((unitη.app ⟨b⟩).toFunctor).map (ψOf b r rfl rfl),
          ((unitη.app ⟨b⟩).toFunctor).map (ψOfInv b r rfl rfl),
          by
            have h1 : (ψOf b r rfl rfl) ≫ (ψOfInv b r rfl rfl) = 𝟙 _ := by
              apply TauCeti.CategoryTheory.GroupoidObject.Fiber.hom_ext
              have e1 : ((ψOf b r rfl rfl) ≫ (ψOfInv b r rfl rfl)).arr =
                  G.c r (G.i.app b r)
                    ((ψOf b r rfl rfl).t_arr.trans (ψOfInv b r rfl rfl).s_arr.symm) := rfl
              have e2 : (𝟙 ((η.app ⟨b⟩).toFunctor.obj
                    (ULift.up (Discrete.mk (s.app b r))))).arr =
                  G.e.app b (((η.app ⟨b⟩).toFunctor.obj
                    (ULift.up (Discrete.mk (s.app b r)))).as) := rfl
              rw [e1, e2, hobjη' b (s.app b r)]
              exact (G.c_i r).trans (congrArg (G.e.app b) (hGs b r))
            calc ((unitη.app ⟨b⟩).toFunctor).map (ψOf b r rfl rfl) ≫
                  ((unitη.app ⟨b⟩).toFunctor).map (ψOfInv b r rfl rfl)
                = ((unitη.app ⟨b⟩).toFunctor).map
                    ((ψOf b r rfl rfl) ≫ (ψOfInv b r rfl rfl)) :=
                  (Functor.map_comp _ _ _).symm
              _ = 𝟙 _ := by rw [h1, CategoryTheory.Functor.map_id],
          by
            have h1 : (ψOfInv b r rfl rfl) ≫ (ψOf b r rfl rfl) = 𝟙 _ := by
              apply TauCeti.CategoryTheory.GroupoidObject.Fiber.hom_ext
              have e1 : ((ψOfInv b r rfl rfl) ≫ (ψOf b r rfl rfl)).arr =
                  G.c (G.i.app b r) r
                    ((ψOfInv b r rfl rfl).t_arr.trans (ψOf b r rfl rfl).s_arr.symm) := rfl
              have e2 : (𝟙 ((η.app ⟨b⟩).toFunctor.obj
                    (ULift.up (Discrete.mk (t.app b r))))).arr =
                  G.e.app b (((η.app ⟨b⟩).toFunctor.obj
                    (ULift.up (Discrete.mk (t.app b r)))).as) := rfl
              rw [e1, e2, hobjη' b (t.app b r)]
              exact (G.i_c r).trans (congrArg (G.e.app b) (hGt b r))
            calc ((unitη.app ⟨b⟩).toFunctor).map (ψOfInv b r rfl rfl) ≫
                  ((unitη.app ⟨b⟩).toFunctor).map (ψOf b r rfl rfl)
                = ((unitη.app ⟨b⟩).toFunctor).map
                    ((ψOfInv b r rfl rfl) ≫ (ψOf b r rfl rfl)) :=
                  (Functor.map_comp _ _ _).symm
              _ = 𝟙 _ := by rw [h1, CategoryTheory.Functor.map_id]⟩
      have hisoR : ∀ (b : Scheme.{u}ᵒᵖ) (r : R'.obj b), (isoR b r).hom =
          ((unitη).app ⟨b⟩).toFunctor.map (ψOf b r rfl rfl) :=
        fun b r => rfl
      have hsubE : ∀ (b : Scheme.{u}ᵒᵖ)
          (c d : Limits.CategoricalPullback ((η.vcomp unitη).app ⟨b⟩).toFunctor
            ((η.vcomp unitη).app ⟨b⟩).toFunctor),
          Subsingleton (c ⟶ d) := by
        intro b c d
        haveI : Subsingleton (c.fst ⟶ d.fst) :=
          inferInstanceAs (Subsingleton
            ((show ULift.{u + 1} (Discrete ((yoneda.obj W.left.obj).obj b)) from c.fst).down ⟶
              (show ULift.{u + 1} (Discrete ((yoneda.obj W.left.obj).obj b)) from d.fst).down))
        haveI : Subsingleton (c.snd ⟶ d.snd) :=
          inferInstanceAs (Subsingleton
            ((show ULift.{u + 1} (Discrete ((yoneda.obj W.left.obj).obj b)) from c.snd).down ⟶
              (show ULift.{u + 1} (Discrete ((yoneda.obj W.left.obj).obj b)) from d.snd).down))
        exact ⟨fun p q => Limits.CategoricalPullback.hom_ext (Subsingleton.elim _ _)
          (Subsingleton.elim _ _)⟩
      let E : ∀ b : Scheme.{u}ᵒᵖ,
          (Pseudofunctor.ofPresheaf.{u + 1} R').obj ⟨b⟩ ⥤
            Limits.CategoricalPullback ((η.vcomp unitη).app ⟨b⟩).toFunctor
              ((η.vcomp unitη).app ⟨b⟩).toFunctor :=
        fun b => {
          obj := fun x => ⟨ULift.up (Discrete.mk (s.app b x.down.as)),
            ULift.up (Discrete.mk (t.app b x.down.as)), isoR b x.down.as⟩
          map := fun {x y} f =>
            eqToHom (congrArg (fun z : R'.obj b =>
              (⟨ULift.up (Discrete.mk (s.app b z)), ULift.up (Discrete.mk (t.app b z)),
                isoR b z⟩ : Limits.CategoricalPullback ((η.vcomp unitη).app ⟨b⟩).toFunctor
                  ((η.vcomp unitη).app ⟨b⟩).toFunctor)) (Discrete.eq_of_hom f))
          map_id := fun x => by
            haveI := hsubE b
              (⟨ULift.up (Discrete.mk (s.app b x.down.as)),
                ULift.up (Discrete.mk (t.app b x.down.as)), isoR b x.down.as⟩ :
                Limits.CategoricalPullback ((η.vcomp unitη).app ⟨b⟩).toFunctor
                  ((η.vcomp unitη).app ⟨b⟩).toFunctor)
              (⟨ULift.up (Discrete.mk (s.app b x.down.as)),
                ULift.up (Discrete.mk (t.app b x.down.as)), isoR b x.down.as⟩ :
                Limits.CategoricalPullback ((η.vcomp unitη).app ⟨b⟩).toFunctor
                  ((η.vcomp unitη).app ⟨b⟩).toFunctor)
            exact Subsingleton.elim _ _
          map_comp := fun {x y z} f g => by
            haveI := hsubE b
              (⟨ULift.up (Discrete.mk (s.app b x.down.as)),
                ULift.up (Discrete.mk (t.app b x.down.as)), isoR b x.down.as⟩ :
                Limits.CategoricalPullback ((η.vcomp unitη).app ⟨b⟩).toFunctor
                  ((η.vcomp unitη).app ⟨b⟩).toFunctor)
              (⟨ULift.up (Discrete.mk (s.app b z.down.as)),
                ULift.up (Discrete.mk (t.app b z.down.as)), isoR b z.down.as⟩ :
                Limits.CategoricalPullback ((η.vcomp unitη).app ⟨b⟩).toFunctor
                  ((η.vcomp unitη).app ⟨b⟩).toFunctor)
            exact Subsingleton.elim _ _ }
      have hEobj : ∀ (b : Scheme.{u}ᵒᵖ) (x : (Pseudofunctor.ofPresheaf.{u + 1} R').obj ⟨b⟩),
          (E b).obj x = ⟨ULift.up (Discrete.mk (s.app b x.down.as)),
            ULift.up (Discrete.mk (t.app b x.down.as)), isoR b x.down.as⟩ :=
        fun b x => rfl
      have hisoE : ∀ (b : Scheme.{u}ᵒᵖ) (r : R'.obj b),
          ((E b).obj (ULift.up (Discrete.mk r))).iso.hom =
            ((unitη.app ⟨b⟩).toFunctor).map (ψOf b r rfl rfl) :=
        fun b r => hisoR b r
      have hEequiv : ∀ b : Scheme.{u}ᵒᵖ, (E b).IsEquivalence := by
        intro b
        have step1 : ∀ {a1 a2 a3 : ((G.toPseudofunctor.{u+1}).obj ⟨b⟩)} (φ : a1 ⟶ a2)
            (ψ : a2 ⟶ a3), (φ ≫ ψ).arr =
            G.c φ.arr ψ.arr (φ.t_arr.trans ψ.s_arr.symm) :=
          fun φ ψ => rfl
        have stepE : ∀ {a1 a2 : ((G.toPseudofunctor.{u+1}).obj ⟨b⟩)} (h : a1 = a2),
            (eqToHom h).arr = G.e.app b a1.as := by
          intro a1 a2 h
          cases h
          rfl
        have heq : ∀ {a a' : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.left.obj)).obj ⟨b⟩}
            (h : a = a'),
            eqToHom (congrArg (fun z => ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj z) h) =
              ((unitη.app ⟨b⟩).toFunctor).map
                (eqToHom (congrArg (fun z => (η.app ⟨b⟩).toFunctor.obj z) h)) := by
          intro a a' h
          rw [eqToHom_map]
          congr 1
        refine ⟨⟨fun _ => Subsingleton.elim _ _⟩, ⟨fun ψ => ?_⟩, ⟨fun c => ?_⟩⟩
        · rename_i X Y
          have hsxy : s.app b X.down.as = s.app b Y.down.as := Discrete.eq_of_hom ψ.fst
          have htxy : t.app b X.down.as = t.app b Y.down.as := Discrete.eq_of_hom ψ.snd
          haveI : Subsingleton (((E b).obj X).fst ⟶ ((E b).obj Y).fst) :=
            inferInstanceAs (Subsingleton
              ((show ULift.{u + 1} (Discrete ((yoneda.obj W.left.obj).obj b)) from
                ((E b).obj X).fst).down ⟶
                (show ULift.{u + 1} (Discrete ((yoneda.obj W.left.obj).obj b)) from
                  ((E b).obj Y).fst).down))
          haveI : Subsingleton (((E b).obj X).snd ⟶ ((E b).obj Y).snd) :=
            inferInstanceAs (Subsingleton
              ((show ULift.{u + 1} (Discrete ((yoneda.obj W.left.obj).obj b)) from
                ((E b).obj X).snd).down ⟶
                (show ULift.{u + 1} (Discrete ((yoneda.obj W.left.obj).obj b)) from
                  ((E b).obj Y).snd).down))
          have hfstobj : ((E b).obj X).fst = ((E b).obj Y).fst :=
            congrArg ULift.up.{u + 1} (congrArg Discrete.mk hsxy)
          have hsndobj : ((E b).obj X).snd = ((E b).obj Y).snd :=
            congrArg ULift.up.{u + 1} (congrArg Discrete.mk htxy)
          have hfst : ψ.fst = eqToHom hfstobj := Subsingleton.elim _ _
          have hsnd : ψ.snd = eqToHom hsndobj := Subsingleton.elim _ _
          have hisoX : ((E b).obj X).iso.hom =
              ((unitη.app ⟨b⟩).toFunctor).map (ψOf b X.down.as rfl rfl) := hisoE b X.down.as
          have hisoY : ((E b).obj Y).iso.hom =
              ((unitη.app ⟨b⟩).toFunctor).map (ψOf b Y.down.as rfl rfl) := hisoE b Y.down.as
          have hw := ψ.w
          rw [hfst, hsnd] at hw
          simp only [eqToHom_map] at hw
          have stepA : ((unitη.app ⟨b⟩).toFunctor).map
                (eqToHom (congrArg (fun z => (η.app ⟨b⟩).toFunctor.obj z)
                  hfstobj) ≫
                  (ψOf b Y.down.as rfl rfl)) =
              eqToHom (congrArg (fun z => ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj z)
                hfstobj) ≫
              ((E b).obj Y).iso.hom := by
            rw [CategoryTheory.Functor.map_comp, ← heq, ← hisoY] <;>
              first | rfl | exact hfstobj
          have stepB : ((E b).obj X).iso.hom ≫
                eqToHom (congrArg (fun z => ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj z)
                  hsndobj) =
              ((unitη.app ⟨b⟩).toFunctor).map
                ((ψOf b X.down.as rfl rfl) ≫
                  eqToHom (congrArg (fun z => (η.app ⟨b⟩).toFunctor.obj z)
                    hsndobj)) := by
            rw [CategoryTheory.Functor.map_comp, hisoX, heq] <;>
              first | rfl | exact hsndobj
          have hw2 : ((unitη.app ⟨b⟩).toFunctor).map
                (eqToHom (congrArg (fun z => (η.app ⟨b⟩).toFunctor.obj z)
                  hfstobj) ≫
                  (ψOf b Y.down.as rfl rfl)) =
              ((unitη.app ⟨b⟩).toFunctor).map
                ((ψOf b X.down.as rfl rfl) ≫
                  eqToHom (congrArg (fun z => (η.app ⟨b⟩).toFunctor.obj z)
                    hsndobj)) :=
            stepA.trans (hw.trans stepB)
          have hF := CategoryTheory.Functor.Faithful.map_injective hw2
          have harr := congrArg TauCeti.CategoryTheory.GroupoidObject.Fiber.Hom.arr hF
          simp only [step1, stepE, hψarr] at harr
          simp only [TauCeti.CategoryTheory.GroupoidObject.e_c',
            TauCeti.CategoryTheory.GroupoidObject.c_e'] at harr
          refine ⟨eqToHom (congrArg ULift.up (congrArg Discrete.mk harr.symm)), ?_⟩
          haveI := hsubE b ((E b).obj X) ((E b).obj Y)
          exact Subsingleton.elim _ _
        · obtain ⟨cx, cy, φ⟩ := c
          obtain ⟨ψF, hψF⟩ := CategoryTheory.Functor.Full.map_surjective
            (show ((unitη.app ⟨b⟩).toFunctor).obj ((η.app ⟨b⟩).toFunctor.obj
                  ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b).symm
                    ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b) cx))) ≅
                ((unitη.app ⟨b⟩).toFunctor).obj ((η.app ⟨b⟩).toFunctor.obj
                  ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b).symm
                    ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b) cy))) from
              eqToIso (congrArg (fun z => ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj z)
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b).symm_apply_apply cx)) ≪≫
                φ ≪≫
                (eqToIso (congrArg (fun z => ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj z)
                  ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b).symm_apply_apply cy))).symm).hom
          obtain ⟨r, hr⟩ : ∃ r' : R'.obj b, ψF.arr = r' := ⟨ψF.arr, rfl⟩
          have hs : s.app b r =
              (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b) cx :=
            hr ▸ (hGs b ψF.arr).symm.trans
              (ψF.s_arr.trans (hobjη' b
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b) cx)))
          have ht : t.app b r =
              (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b) cy :=
            hr ▸ (hGt b ψF.arr).symm.trans
              (ψF.t_arr.trans (hobjη' b
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b) cy)))
          have hcx : cx = ULift.up (Discrete.mk (s.app b r)) := by
            rw [← (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b).symm_apply_apply cx]
            exact congrArg (fun w => ULift.up (Discrete.mk w)) hs.symm
          subst hcx
          have hcy : cy = ULift.up (Discrete.mk (t.app b r)) := by
            rw [← (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) b).symm_apply_apply cy]
            exact congrArg (fun w => ULift.up (Discrete.mk w)) ht.symm
          subst hcy
          refine ⟨ULift.up (Discrete.mk r), ⟨eqToIso ?_⟩⟩
          have hisoEq : isoR b r = φ := by
            apply Iso.ext
            rw [hisoR]
            have hψF2 : ((unitη.app ⟨b⟩).toFunctor).map ψF = φ.hom := by
              have h2 := hψF
              simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] at h2
              change ((unitη.app ⟨b⟩).toFunctor).map ψF = 𝟙 _ ≫ φ.hom ≫ 𝟙 _ at h2
              simpa using h2
            rw [← hψF2]
            exact congrArg ((unitη.app ⟨b⟩).toFunctor.map)
              (TauCeti.CategoryTheory.GroupoidObject.Fiber.hom_ext
                ((hψarr b r rfl rfl).trans hr.symm))
          exact congrArg (fun i => (⟨ULift.up (Discrete.mk (s.app b r)),
            ULift.up (Discrete.mk (t.app b r)), i⟩ :
            Limits.CategoricalPullback ((η.vcomp unitη).app ⟨b⟩).toFunctor
              ((η.vcomp unitη).app ⟨b⟩).toFunctor)) hisoEq
      have hEnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
          ((Pseudofunctor.ofPresheaf.{u + 1} R').map u.toLoc).toFunctor ⋙ E b' ≅
            E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (η.vcomp unitη) (η.vcomp unitη) u := by
        intro b b' u
        have hsr : ∀ r : R'.obj b, s.app b' (R'.map u r) =
            (yoneda.obj W.left.obj).map u (s.app b r) :=
          fun r => ConcreteCategory.congr_hom (s.naturality u) r
        have htr : ∀ r : R'.obj b, t.app b' (R'.map u r) =
            (yoneda.obj W.left.obj).map u (t.app b r) :=
          fun r => ConcreteCategory.congr_hom (t.naturality u) r
        have hvhom : ∀ x : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.left.obj)).obj ⟨b⟩,
            ((η.vcomp unitη).naturality u.toLoc).hom.toNatTrans.app x =
              (unitη.app ⟨b'⟩).toFunctor.map ((η.naturality u.toLoc).hom.toNatTrans.app x) ≫
                (unitη.naturality u.toLoc).hom.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x) := by
          intro x
          change (𝟙 _ ≫ (unitη.app ⟨b'⟩).toFunctor.map ((η.naturality u.toLoc).hom.toNatTrans.app x) ≫
              𝟙 _ ≫ (unitη.naturality u.toLoc).hom.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x) ≫
              𝟙 _) = _
          simp only [Category.id_comp, Category.comp_id]
        have hvinv : ∀ x : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.left.obj)).obj ⟨b⟩,
            ((η.vcomp unitη).naturality u.toLoc).inv.toNatTrans.app x =
              (unitη.naturality u.toLoc).inv.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x) ≫
                (unitη.app ⟨b'⟩).toFunctor.map ((η.naturality u.toLoc).inv.toNatTrans.app x) := by
          intro x
          change ((((𝟙 _ ≫ (unitη.naturality u.toLoc).inv.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x)) ≫
              𝟙 _) ≫ (unitη.app ⟨b'⟩).toFunctor.map ((η.naturality u.toLoc).inv.toNatTrans.app x)) ≫ 𝟙 _) = _
          simp only [Category.id_comp, Category.comp_id]
        have hunit : ∀ r : R'.obj b,
            (unitη.naturality u.toLoc).hom.toNatTrans.app
                ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (s.app b r)))) ≫
              ((TauCeti.Stack.stackification.{u} Scheme.fppfTopology
                  G.toPseudofunctor.{u + 1}).map u.toLoc).toFunctor.map
                ((unitη.app ⟨b⟩).toFunctor.map (ψOf b r rfl rfl)) =
              (unitη.app ⟨b'⟩).toFunctor.map
                (((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (ψOf b r rfl rfl))) ≫
                (unitη.naturality u.toLoc).hom.toNatTrans.app
                  ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r)))) := by
          intro r
          have h := (unitη.naturality u.toLoc).hom.toNatTrans.naturality (ψOf b r rfl rfl)
          simpa only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
            CategoryTheory.Functor.comp_obj] using h.symm
        have hhi : ∀ r : R'.obj b,
            (unitη.naturality u.toLoc).hom.toNatTrans.app
                ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r)))) ≫
              (unitη.naturality u.toLoc).inv.toNatTrans.app
                ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r)))) = 𝟙 _ :=
          fun r => (Cat.Hom.toNatIso (unitη.naturality u.toLoc)).app
            ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r)))) |>.hom_inv_id
        have hmid : ∀ (r : R'.obj b) {Z : (TauCeti.Stack.stackification.{u} Scheme.fppfTopology
              G.toPseudofunctor.{u + 1}).obj ⟨b'⟩}
            (w : ((unitη.app ⟨b'⟩).toFunctor.obj
              (((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.obj
                ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r)))))) ⟶ Z)),
            (unitη.naturality u.toLoc).hom.toNatTrans.app
                ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (s.app b r)))) ≫
              ((TauCeti.Stack.stackification.{u} Scheme.fppfTopology
                  G.toPseudofunctor.{u + 1}).map u.toLoc).toFunctor.map
                ((unitη.app ⟨b⟩).toFunctor.map (ψOf b r rfl rfl)) ≫
              (unitη.naturality u.toLoc).inv.toNatTrans.app
                ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r)))) ≫ w =
              (unitη.app ⟨b'⟩).toFunctor.map
                (((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (ψOf b r rfl rfl))) ≫ w := by
          intro r Z w
          calc (unitη.naturality u.toLoc).hom.toNatTrans.app
                  ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (s.app b r)))) ≫
                ((TauCeti.Stack.stackification.{u} Scheme.fppfTopology
                    G.toPseudofunctor.{u + 1}).map u.toLoc).toFunctor.map
                  ((unitη.app ⟨b⟩).toFunctor.map (ψOf b r rfl rfl)) ≫
                (unitη.naturality u.toLoc).inv.toNatTrans.app
                  ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r)))) ≫ w
              = (((unitη.naturality u.toLoc).hom.toNatTrans.app
                    ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (s.app b r)))) ≫
                  ((TauCeti.Stack.stackification.{u} Scheme.fppfTopology
                      G.toPseudofunctor.{u + 1}).map u.toLoc).toFunctor.map
                    ((unitη.app ⟨b⟩).toFunctor.map (ψOf b r rfl rfl))) ≫
                (unitη.naturality u.toLoc).inv.toNatTrans.app
                  ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r))))) ≫ w := by
                simp only [Category.assoc]
            _ = (((unitη.app ⟨b'⟩).toFunctor.map
                    (((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (ψOf b r rfl rfl))) ≫
                  (unitη.naturality u.toLoc).hom.toNatTrans.app
                    ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r))))) ≫
                (unitη.naturality u.toLoc).inv.toNatTrans.app
                  ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r))))) ≫ w := by
                rw [hunit r]
            _ = ((unitη.app ⟨b'⟩).toFunctor.map
                    (((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (ψOf b r rfl rfl))) ≫
                  ((unitη.naturality u.toLoc).hom.toNatTrans.app
                      ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r)))) ≫
                    (unitη.naturality u.toLoc).inv.toNatTrans.app
                      ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r)))))) ≫ w := by
                simp only [Category.assoc]
            _ = (unitη.app ⟨b'⟩).toFunctor.map
                    (((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (ψOf b r rfl rfl))) ≫ w := by
                rw [hhi r]
                exact congrArg (· ≫ w) (Category.comp_id _)
        have hψtr : ∀ r : R'.obj b,
            ((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (ψOf b r rfl rfl)) =
              eqToHom (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
                (x := ((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.obj
                  ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (s.app b r))))))
                (y := (η.app ⟨b'⟩).toFunctor.obj
                  (ULift.up (Discrete.mk (s.app b' (R'.map u r)))))
                (by simp only [TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_obj_as,
                  hobjη']; exact (hsr r).symm)) ≫
                ψOf b' (R'.map u r) rfl rfl ≫
                eqToHom (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
                  (x := ((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.obj
                    ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r))))))
                  (y := (η.app ⟨b'⟩).toFunctor.obj
                    (ULift.up (Discrete.mk (t.app b' (R'.map u r)))))
                  (by simp only [TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_obj_as,
                    hobjη']; exact (htr r).symm)).symm := by
          intro r
          exact TauCeti.CategoryTheory.GroupoidObject.Fiber.hom_eq_eqToHom_comp _ _
            (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
              (by simp only [TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_obj_as,
                hobjη']; exact (hsr r).symm))
            (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
              (by simp only [TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_obj_as,
                hobjη']; exact (htr r).symm))
            (by rw [TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_map_arr,
              hψarr b r rfl rfl, hψarr b' (R'.map u r) rfl rfl]; rfl)
        have hηhom : ∀ w : (yoneda.obj W.left.obj).obj b,
            (η.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk w)) =
              eqToHom (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
                (x := (η.app ⟨b'⟩).toFunctor.obj
                  (ULift.up (Discrete.mk ((yoneda.obj W.left.obj).map u w))))
                (y := ((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.obj
                  ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w)))))
                (by simp only [hobjη',
                  TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_obj_as]; rfl)) := by
          intro w
          apply TauCeti.CategoryTheory.GroupoidObject.Fiber.hom_ext
          rw [hnatη' u w]
          erw [TauCeti.CategoryTheory.GroupoidObject.Fiber.eqToHom_arr]
          erw [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
            Pseudofunctor.ofPresheaf_map_obj,
            hobjη' b' ((yoneda.obj W.left.obj).map u.toLoc.as w)]; rfl
        have hηinv : ∀ w : (yoneda.obj W.left.obj).obj b,
            (η.naturality u.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk w)) =
              eqToHom (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
                (x := (η.app ⟨b'⟩).toFunctor.obj
                  (ULift.up (Discrete.mk ((yoneda.obj W.left.obj).map u w))))
                (y := ((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.obj
                  ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w)))))
                (by simp only [hobjη',
                  TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_obj_as]; rfl)).symm := by
          intro w
          have hiso : (Cat.Hom.toNatIso (η.naturality u.toLoc)).app (ULift.up (Discrete.mk w)) =
              eqToIso (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
                (x := (η.app ⟨b'⟩).toFunctor.obj
                  (ULift.up (Discrete.mk ((yoneda.obj W.left.obj).map u w))))
                (y := ((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.obj
                  ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w)))))
                (by simp only [hobjη',
                  TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_obj_as]; rfl)) :=
            Iso.ext (hηhom w)
          exact congrArg Iso.inv hiso
        have hinner : ∀ r : R'.obj b,
            (η.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (s.app b r))) ≫
              ((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (ψOf b r rfl rfl)) ≫
              (η.naturality u.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk (t.app b r))) =
              eqToHom (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
                (x := (η.app ⟨b'⟩).toFunctor.obj
                  (ULift.up (Discrete.mk ((yoneda.obj W.left.obj).map u (s.app b r)))))
                (y := (η.app ⟨b'⟩).toFunctor.obj
                  (ULift.up (Discrete.mk (s.app b' (R'.map u r)))))
                (by simp only [hobjη']; exact (hsr r).symm)) ≫
                ψOf b' (R'.map u r) rfl rfl ≫
                eqToHom (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
                  (x := (η.app ⟨b'⟩).toFunctor.obj
                    (ULift.up (Discrete.mk ((yoneda.obj W.left.obj).map u (t.app b r)))))
                  (y := (η.app ⟨b'⟩).toFunctor.obj
                    (ULift.up (Discrete.mk (t.app b' (R'.map u r)))))
                  (by simp only [hobjη']; exact (htr r).symm)).symm := by
          intro r
          have heqarr : ((η.naturality u.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk (t.app b r)))).arr =
              G.e.app b' (((G.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.obj
                ((η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (t.app b r))))).as) := by
            rw [hηinv (t.app b r)]
            erw [TauCeti.CategoryTheory.GroupoidObject.Fiber.eqToHom_arr]
            rfl
          exact TauCeti.CategoryTheory.GroupoidObject.Fiber.hom_eq_eqToHom_comp _ _
            (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
              (by erw [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
                Pseudofunctor.ofPresheaf_map_obj,
                hobjη' b' ((yoneda.obj W.left.obj).map u.toLoc.as (s.app b r)),
                hobjη' b' (s.app b' (R'.map u r))]; exact (hsr r).symm))
            (TauCeti.CategoryTheory.GroupoidObject.Fiber.ext (G := G) (U := b')
              (by erw [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
                Pseudofunctor.ofPresheaf_map_obj,
                hobjη' b' ((yoneda.obj W.left.obj).map u.toLoc.as (t.app b r)),
                hobjη' b' (t.app b' (R'.map u r))]; exact (htr r).symm))
            (by erw [TauCeti.CategoryTheory.GroupoidObject.Fiber.comp_arr]
                simp only [hnatη', hψarr,
                TauCeti.CategoryTheory.GroupoidObject.e_c']
                erw [TauCeti.CategoryTheory.GroupoidObject.Fiber.comp_arr]
                simp only [TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_map_arr,
                hψarr, heqarr,
                TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor_map_obj_as, hobjη',
                TauCeti.CategoryTheory.GroupoidObject.c_e']; rfl)
        refine NatIso.ofComponents (fun x => ?_) ?_
        · obtain ⟨⟨r⟩⟩ := x
          have hf : (ULift.up (Discrete.mk (s.app b' (R'.map u r))) :
                (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.left.obj)).obj ⟨b'⟩) =
              ULift.up (Discrete.mk ((yoneda.obj W.left.obj).map u (s.app b r))) :=
            congrArg ULift.up (congrArg Discrete.mk (hsr r))
          have ht : (ULift.up (Discrete.mk (t.app b' (R'.map u r))) :
                (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.left.obj)).obj ⟨b'⟩) =
              ULift.up (Discrete.mk ((yoneda.obj W.left.obj).map u (t.app b r))) :=
            congrArg ULift.up (congrArg Discrete.mk (htr r))
          refine Limits.CategoricalPullback.mkIso (eqToIso hf) (eqToIso ht) ?_
          show ((η.vcomp unitη).app ⟨b'⟩).toFunctor.map (eqToHom hf) ≫
              (TauCeti.Stack.twoFiberProduct.mapIso (η.vcomp unitη) (η.vcomp unitη) u
                ⟨ULift.up (Discrete.mk (s.app b r)), ULift.up (Discrete.mk (t.app b r)),
                  isoR b r⟩).hom =
            (isoR b' (R'.map u r)).hom ≫
              ((η.vcomp unitη).app ⟨b'⟩).toFunctor.map (eqToHom ht)
          rw [TauCeti.Stack.twoFiberProduct.mapIso_hom]
          show ((η.vcomp unitη).app ⟨b'⟩).toFunctor.map (eqToHom hf) ≫
              ((η.vcomp unitη).naturality u.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk (s.app b r))) ≫
                ((TauCeti.Stack.stackification.{u} Scheme.fppfTopology
                    G.toPseudofunctor.{u + 1}).map u.toLoc).toFunctor.map (isoR b r).hom ≫
                ((η.vcomp unitη).naturality u.toLoc).inv.toNatTrans.app
                  (ULift.up (Discrete.mk (t.app b r))) =
            (isoR b' (R'.map u r)).hom ≫
              ((η.vcomp unitη).app ⟨b'⟩).toFunctor.map (eqToHom ht)
          rw [hisoR b r, hisoR b' (R'.map u r),
            hvhom (ULift.up (Discrete.mk (s.app b r))),
            hvinv (ULift.up (Discrete.mk (t.app b r)))]
          erw [Category.assoc, hmid r]
          erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hinner r]
          erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          have key : ∀ {X Y Z W : (TauCeti.Stack.stackification.{u} Scheme.fppfTopology
              G.toPseudofunctor.{u + 1}).obj ⟨b'⟩} (p : X = Y) (q : Y = X)
              (i j : Z = W) (a : X ⟶ Z),
              eqToHom p ≫ eqToHom q ≫ a ≫ eqToHom i = a ≫ eqToHom j := by
            intros
            subst_vars
            simp
          erw [eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map]
          exact key _ _ _ _ _
        · intro X Y f
          haveI := hsubE b'
            ((E b').obj (((Pseudofunctor.ofPresheaf.{u + 1} R').map u.toLoc).toFunctor.obj X))
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (η.vcomp unitη) (η.vcomp unitη) u).obj ((E b).obj Y))
          exact Subsingleton.elim _ _
      have hcompatP : ∀ (b : Scheme.{u}ᵒᵖ) (r : R'.obj b),
          ((E b).obj (ULift.up (Discrete.mk ((Iso.refl R').inv.app b r)))).fst =
            ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b (s.app b r))) ∧
          ((E b).obj (ULift.up (Discrete.mk ((Iso.refl R').inv.app b r)))).snd =
            ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b (t.app b r))) := by
        intro b r
        constructor
        · show ULift.up (Discrete.mk (s.app b ((Iso.refl R').inv.app b r))) =
            ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b (s.app b r)))
          simp
        · show ULift.up (Discrete.mk (t.app b ((Iso.refl R').inv.app b r))) =
            ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b (t.app b r)))
          simp
      have hcompcompatP : ∀ (b : Scheme.{u}ᵒᵖ)
          (p : (Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R' s t).obj b),
          ((E b).obj (ULift.up (Discrete.mk ((Iso.refl R').inv.app b (c.app b p))))).iso.hom =
            eqToHom (congrArg (fun z => ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj z) ((hcompatP b (c.app b p)).1.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) ((Classical.choice (hpt b)).source_comp p.val.1 p.val.2 p.property)).trans (hcompatP b p.val.2).1.symm))) ≫
              ((E b).obj (ULift.up (Discrete.mk ((Iso.refl R').inv.app b p.val.2)))).iso.hom ≫
              eqToHom (congrArg (fun z => ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj z) ((hcompatP b p.val.2).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) (p.property.symm)).trans (hcompatP b p.val.1).1.symm))) ≫
              ((E b).obj (ULift.up (Discrete.mk ((Iso.refl R').inv.app b p.val.1)))).iso.hom ≫
              eqToHom (congrArg (fun z => ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj z) ((hcompatP b p.val.1).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) (((Classical.choice (hpt b)).target_comp p.val.1 p.val.2 p.property).symm)).trans (hcompatP b (c.app b p)).2.symm))) := by
        intro b p
        have heq : ∀ {a a' : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.left.obj)).obj ⟨b⟩}
            (h : a = a'),
            eqToHom (congrArg (fun z => ((η.vcomp unitη).app ⟨b⟩).toFunctor.obj z) h) =
              ((unitη.app ⟨b⟩).toFunctor).map
                (eqToHom (congrArg (fun z => (η.app ⟨b⟩).toFunctor.obj z) h)) := by
          intro a a' h
          rw [eqToHom_map]
          congr 1
        have step1 : ∀ {a1 a2 a3 : ((G.toPseudofunctor.{u+1}).obj ⟨b⟩)} (φ : a1 ⟶ a2)
            (ψ : a2 ⟶ a3), (φ ≫ ψ).arr =
            G.c φ.arr ψ.arr (φ.t_arr.trans ψ.s_arr.symm) :=
          fun φ ψ => rfl
        have stepE : ∀ {a1 a2 : ((G.toPseudofunctor.{u+1}).obj ⟨b⟩)} (h : a1 = a2),
            (eqToHom h).arr = G.e.app b a1.as := by
          intro a1 a2 h
          cases h
          rfl
        suffices hF : (ψOf b (c.app b p) rfl rfl) =
            eqToHom (congrArg (fun z => (η.app ⟨b⟩).toFunctor.obj z)
                ((hcompatP b (c.app b p)).1.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) ((Classical.choice (hpt b)).source_comp p.val.1 p.val.2 p.property)).trans (hcompatP b p.val.2).1.symm))) ≫
              (ψOf b p.val.2 rfl rfl) ≫
              eqToHom (congrArg (fun z => (η.app ⟨b⟩).toFunctor.obj z)
                ((hcompatP b p.val.2).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) (p.property.symm)).trans (hcompatP b p.val.1).1.symm))) ≫
              (ψOf b p.val.1 rfl rfl) ≫
              eqToHom (congrArg (fun z => (η.app ⟨b⟩).toFunctor.obj z)
                ((hcompatP b p.val.1).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) (((Classical.choice (hpt b)).target_comp p.val.1 p.val.2 p.property).symm)).trans (hcompatP b (c.app b p)).2.symm))) by
          have hmap := congrArg ((unitη.app ⟨b⟩).toFunctor.map) hF
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
            CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hmap
          erw [heq, heq, heq,
            hisoE b ((Iso.refl R').inv.app b (c.app b p)),
            hisoE b ((Iso.refl R').inv.app b p.val.2),
            hisoE b ((Iso.refl R').inv.app b p.val.1)]
          exact hmap
          all_goals first
            | exact ((hcompatP b (c.app b p)).1.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) ((Classical.choice (hpt b)).source_comp p.val.1 p.val.2 p.property)).trans (hcompatP b p.val.2).1.symm))
            | exact ((hcompatP b p.val.2).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) (p.property.symm)).trans (hcompatP b p.val.1).1.symm))
            | exact ((hcompatP b p.val.1).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map (Iso.refl W.left.obj).inv).app b z))) (((Classical.choice (hpt b)).target_comp p.val.1 p.val.2 p.property).symm)).trans (hcompatP b (c.app b p)).2.symm))
        apply TauCeti.CategoryTheory.GroupoidObject.Fiber.hom_ext
        simp only [step1, stepE, hψarr]
        simp only [TauCeti.CategoryTheory.GroupoidObject.e_c',
          TauCeti.CategoryTheory.GroupoidObject.c_e']
        obtain ⟨h', hh'⟩ := hGc p.val.2 p.val.1 p.property.symm
        exact hh'.symm
      refine ⟨⟨R', hR, E, hEequiv, hEnat⟩, Iso.refl R', πR, ?_, ?_, rfl⟩
      · exact hcompatP
      · exact hcompcompatP
    exact core e hGX α A0 hA.symm hobj hnat

private theorem pullback_coproductFibre_iso_of_lift {𝒴 : StackInGroupoids.{u}}
    {Wsch T V : Scheme.{u}}
    (A0 : (schemeStack Wsch).toSchPseudofunctor.StrongTrans 𝒴.toSchPseudofunctor)
    (tX : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒴.toSchPseudofunctor)
    (πP : coproductFibreIsoPresheaf A0 tX ⟶ yoneda.obj T)
    (hπP : ∀ (b : Scheme.{u}ᵒᵖ) (x : (coproductFibreIsoPresheaf A0 tX).obj b),
      πP.app b x = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
        (coproductFibreObjOfIsoClass A0 tX x).snd)
    (RrepSelf : SpaceRep A0 A0) (f : V ⟶ T) (w : V ⟶ Wsch)
    (hα : ∀ (U : Scheme.{u}) (u : U ⟶ V),
      (A0.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ w))) ≅
        (tX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ f)))) :
    ∃ e : Limits.pullback πP (yoneda.map f) ≅
        Limits.pullback RrepSelf.toBase (yoneda.map w),
      e.hom ≫ Limits.pullback.snd RrepSelf.toBase (yoneda.map w) =
        Limits.pullback.snd πP (yoneda.map f) := by
  classical
  let cV : Limits.CategoricalPullback (A0.app ⟨op V⟩).toFunctor
      (tX.app ⟨op V⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk (𝟙 V ≫ w)), ULift.up (Discrete.mk (𝟙 V ≫ f)), hα V (𝟙 V)⟩
  let αc : ∀ (U : Scheme.{u}) (u : U ⟶ V),
      (A0.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ w))) ≅
        (tX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ f))) :=
    fun U u => eqToIso (congrArg (A0.app ⟨op U⟩).toFunctor.obj
        (congrArg ULift.up (congrArg Discrete.mk
          (show u ≫ w = u ≫ (𝟙 V ≫ w) by simp)))) ≪≫
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op).obj cV).iso ≪≫
      eqToIso (congrArg (tX.app ⟨op U⟩).toFunctor.obj
        (congrArg ULift.up (congrArg Discrete.mk
          (show u ≫ (𝟙 V ≫ f) = u ≫ f by simp))))
  let trObj : ∀ (b : Scheme.{u}ᵒᵖ) (u : (yoneda.obj V).obj b)
      (c : Limits.CategoricalPullback (A0.app ⟨b⟩).toFunctor (tX.app ⟨b⟩).toFunctor),
      c.snd = ULift.up (Discrete.mk (u ≫ f)) →
      Limits.CategoricalPullback (A0.app ⟨b⟩).toFunctor (A0.app ⟨b⟩).toFunctor :=
    fun b u c hc => ⟨c.fst, ULift.up (Discrete.mk (u ≫ w)),
      c.iso ≪≫ eqToIso (congrArg (tX.app ⟨b⟩).toFunctor.obj hc) ≪≫ (αc b.unop u).symm⟩
  let trInv : ∀ (b : Scheme.{u}ᵒᵖ) (u : (yoneda.obj V).obj b)
      (d : Limits.CategoricalPullback (A0.app ⟨b⟩).toFunctor (A0.app ⟨b⟩).toFunctor),
      d.snd = ULift.up (Discrete.mk (u ≫ w)) →
      Limits.CategoricalPullback (A0.app ⟨b⟩).toFunctor (tX.app ⟨b⟩).toFunctor :=
    fun b u d hd => ⟨d.fst, ULift.up (Discrete.mk (u ≫ f)),
      d.iso ≪≫ eqToIso (congrArg (A0.app ⟨b⟩).toFunctor.obj hd) ≪≫ αc b.unop u⟩
  have hTrFun : ∀ {b : Scheme.{u}ᵒᵖ} {u : (yoneda.obj V).obj b}
      {c c' : Limits.CategoricalPullback (A0.app ⟨b⟩).toFunctor (tX.app ⟨b⟩).toFunctor}
      (hc : c.snd = ULift.up (Discrete.mk (u ≫ f)))
      (hc' : c'.snd = ULift.up (Discrete.mk (u ≫ f))) (e : c ≅ c'),
      Nonempty (trObj b u c hc ≅ trObj b u c' hc') := by
    intro b u c c' hc hc' e
    have h₁ : c.fst = c'.fst :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Wsch) b).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst)
    have h₂ : c.snd = c'.snd :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd)
    have efst : e.hom.fst = eqToHom h₁ := by
      haveI : Subsingleton (c.fst ⟶ c'.fst) :=
        inferInstanceAs (Subsingleton
          ((show ULift.{u + 1} (Discrete ((yoneda.obj Wsch).obj b)) from c.fst).down ⟶
            (show ULift.{u + 1} (Discrete ((yoneda.obj Wsch).obj b)) from c'.fst).down))
      exact Subsingleton.elim _ _
    have esnd : e.hom.snd = eqToHom h₂ := by
      haveI : Subsingleton (c.snd ⟶ c'.snd) :=
        inferInstanceAs (Subsingleton
          ((show ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) from c.snd).down ⟶
            (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) from c'.snd).down))
      exact Subsingleton.elim _ _
    refine ⟨Limits.CategoricalPullback.mkIso (eqToIso h₁) (Iso.refl _) ?_⟩
    have hw := e.hom.w
    rw [efst, esnd] at hw
    simp only [eqToHom_map] at hw
    have heq : ∀ {Z : 𝒴.toSchPseudofunctor.obj ⟨b⟩}
        (k : (tX.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ f))) ⟶ Z),
        eqToHom (congrArg (tX.app ⟨b⟩).toFunctor.obj h₂) ≫
          eqToHom (congrArg (tX.app ⟨b⟩).toFunctor.obj hc') ≫ k =
        eqToHom (congrArg (tX.app ⟨b⟩).toFunctor.obj hc) ≫ k := by
      intro Z k
      rw [← Category.assoc, eqToHom_trans]
    show (A0.app ⟨b⟩).toFunctor.map (eqToIso h₁).hom ≫
        (c'.iso ≪≫ eqToIso (congrArg (tX.app ⟨b⟩).toFunctor.obj hc') ≪≫
          (αc b.unop u).symm).hom =
      (c.iso ≪≫ eqToIso (congrArg (tX.app ⟨b⟩).toFunctor.obj hc) ≪≫
          (αc b.unop u).symm).hom ≫ (A0.app ⟨b⟩).toFunctor.map (Iso.refl _).hom
    simp only [eqToIso.hom, Iso.trans_hom, Iso.symm_hom, eqToHom_map, Iso.refl_hom,
      CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← Category.assoc, hw, Category.assoc, heq]
    erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
  have hTrInvFun : ∀ {b : Scheme.{u}ᵒᵖ} {u : (yoneda.obj V).obj b}
      {d d' : Limits.CategoricalPullback (A0.app ⟨b⟩).toFunctor (A0.app ⟨b⟩).toFunctor}
      (hd : d.snd = ULift.up (Discrete.mk (u ≫ w)))
      (hd' : d'.snd = ULift.up (Discrete.mk (u ≫ w))) (e : d ≅ d'),
      Nonempty (trInv b u d hd ≅ trInv b u d' hd') := by
    intro b u d d' hd hd' e
    have h₁ : d.fst = d'.fst :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Wsch) b).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst)
    have h₂ : d.snd = d'.snd :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Wsch) b).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd)
    have efst : e.hom.fst = eqToHom h₁ := by
      haveI : Subsingleton (d.fst ⟶ d'.fst) :=
        inferInstanceAs (Subsingleton
          ((show ULift.{u + 1} (Discrete ((yoneda.obj Wsch).obj b)) from d.fst).down ⟶
            (show ULift.{u + 1} (Discrete ((yoneda.obj Wsch).obj b)) from d'.fst).down))
      exact Subsingleton.elim _ _
    have esnd : e.hom.snd = eqToHom h₂ := by
      haveI : Subsingleton (d.snd ⟶ d'.snd) :=
        inferInstanceAs (Subsingleton
          ((show ULift.{u + 1} (Discrete ((yoneda.obj Wsch).obj b)) from d.snd).down ⟶
            (show ULift.{u + 1} (Discrete ((yoneda.obj Wsch).obj b)) from d'.snd).down))
      exact Subsingleton.elim _ _
    refine ⟨Limits.CategoricalPullback.mkIso (eqToIso h₁) (Iso.refl _) ?_⟩
    have hw := e.hom.w
    rw [efst, esnd] at hw
    simp only [eqToHom_map] at hw
    have heq : ∀ {Z : 𝒴.toSchPseudofunctor.obj ⟨b⟩}
        (k : (A0.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ w))) ⟶ Z),
        eqToHom (congrArg (A0.app ⟨b⟩).toFunctor.obj h₂) ≫
          eqToHom (congrArg (A0.app ⟨b⟩).toFunctor.obj hd') ≫ k =
        eqToHom (congrArg (A0.app ⟨b⟩).toFunctor.obj hd) ≫ k := by
      intro Z k
      rw [← Category.assoc, eqToHom_trans]
    show (A0.app ⟨b⟩).toFunctor.map (eqToIso h₁).hom ≫
        (d'.iso ≪≫ eqToIso (congrArg (A0.app ⟨b⟩).toFunctor.obj hd') ≪≫
          αc b.unop u).hom =
      (d.iso ≪≫ eqToIso (congrArg (A0.app ⟨b⟩).toFunctor.obj hd) ≪≫
          αc b.unop u).hom ≫ (tX.app ⟨b⟩).toFunctor.map (Iso.refl _).hom
    simp only [eqToIso.hom, Iso.trans_hom, eqToHom_map, Iso.refl_hom,
      CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← Category.assoc, hw, Category.assoc, heq]
    erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
  have hTrInvTr : ∀ {b : Scheme.{u}ᵒᵖ} {u : (yoneda.obj V).obj b}
      (c : Limits.CategoricalPullback (A0.app ⟨b⟩).toFunctor (tX.app ⟨b⟩).toFunctor)
      (hc : c.snd = ULift.up (Discrete.mk (u ≫ f))),
      Nonempty (trInv b u (trObj b u c hc) rfl ≅ c) := by
    intro b u c hc
    refine ⟨Limits.CategoricalPullback.mkIso (eqToIso rfl) (eqToIso hc.symm) ?_⟩
    have hcollapse : eqToHom (congrArg (tX.app ⟨b⟩).toFunctor.obj hc) ≫
        eqToHom (congrArg (tX.app ⟨b⟩).toFunctor.obj hc.symm) =
        𝟙 ((tX.app ⟨b⟩).toFunctor.obj c.snd) := by
      rw [eqToHom_trans]
      rfl
    show (A0.app ⟨b⟩).toFunctor.map (eqToIso rfl).hom ≫ c.iso.hom =
      ((c.iso ≪≫ eqToIso (congrArg (tX.app ⟨b⟩).toFunctor.obj hc) ≪≫
          (αc b.unop u).symm) ≪≫
        eqToIso (rfl : (A0.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ w))) =
          (A0.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ w)))) ≪≫
        αc b.unop u).hom ≫
        (tX.app ⟨b⟩).toFunctor.map (eqToIso hc.symm).hom
    simp only [eqToIso.hom, Iso.trans_hom, Iso.symm_hom, eqToHom_map, eqToHom_refl,
      Category.assoc, Iso.inv_hom_id_assoc, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]
    erw [eqToIso.hom, eqToHom_map, hcollapse, Category.comp_id]
  have hTrTrInv : ∀ {b : Scheme.{u}ᵒᵖ} {u : (yoneda.obj V).obj b}
      (d : Limits.CategoricalPullback (A0.app ⟨b⟩).toFunctor (A0.app ⟨b⟩).toFunctor)
      (hd : d.snd = ULift.up (Discrete.mk (u ≫ w))),
      Nonempty (trObj b u (trInv b u d hd) rfl ≅ d) := by
    intro b u d hd
    refine ⟨Limits.CategoricalPullback.mkIso (eqToIso rfl) (eqToIso hd.symm) ?_⟩
    have hcollapse : eqToHom (congrArg (A0.app ⟨b⟩).toFunctor.obj hd) ≫
        eqToHom (congrArg (A0.app ⟨b⟩).toFunctor.obj hd.symm) =
        𝟙 ((A0.app ⟨b⟩).toFunctor.obj d.snd) := by
      rw [eqToHom_trans]
      rfl
    show (A0.app ⟨b⟩).toFunctor.map (eqToIso rfl).hom ≫ d.iso.hom =
      ((d.iso ≪≫ eqToIso (congrArg (A0.app ⟨b⟩).toFunctor.obj hd) ≪≫
          αc b.unop u) ≪≫
        eqToIso (rfl : (tX.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ f))) =
          (tX.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ f)))) ≪≫
        (αc b.unop u).symm).hom ≫
        (A0.app ⟨b⟩).toFunctor.map (eqToIso hd.symm).hom
    simp only [eqToIso.hom, Iso.trans_hom, Iso.symm_hom, eqToHom_map, eqToHom_refl,
      Category.assoc, Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]
    erw [eqToIso.hom, eqToHom_map, hcollapse, Category.comp_id]
  have hαc_hom : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (u : (yoneda.obj V).obj b),
      (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map (αc b.unop u).hom =
        (A0.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ w)))).inv ≫
          eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show v.unop ≫ (u ≫ w) = (yoneda.obj V).map v u ≫ w from
                by simp [Category.assoc])))) ≫
          (αc b'.unop ((yoneda.obj V).map v u)).hom ≫
          eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) from
                by simp [Category.assoc])))) ≫
          (tX.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ f)))).hom := by
    intro b b' v u
    have hf : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX (u.op ≫ v)).obj cV).fst =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op ⋙
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj cV).fst :=
      congrArg ULift.up (congrArg Discrete.mk (by
        show v.unop ≫ u ≫ (𝟙 V ≫ w) = v.unop ≫ (u ≫ (𝟙 V ≫ w))
        simp [Category.assoc]))
    have hh : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX (u.op ≫ v)).obj cV).snd =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op ⋙
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj cV).snd :=
      congrArg ULift.up (congrArg Discrete.mk (by
        show v.unop ≫ u ≫ (𝟙 V ≫ f) = v.unop ≫ (u ≫ (𝟙 V ≫ f))
        simp [Category.assoc]))
    have hw := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} A0 tX u.op v
      (u.op ≫ v) rfl).hom.app cV).w
    have hfst : ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} A0 tX u.op v
        (u.op ≫ v) rfl).hom.app cV).fst = eqToHom hf := by
      haveI : Subsingleton
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX (u.op ≫ v)).obj cV).fst ⟶
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op ⋙
              TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj cV).fst) :=
        inferInstanceAs (Subsingleton
          ((show ULift.{u + 1} (Discrete ((yoneda.obj Wsch).obj b')) from
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX (u.op ≫ v)).obj cV).fst).down ⟶
            (show ULift.{u + 1} (Discrete ((yoneda.obj Wsch).obj b')) from
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op ⋙
                TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj cV).fst).down))
      exact Subsingleton.elim _ _
    have hsnd : ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} A0 tX u.op v
        (u.op ≫ v) rfl).hom.app cV).snd = eqToHom hh := by
      haveI : Subsingleton
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX (u.op ≫ v)).obj cV).snd ⟶
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op ⋙
              TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj cV).snd) :=
        inferInstanceAs (Subsingleton
          ((show ULift.{u + 1} (Discrete ((yoneda.obj T).obj b')) from
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX (u.op ≫ v)).obj cV).snd).down ⟶
            (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj b')) from
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op ⋙
                TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj cV).snd).down))
      exact Subsingleton.elim _ _
    rw [hfst, hsnd, eqToHom_map, eqToHom_map] at hw
    have hcomp : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj cV).iso).hom =
        eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hf).symm ≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX (u.op ≫ v)).obj cV).iso).hom ≫
            eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hh) := by
      exact (Iso.eq_inv_comp (eqToIso (congrArg (A0.app ⟨b'⟩).toFunctor.obj hf))).mpr hw
    have hiso : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj cV).iso).hom =
        (A0.naturalityObjIso v.toLoc
          (ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ w))))).hom ≫
          (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op).obj cV).iso).hom ≫
              (tX.naturalityObjIso v.toLoc
                (ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ f))))).inv := by
      show (TauCeti.Stack.twoFiberProduct.mapIso A0 tX v
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op).obj cV)).hom = _
      rw [TauCeti.Stack.twoFiberProduct.mapIso_hom]
      simp only [← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_hom,
        ← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_inv]
      rfl
    have hcent := congrArg (fun t => (A0.naturalityObjIso v.toLoc
        (ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ w))))).inv ≫ t ≫
      (tX.naturalityObjIso v.toLoc
        (ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ f))))).hom) hiso
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp] at hcent
    try erw [Category.assoc ((𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op).obj cV).iso).hom)
      (tX.naturalityObjIso v.toLoc (ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ f))))).inv
      (tX.naturalityObjIso v.toLoc (ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ f))))).hom] at hcent
    have hcancel : (tX.naturalityObjIso v.toLoc
          (ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ f))))).inv ≫
        (tX.naturalityObjIso v.toLoc
          (ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ f))))).hom = 𝟙 _ := Iso.inv_hom_id _
    erw [hcancel] at hcent
    erw [Category.comp_id] at hcent
    have hαc : ∀ (U : Scheme.{u}) (u' : U ⟶ V), (αc U u').hom =
        eqToHom (congrArg (A0.app ⟨op U⟩).toFunctor.obj
          (congrArg ULift.up (congrArg Discrete.mk
            (show u' ≫ w = u' ≫ (𝟙 V ≫ w) by simp)))) ≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u'.op).obj cV).iso).hom ≫
            eqToHom (congrArg (tX.app ⟨op U⟩).toFunctor.obj
              (congrArg ULift.up (congrArg Discrete.mk
                (show u' ≫ (𝟙 V ≫ f) = u' ≫ f by simp)))) := fun U u' => rfl
    have e1disc : ULift.up.{u + 1} (Discrete.mk (u ≫ w)) =
        ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ w))) :=
      congrArg ULift.up (congrArg Discrete.mk (by simp))
    have e2disc : ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ f))) =
        ULift.up.{u + 1} (Discrete.mk (u ≫ f)) :=
      congrArg ULift.up (congrArg Discrete.mk (by simp))
    have hcommA : ∀ {X Y : (schemeStack Wsch).toSchPseudofunctor.obj ⟨b⟩} (h : X = Y)
        {Z : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
        (k : (A0.app ⟨b'⟩).toFunctor.obj
            (((schemeStack Wsch).toSchPseudofunctor.map v.toLoc).toFunctor.obj Y) ⟶ Z),
        eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (congrArg (A0.app ⟨b⟩).toFunctor.obj h)) ≫
          (A0.naturalityObjIso v.toLoc Y).inv ≫ k =
        (A0.naturalityObjIso v.toLoc X).inv ≫
          eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj
            (congrArg ((schemeStack Wsch).toSchPseudofunctor.map v.toLoc).toFunctor.obj h)) ≫ k := by
      intro X Y h Z k
      subst h
      simp
    have hcommT : ∀ {X Y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩} (h : X = Y),
        (tX.naturalityObjIso v.toLoc X).hom ≫
          eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (congrArg (tX.app ⟨b⟩).toFunctor.obj h)) =
        eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
            (congrArg ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj h)) ≫
          (tX.naturalityObjIso v.toLoc Y).hom := by
      intro X Y h
      subst h
      simp
    calc (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map (αc b.unop u).hom
        = (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map
            (eqToHom (congrArg (A0.app ⟨op b.unop⟩).toFunctor.obj
              (congrArg ULift.up (congrArg Discrete.mk
                (show u ≫ w = u ≫ (𝟙 V ≫ w) by simp)))) ≫
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op).obj cV).iso).hom ≫
                eqToHom (congrArg (tX.app ⟨op b.unop⟩).toFunctor.obj
                  (congrArg ULift.up (congrArg Discrete.mk
                    (show u ≫ (𝟙 V ≫ f) = u ≫ f by simp))))) := by
          rw [hαc]
      _ = eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (congrArg (A0.app ⟨op b.unop⟩).toFunctor.obj
              (congrArg ULift.up (congrArg Discrete.mk
                (show u ≫ w = u ≫ (𝟙 V ≫ w) by simp))))) ≫
          (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX u.op).obj cV).iso).hom ≫
            eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
              (congrArg (tX.app ⟨op b.unop⟩).toFunctor.obj
                (congrArg ULift.up (congrArg Discrete.mk
                  (show u ≫ (𝟙 V ≫ f) = u ≫ f by simp))))) := by
          erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map,
            eqToHom_map]
      _ = eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (congrArg (A0.app ⟨op b.unop⟩).toFunctor.obj
              (congrArg ULift.up (congrArg Discrete.mk
                (show u ≫ w = u ≫ (𝟙 V ≫ w) by simp))))) ≫
          (A0.naturalityObjIso v.toLoc (ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ w))))).inv ≫
            eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hf).symm ≫
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX (u.op ≫ v)).obj cV).iso).hom ≫
                eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hh) ≫
                  (tX.naturalityObjIso v.toLoc
                    (ULift.up.{u + 1} (Discrete.mk (u ≫ (𝟙 V ≫ f))))).hom ≫
                    eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
                      (congrArg (tX.app ⟨op b.unop⟩).toFunctor.obj
                        (congrArg ULift.up (congrArg Discrete.mk
                          (show u ≫ (𝟙 V ≫ f) = u ≫ f by simp))))) := by
          erw [← hcent, hcomp, Category.assoc, Category.assoc, Category.assoc, Category.assoc] <;> rfl
      _ = (A0.naturalityObjIso v.toLoc (ULift.up.{u + 1} (Discrete.mk (u ≫ w)))).inv ≫
            eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj
              (congrArg ((schemeStack Wsch).toSchPseudofunctor.map v.toLoc).toFunctor.obj
                (congrArg ULift.up (congrArg Discrete.mk
                  (show u ≫ w = u ≫ (𝟙 V ≫ w) by simp))))) ≫
            eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hf).symm ≫
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX (u.op ≫ v)).obj cV).iso).hom ≫
                eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hh) ≫
                  eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
                    (congrArg ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj
                      (congrArg ULift.up (congrArg Discrete.mk
                        (show u ≫ (𝟙 V ≫ f) = u ≫ f by simp))))) ≫
                    (tX.naturalityObjIso v.toLoc
                      (ULift.up.{u + 1} (Discrete.mk (u ≫ f)))).hom := by
          erw [hcommA (congrArg ULift.up (congrArg Discrete.mk
              (show u ≫ w = u ≫ (𝟙 V ≫ w) by simp))),
            hcommT (congrArg ULift.up (congrArg Discrete.mk
              (show u ≫ (𝟙 V ≫ f) = u ≫ f by simp)))] <;> rfl
      _ = (A0.naturalityObjIso v.toLoc (ULift.up.{u + 1} (Discrete.mk (u ≫ w)))).inv ≫
            eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj
              (congrArg ULift.up (congrArg Discrete.mk
                (show v.unop ≫ (u ≫ w) = (yoneda.obj V).map v u ≫ w by
                  simp [Category.assoc])))) ≫
            eqToHom (congrArg (A0.app ⟨op b'.unop⟩).toFunctor.obj
              (congrArg ULift.up (congrArg Discrete.mk
                (show (yoneda.obj V).map v u ≫ w = (yoneda.obj V).map v u ≫ (𝟙 V ≫ w) by
                  simp)))) ≫
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX
              ((yoneda.obj V).map v u).op).obj cV).iso).hom ≫
            eqToHom (congrArg (tX.app ⟨op b'.unop⟩).toFunctor.obj
              (congrArg ULift.up (congrArg Discrete.mk
                (show (yoneda.obj V).map v u ≫ (𝟙 V ≫ f) = (yoneda.obj V).map v u ≫ f by
                  simp)))) ≫
            eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
              (congrArg ULift.up (congrArg Discrete.mk
                (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
                  simp [Category.assoc])))) ≫
            (tX.naturalityObjIso v.toLoc (ULift.up.{u + 1} (Discrete.mk (u ≫ f)))).hom := by
          have hA1 : ∀ {D : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
              (h : (A0.app ⟨b'⟩).toFunctor.obj
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX (u.op ≫ v)).obj cV).fst ⟶ D),
              eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj
                  (congrArg ((schemeStack Wsch).toSchPseudofunctor.map v.toLoc).toFunctor.obj
                    (congrArg ULift.up (congrArg Discrete.mk
                      (show u ≫ w = u ≫ (𝟙 V ≫ w) by simp))))) ≫
                eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hf).symm ≫ h =
              eqToHom ((congrArg (A0.app ⟨b'⟩).toFunctor.obj
                  (congrArg ((schemeStack Wsch).toSchPseudofunctor.map v.toLoc).toFunctor.obj
                    (congrArg ULift.up (congrArg Discrete.mk
                      (show u ≫ w = u ≫ (𝟙 V ≫ w) by simp))))).trans
                (congrArg (A0.app ⟨b'⟩).toFunctor.obj hf).symm) ≫ h :=
            fun h => eqToHom_trans_assoc _ _ h
          have hT1 : ∀ {D : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
              (h : (tX.app ⟨b'⟩).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj
                  (ULift.up (Discrete.mk (u ≫ f)))) ⟶ D),
              eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hh) ≫
                eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
                  (congrArg ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj
                    (congrArg ULift.up (congrArg Discrete.mk
                      (show u ≫ (𝟙 V ≫ f) = u ≫ f by simp))))) ≫ h =
              eqToHom ((congrArg (tX.app ⟨b'⟩).toFunctor.obj hh).trans
                (congrArg (tX.app ⟨b'⟩).toFunctor.obj
                  (congrArg ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj
                    (congrArg ULift.up (congrArg Discrete.mk
                      (show u ≫ (𝟙 V ≫ f) = u ≫ f by simp)))))) ≫ h :=
            fun h => eqToHom_trans_assoc _ _ h
          have hA2 : ∀ {D : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
              (h : (A0.app ⟨b'⟩).toFunctor.obj
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX
                  ((yoneda.obj V).map v u).op).obj cV).fst ⟶ D),
              eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj
                  (congrArg ULift.up (congrArg Discrete.mk
                    (show v.unop ≫ (u ≫ w) = (yoneda.obj V).map v u ≫ w by
                      simp [Category.assoc])))) ≫
                eqToHom (congrArg (A0.app ⟨op b'.unop⟩).toFunctor.obj
                  (congrArg ULift.up (congrArg Discrete.mk
                    (show (yoneda.obj V).map v u ≫ w =
                      (yoneda.obj V).map v u ≫ (𝟙 V ≫ w) by simp)))) ≫ h =
              eqToHom ((congrArg (A0.app ⟨b'⟩).toFunctor.obj
                  (congrArg ULift.up (congrArg Discrete.mk
                    (show v.unop ≫ (u ≫ w) = (yoneda.obj V).map v u ≫ w by
                      simp [Category.assoc])))).trans
                (congrArg (A0.app ⟨op b'.unop⟩).toFunctor.obj
                  (congrArg ULift.up (congrArg Discrete.mk
                    (show (yoneda.obj V).map v u ≫ w =
                      (yoneda.obj V).map v u ≫ (𝟙 V ≫ w) by simp))))) ≫ h :=
            fun h => eqToHom_trans_assoc _ _ h
          have hT2 : ∀ {D : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
              (h : (tX.app ⟨b'⟩).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj
                  (ULift.up (Discrete.mk (u ≫ f)))) ⟶ D),
              eqToHom (congrArg (tX.app ⟨op b'.unop⟩).toFunctor.obj
                  (congrArg ULift.up (congrArg Discrete.mk
                    (show (yoneda.obj V).map v u ≫ (𝟙 V ≫ f) =
                      (yoneda.obj V).map v u ≫ f by simp)))) ≫
                eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
                  (congrArg ULift.up (congrArg Discrete.mk
                    (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
                      simp [Category.assoc])))) ≫ h =
              eqToHom ((congrArg (tX.app ⟨op b'.unop⟩).toFunctor.obj
                  (congrArg ULift.up (congrArg Discrete.mk
                    (show (yoneda.obj V).map v u ≫ (𝟙 V ≫ f) =
                      (yoneda.obj V).map v u ≫ f by simp)))).trans
                (congrArg (tX.app ⟨b'⟩).toFunctor.obj
                  (congrArg ULift.up (congrArg Discrete.mk
                    (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
                      simp [Category.assoc]))))) ≫ h :=
            fun h => eqToHom_trans_assoc _ _ h
          rw [hA1, hT1]
          refine Eq.trans ?_ (congrArg
              ((A0.naturalityObjIso v.toLoc
                (ULift.up.{u + 1} (Discrete.mk (u ≫ w)))).inv ≫ ·)
              (hA2 ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX
                    ((yoneda.obj V).map v u).op).obj cV).iso).hom ≫
                  eqToHom (congrArg (tX.app ⟨op b'.unop⟩).toFunctor.obj
                    (congrArg ULift.up (congrArg Discrete.mk
                      (show (yoneda.obj V).map v u ≫ (𝟙 V ≫ f) =
                        (yoneda.obj V).map v u ≫ f by simp)))) ≫
                  eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
                    (congrArg ULift.up (congrArg Discrete.mk
                      (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
                        simp [Category.assoc])))) ≫
                  (tX.naturalityObjIso v.toLoc
                    (ULift.up.{u + 1} (Discrete.mk (u ≫ f)))).hom)).symm)
          refine Eq.trans ?_ (congrArg (fun t =>
                (A0.naturalityObjIso v.toLoc
                    (ULift.up.{u + 1} (Discrete.mk (u ≫ w)))).inv ≫
                  eqToHom ((congrArg (A0.app ⟨b'⟩).toFunctor.obj
                      (congrArg ULift.up (congrArg Discrete.mk
                        (show v.unop ≫ (u ≫ w) = (yoneda.obj V).map v u ≫ w by
                          simp [Category.assoc])))).trans
                    (congrArg (A0.app ⟨op b'.unop⟩).toFunctor.obj
                      (congrArg ULift.up (congrArg Discrete.mk
                        (show (yoneda.obj V).map v u ≫ w =
                          (yoneda.obj V).map v u ≫ (𝟙 V ≫ w) by simp))))) ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX
                    ((yoneda.obj V).map v u).op).obj cV).iso.hom ≫ t)
              (hT2 (tX.naturalityObjIso v.toLoc
                (ULift.up.{u + 1} (Discrete.mk (u ≫ f)))).hom)).symm
          rfl
    have hαcdef : (αc b'.unop ((yoneda.obj V).map v u)).hom =
        eqToHom (congrArg (A0.app ⟨op b'.unop⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ w =
                (yoneda.obj V).map v u ≫ (𝟙 V ≫ w) by simp)))) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX
            ((yoneda.obj V).map v u).op).obj cV).iso.hom ≫
          eqToHom (congrArg (tX.app ⟨op b'.unop⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ (𝟙 V ≫ f) =
                (yoneda.obj V).map v u ≫ f by simp)))) := rfl
    rw [hαcdef]
    have hassoc1 : (eqToHom (congrArg (A0.app ⟨op b'.unop⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ w =
                (yoneda.obj V).map v u ≫ (𝟙 V ≫ w) by simp)))) ≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX
              ((yoneda.obj V).map v u).op).obj cV).iso.hom ≫
            eqToHom (congrArg (tX.app ⟨op b'.unop⟩).toFunctor.obj
              (congrArg ULift.up (congrArg Discrete.mk
                (show (yoneda.obj V).map v u ≫ (𝟙 V ≫ f) =
                  (yoneda.obj V).map v u ≫ f by simp)))))) ≫
        (eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
                simp [Category.assoc])))) ≫
          (tX.naturalityObjIso v.toLoc
            (ULift.up.{u + 1} (Discrete.mk (u ≫ f)))).hom) =
        eqToHom (congrArg (A0.app ⟨op b'.unop⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ w =
                (yoneda.obj V).map v u ≫ (𝟙 V ≫ w) by simp)))) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX
              ((yoneda.obj V).map v u).op).obj cV).iso.hom ≫
          eqToHom (congrArg (tX.app ⟨op b'.unop⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ (𝟙 V ≫ f) =
                (yoneda.obj V).map v u ≫ f by simp)))) ≫
          eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
                simp [Category.assoc])))) ≫
          (tX.naturalityObjIso v.toLoc
            (ULift.up.{u + 1} (Discrete.mk (u ≫ f)))).hom :=
      (Category.assoc
        (eqToHom (congrArg (A0.app ⟨op b'.unop⟩).toFunctor.obj
          (congrArg ULift.up (congrArg Discrete.mk
            (show (yoneda.obj V).map v u ≫ w =
              (yoneda.obj V).map v u ≫ (𝟙 V ≫ w) by simp)))))
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX
            ((yoneda.obj V).map v u).op).obj cV).iso.hom ≫
          eqToHom (congrArg (tX.app ⟨op b'.unop⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ (𝟙 V ≫ f) =
                (yoneda.obj V).map v u ≫ f by simp)))))
        (eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
                simp [Category.assoc])))) ≫
          (tX.naturalityObjIso v.toLoc
            (ULift.up.{u + 1} (Discrete.mk (u ≫ f)))).hom)).trans
      (congrArg
        (eqToHom (congrArg (A0.app ⟨op b'.unop⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ w =
                (yoneda.obj V).map v u ≫ (𝟙 V ≫ w) by simp)))) ≫ ·)
        (Category.assoc
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX
              ((yoneda.obj V).map v u).op).obj cV).iso.hom
          (eqToHom (congrArg (tX.app ⟨op b'.unop⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ (𝟙 V ≫ f) =
                (yoneda.obj V).map v u ≫ f by simp)))))
          (eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
              (congrArg ULift.up (congrArg Discrete.mk
                (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
                  simp [Category.assoc])))) ≫
            (tX.naturalityObjIso v.toLoc
              (ULift.up.{u + 1} (Discrete.mk (u ≫ f)))).hom)))
    exact congrArg (fun t =>
        (A0.naturalityObjIso v.toLoc
            (ULift.up.{u + 1} (Discrete.mk (u ≫ w)))).inv ≫
          eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj
            (congrArg ULift.up (congrArg Discrete.mk
              (show v.unop ≫ (u ≫ w) = (yoneda.obj V).map v u ≫ w by
                simp [Category.assoc])))) ≫ t) hassoc1.symm
  have hTrRestrict : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (u : (yoneda.obj V).obj b)
      (c : Limits.CategoricalPullback (A0.app ⟨b⟩).toFunctor (tX.app ⟨b⟩).toFunctor)
      (hc : c.snd = ULift.up (Discrete.mk (u ≫ f)))
      (hc' : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj c).snd =
        ULift.up (Discrete.mk ((yoneda.obj V).map v u ≫ f))),
      Nonempty (trObj b' ((yoneda.obj V).map v u)
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj c) hc' ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 A0 v).obj (trObj b u c hc)) := by
    intro b b' v u c hc hc'
    have hsndproof : ULift.up (Discrete.mk (((yoneda.obj V).map v u) ≫ w)) =
        ULift.up (Discrete.mk (v.unop ≫ (u ≫ w))) :=
      congrArg ULift.up (congrArg Discrete.mk (by simp [Category.assoc]))
    have hmapiso : (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.mapIso (αc b.unop u) =
        (A0.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ w)))).symm ≪≫
        eqToIso (congrArg (A0.app ⟨b'⟩).toFunctor.obj (congrArg ULift.up
          (congrArg Discrete.mk
            (show v.unop ≫ (u ≫ w) = (yoneda.obj V).map v u ≫ w by
              simp [Category.assoc])))) ≪≫
        αc b'.unop ((yoneda.obj V).map v u) ≪≫
        eqToIso (congrArg (tX.app ⟨b'⟩).toFunctor.obj (congrArg ULift.up
          (congrArg Discrete.mk
            (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
              simp [Category.assoc])))) ≪≫
        tX.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ f))) := by
      apply CategoryTheory.Iso.ext
      simp only [CategoryTheory.Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom,
        eqToIso.hom, Category.assoc]
      exact hαc_hom v u
    have key2 : (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map (αc b.unop u).inv =
        (eqToIso (congrArg (tX.app ⟨b'⟩).toFunctor.obj (congrArg ULift.up
          (congrArg Discrete.mk
            (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
              simp [Category.assoc])))) ≪≫
        tX.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ f)))).inv ≫
        (αc b'.unop ((yoneda.obj V).map v u)).inv ≫
        eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj (congrArg ULift.up
          (congrArg Discrete.mk
            (show (yoneda.obj V).map v u ≫ w = v.unop ≫ (u ≫ w) by
              simp [Category.assoc])))) ≫
        (A0.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ w)))).hom := by
      have h := congrArg CategoryTheory.Iso.inv hmapiso
      simp only [CategoryTheory.Functor.mapIso_inv, Iso.trans_inv, Iso.symm_inv,
        eqToIso.inv, Category.assoc] at h
      exact h
    have hnatT : ∀ {Z : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
        (k : (tX.app ⟨b'⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((yoneda.obj V).map v u ≫ f))) ⟶ Z),
        eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (congrArg (tX.app ⟨b⟩).toFunctor.obj hc)) ≫
          (tX.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ f)))).inv ≫ k =
        (tX.naturalityObjIso v.toLoc c.snd).inv ≫
          eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
            (congrArg ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj hc)) ≫
          k := by
      intro Z k
      have h := tX.naturalityObjIso_inv_naturality v.toLoc (eqToHom hc)
      erw [← eqToHom_map, ← eqToHom_map, ← Category.assoc, h, Category.assoc,
        eqToHom_map] <;> first
          | exact hc
          | exact congrArg ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj hc
          | exact congrArg (tX.app ⟨b⟩).toFunctor.obj hc
          | rfl
    have hcompT : ∀ {Z : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
        (k : (tX.app ⟨b'⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((yoneda.obj V).map v u ≫ f))) ⟶ Z),
        eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj
            (congrArg ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj hc)) ≫
          eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj (congrArg ULift.up
            (congrArg Discrete.mk
              (show v.unop ≫ (u ≫ f) = (yoneda.obj V).map v u ≫ f by
                simp [Category.assoc])))) ≫ k =
        eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hc') ≫ k := by
      intro Z k
      erw [← Category.assoc, eqToHom_trans] <;> rfl
    have keyk : ∀ {Z : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
        (k : (A0.app ⟨b'⟩).toFunctor.obj
          (ULift.up (Discrete.mk (v.unop ≫ (u ≫ w)))) ⟶ Z),
        eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (congrArg (tX.app ⟨b⟩).toFunctor.obj hc)) ≫
          (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map (αc b.unop u).inv ≫
          (A0.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ w)))).inv ≫ k =
        (tX.naturalityObjIso v.toLoc c.snd).inv ≫
          eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hc') ≫
          (αc b'.unop ((yoneda.obj V).map v u)).inv ≫
          eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hsndproof) ≫ k := by
      intro Z k
      erw [key2]
      erw [Iso.trans_inv, eqToIso.inv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      erw [hnatT, hcompT]
      erw [show (eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj (congrArg ULift.up
              (congrArg Discrete.mk
                (show (yoneda.obj V).map v u ≫ w = v.unop ≫ (u ≫ w) by
                  simp [Category.assoc])))) ≫
            (A0.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ w)))).hom) ≫
          (A0.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ w)))).inv ≫ k =
          eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj (congrArg ULift.up
            (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ w = v.unop ≫ (u ≫ w) by
                simp [Category.assoc])))) ≫ k from
          (Category.assoc _ _ _).trans (congrArg _ (Iso.hom_inv_id_assoc _ _))] <;> rfl
    have key : eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
          (congrArg (tX.app ⟨b⟩).toFunctor.obj hc)) ≫
        (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map (αc b.unop u).inv ≫
        (A0.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ w)))).inv =
      (tX.naturalityObjIso v.toLoc c.snd).inv ≫
        eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hc') ≫
        (αc b'.unop ((yoneda.obj V).map v u)).inv ≫
        eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hsndproof) := by
      have h := keyk (𝟙 _)
      erw [Category.comp_id, Category.comp_id] at h
      exact h
    refine ⟨Limits.CategoricalPullback.mkIso (eqToIso rfl) (eqToIso hsndproof) ?_⟩
    show (A0.app ⟨b'⟩).toFunctor.map (eqToIso rfl).hom ≫
        (TauCeti.Stack.twoFiberProduct.mapIso A0 A0 v (trObj b u c hc)).hom =
      ((TauCeti.Stack.twoFiberProduct.mapIso A0 tX v c).hom ≫
        eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hc') ≫
        (αc b'.unop ((yoneda.obj V).map v u)).inv) ≫
        (A0.app ⟨b'⟩).toFunctor.map
          (@eqToIso (↥((schemeStack Wsch).toSchPseudofunctor.obj ⟨b'⟩)) _ _ _
            hsndproof).hom
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom,
      TauCeti.Stack.twoFiberProduct.mapIso_hom]
    show (A0.app ⟨b'⟩).toFunctor.map (eqToIso rfl).hom ≫
        ((A0.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
          (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map
            (c.iso.hom ≫ eqToHom (congrArg (tX.app ⟨b⟩).toFunctor.obj hc) ≫
              (αc b.unop u).inv) ≫
          (A0.naturality v.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk (u ≫ w)))) =
      (((A0.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
          (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
          (tX.naturality v.toLoc).inv.toNatTrans.app c.snd) ≫
        eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hc') ≫
        (αc b'.unop ((yoneda.obj V).map v u)).inv) ≫
        (A0.app ⟨b'⟩).toFunctor.map
          (@eqToIso (↥((schemeStack Wsch).toSchPseudofunctor.obj ⟨b'⟩)) _ _ _
            hsndproof).hom
    simp only [← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      ← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_inv,
      eqToIso.hom, eqToHom_refl, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc]
    erw [← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_inv,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map]
    try erw [eqToIso.hom]
    erw [eqToHom_map, Category.assoc, Category.assoc, key] <;> rfl
  have hTrInvRestrict : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (u : (yoneda.obj V).obj b)
      (d : Limits.CategoricalPullback (A0.app ⟨b⟩).toFunctor (A0.app ⟨b⟩).toFunctor)
      (hd : d.snd = ULift.up (Discrete.mk (u ≫ w)))
      (hd' : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 A0 v).obj d).snd =
        ULift.up (Discrete.mk ((yoneda.obj V).map v u ≫ w))),
      Nonempty (trInv b' ((yoneda.obj V).map v u)
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 A0 v).obj d) hd' ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj (trInv b u d hd)) := by
    intro b b' v u d hd hd'
    have hsndproof : ULift.up (Discrete.mk (((yoneda.obj V).map v u) ≫ f)) =
        ULift.up (Discrete.mk (v.unop ≫ (u ≫ f))) :=
      congrArg ULift.up (congrArg Discrete.mk (by simp [Category.assoc]))
    have hnatA : ∀ {Z : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
        (k : (A0.app ⟨b'⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((yoneda.obj V).map v u ≫ w))) ⟶ Z),
        eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (congrArg (A0.app ⟨b⟩).toFunctor.obj hd)) ≫
          (A0.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ w)))).inv ≫ k =
        (A0.naturalityObjIso v.toLoc d.snd).inv ≫
          eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj
            (congrArg ((schemeStack Wsch).toSchPseudofunctor.map v.toLoc).toFunctor.obj hd)) ≫
          k := by
      intro Z k
      have h := A0.naturalityObjIso_inv_naturality v.toLoc (eqToHom hd)
      erw [← eqToHom_map, ← eqToHom_map, ← Category.assoc, h, Category.assoc,
        eqToHom_map] <;> first
          | exact hd
          | exact congrArg ((schemeStack Wsch).toSchPseudofunctor.map v.toLoc).toFunctor.obj hd
          | exact congrArg (A0.app ⟨b⟩).toFunctor.obj hd
          | rfl
    have hcompA : ∀ {Z : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
        (k : (A0.app ⟨b'⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((yoneda.obj V).map v u ≫ w))) ⟶ Z),
        eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj
            (congrArg ((schemeStack Wsch).toSchPseudofunctor.map v.toLoc).toFunctor.obj hd)) ≫
          eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj (congrArg ULift.up
            (congrArg Discrete.mk
              (show v.unop ≫ (u ≫ w) = (yoneda.obj V).map v u ≫ w by
                simp [Category.assoc])))) ≫ k =
        eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hd') ≫ k := by
      intro Z k
      erw [← Category.assoc, eqToHom_trans] <;> rfl
    have keyk : ∀ {Z : 𝒴.toSchPseudofunctor.obj ⟨b'⟩}
        (k : (tX.app ⟨b'⟩).toFunctor.obj
          (ULift.up (Discrete.mk (v.unop ≫ (u ≫ f)))) ⟶ Z),
        eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (congrArg (A0.app ⟨b⟩).toFunctor.obj hd)) ≫
          (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map (αc b.unop u).hom ≫
          (tX.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ f)))).inv ≫ k =
        (A0.naturalityObjIso v.toLoc d.snd).inv ≫
          eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hd') ≫
          (αc b'.unop ((yoneda.obj V).map v u)).hom ≫
          eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hsndproof) ≫ k := by
      intro Z k
      erw [hαc_hom v u]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      erw [hnatA, hcompA]
      erw [show (eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj (congrArg ULift.up
              (congrArg Discrete.mk
                (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
                  simp [Category.assoc])))) ≫
            (tX.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ f)))).hom) ≫
          (tX.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ f)))).inv ≫ k =
          eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj (congrArg ULift.up
            (congrArg Discrete.mk
              (show (yoneda.obj V).map v u ≫ f = v.unop ≫ (u ≫ f) by
                simp [Category.assoc])))) ≫ k from
          (Category.assoc _ _ _).trans (congrArg _ (Iso.hom_inv_id_assoc _ _))]<;>rfl
    have key : eqToHom (congrArg (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.obj
          (congrArg (A0.app ⟨b⟩).toFunctor.obj hd)) ≫
        (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map (αc b.unop u).hom ≫
        (tX.naturalityObjIso v.toLoc (ULift.up (Discrete.mk (u ≫ f)))).inv =
      (A0.naturalityObjIso v.toLoc d.snd).inv ≫
        eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hd') ≫
        (αc b'.unop ((yoneda.obj V).map v u)).hom ≫
        eqToHom (congrArg (tX.app ⟨b'⟩).toFunctor.obj hsndproof) := by
      have h := keyk (𝟙 _)
      erw [Category.comp_id, Category.comp_id] at h
      exact h
    refine ⟨Limits.CategoricalPullback.mkIso (eqToIso rfl) (eqToIso hsndproof) ?_⟩
    show (A0.app ⟨b'⟩).toFunctor.map (eqToIso rfl).hom ≫
        (TauCeti.Stack.twoFiberProduct.mapIso A0 tX v (trInv b u d hd)).hom =
      ((TauCeti.Stack.twoFiberProduct.mapIso A0 A0 v d).hom ≫
        eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hd') ≫
        (αc b'.unop ((yoneda.obj V).map v u)).hom) ≫
        (tX.app ⟨b'⟩).toFunctor.map
          (@eqToIso (↥((schemeStack T).toSchPseudofunctor.obj ⟨b'⟩)) _ _ _
            hsndproof).hom
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom,
      TauCeti.Stack.twoFiberProduct.mapIso_hom]
    show (A0.app ⟨b'⟩).toFunctor.map (eqToIso rfl).hom ≫
        ((A0.naturality v.toLoc).hom.toNatTrans.app d.fst ≫
          (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map
            (d.iso.hom ≫ eqToHom (congrArg (A0.app ⟨b⟩).toFunctor.obj hd) ≫
              (αc b.unop u).hom) ≫
          (tX.naturality v.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk (u ≫ f)))) =
      (((A0.naturality v.toLoc).hom.toNatTrans.app d.fst ≫
          (𝒴.toSchPseudofunctor.map v.toLoc).toFunctor.map d.iso.hom ≫
          (A0.naturality v.toLoc).inv.toNatTrans.app d.snd) ≫
        eqToHom (congrArg (A0.app ⟨b'⟩).toFunctor.obj hd') ≫
        (αc b'.unop ((yoneda.obj V).map v u)).hom) ≫
        (tX.app ⟨b'⟩).toFunctor.map
          (@eqToIso (↥((schemeStack T).toSchPseudofunctor.obj ⟨b'⟩)) _ _ _
            hsndproof).hom
    simp only [← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      ← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_inv,
      eqToIso.hom, eqToHom_refl, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc]
    erw [← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_inv,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map]
    try erw [eqToIso.hom]
    erw [eqToHom_map, Category.assoc, Category.assoc, key] <;> rfl
  have hSndChosen : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (Limits.pullback πP (yoneda.map f)).obj b),
      (coproductFibreObjOfIsoClass A0 tX
        ((Limits.pullback.fst πP (yoneda.map f)).app b z)).snd =
        ULift.up (Discrete.mk (((Limits.pullback.snd πP (yoneda.map f)).app b z) ≫ f)) := by
    intro b z
    have hz : πP.app b ((Limits.pullback.fst πP (yoneda.map f)).app b z) =
        (yoneda.map f).app b ((Limits.pullback.snd πP (yoneda.map f)).app b z) := by
      have hcond : ((Limits.pullback.fst πP (yoneda.map f) ≫ πP).app b) z =
          ((Limits.pullback.snd πP (yoneda.map f) ≫ yoneda.map f).app b) z := by
        rw [Limits.pullback.condition]
      simpa only [NatTrans.comp_app, types_comp_apply] using hcond
    rw [hπP] at hz
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
    rw [hz]
    rfl
  have hSndObjOf : ∀ (b : Scheme.{u}ᵒᵖ)
      (r : (Limits.pullback RrepSelf.toBase (yoneda.map w)).obj b),
      (RrepSelf.objOf ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r)).snd =
        ULift.up (Discrete.mk
          (((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r) ≫ w)) := by
    intro b r
    have hz : RrepSelf.toBase.app b
        ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r) =
        (yoneda.map w).app b
          ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r) := by
      have hcond : ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w) ≫
            RrepSelf.toBase).app b) r =
          ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w) ≫ yoneda.map w).app b) r := by
        rw [Limits.pullback.condition]
      simpa only [NatTrans.comp_app, types_comp_apply] using hcond
    rw [SpaceRep.toBase_app] at hz
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Wsch) b).injective
    rw [hz]
    rfl
  let φ₁ : Limits.pullback πP (yoneda.map f) ⟶ RrepSelf.space :=
    { app := fun b => TypeCat.ofHom fun z => RrepSelf.pointOf (trObj b
        ((Limits.pullback.snd πP (yoneda.map f)).app b z)
        (coproductFibreObjOfIsoClass A0 tX ((Limits.pullback.fst πP (yoneda.map f)).app b z))
        (hSndChosen b z))
      naturality := by
        intro b b' v
        ext z
        have hfstcomp : (Limits.pullback.fst πP (yoneda.map f)).app b'
            ((Limits.pullback πP (yoneda.map f)).map v z) =
            (coproductFibreIsoPresheaf A0 tX).map v
              ((Limits.pullback.fst πP (yoneda.map f)).app b z) :=
          ConcreteCategory.congr_hom
            ((Limits.pullback.fst πP (yoneda.map f)).naturality v) z
        have hsndcomp : (Limits.pullback.snd πP (yoneda.map f)).app b'
            ((Limits.pullback πP (yoneda.map f)).map v z) =
            (yoneda.obj V).map v ((Limits.pullback.snd πP (yoneda.map f)).app b z) :=
          ConcreteCategory.congr_hom
            ((Limits.pullback.snd πP (yoneda.map f)).naturality v) z
        show RrepSelf.pointOf (trObj b'
            ((Limits.pullback.snd πP (yoneda.map f)).app b'
              ((Limits.pullback πP (yoneda.map f)).map v z))
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b'
                ((Limits.pullback πP (yoneda.map f)).map v z))) (hSndChosen b' _)) =
          RrepSelf.space.map v (RrepSelf.pointOf (trObj b
            ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z)))
        have hrestrict : RrepSelf.space.map v (RrepSelf.pointOf (trObj b
            ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z))) =
          RrepSelf.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 A0 v).obj (trObj b
            ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z))) := by
          have e1 : Nonempty (RrepSelf.objOf (RrepSelf.pointOf (trObj b
                ((Limits.pullback.snd πP (yoneda.map f)).app b z)
                (coproductFibreObjOfIsoClass A0 tX
                  ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z))) ≅
              trObj b ((Limits.pullback.snd πP (yoneda.map f)).app b z)
                (coproductFibreObjOfIsoClass A0 tX
                  ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z)) :=
            (RrepSelf.pointOf_eq_iff).mp (RrepSelf.pointOf_objOf _)
          obtain ⟨e1⟩ := e1
          have eR : RrepSelf.objOf (RrepSelf.space.map v (RrepSelf.pointOf (trObj b
                ((Limits.pullback.snd πP (yoneda.map f)).app b z)
                (coproductFibreObjOfIsoClass A0 tX
                  ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z)))) ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 A0 v).obj
                (RrepSelf.objOf (RrepSelf.pointOf (trObj b
                  ((Limits.pullback.snd πP (yoneda.map f)).app b z)
                  (coproductFibreObjOfIsoClass A0 tX
                    ((Limits.pullback.fst πP (yoneda.map f)).app b z))
                  (hSndChosen b z)))) :=
            (RrepSelf.naturality v).app (ULift.up (Discrete.mk (RrepSelf.pointOf (trObj b
              ((Limits.pullback.snd πP (yoneda.map f)).app b z)
              (coproductFibreObjOfIsoClass A0 tX
                ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z)))))
          rw [← RrepSelf.pointOf_objOf (RrepSelf.space.map v (RrepSelf.pointOf (trObj b
              ((Limits.pullback.snd πP (yoneda.map f)).app b z)
              (coproductFibreObjOfIsoClass A0 tX
                ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z))))]
          exact (RrepSelf.pointOf_eq_iff).mpr
            ⟨eR ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 A0 v).mapIso e1⟩
        rw [hrestrict]
        apply (RrepSelf.pointOf_eq_iff).mpr
        have e0 : Nonempty ((coproductFibreObjOfIsoClass A0 tX
            ((coproductFibreIsoPresheaf A0 tX).map v
              ((Limits.pullback.fst πP (yoneda.map f)).app b z))) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj
              (coproductFibreObjOfIsoClass A0 tX
                ((Limits.pullback.fst πP (yoneda.map f)).app b z))) := by
          apply (isoClass_eq_iff (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v) (fun b => twoFibreProductMapId A0 tX b) (fun {b₀ b₁ b₂} v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)).mp
          calc isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
                (fun b => twoFibreProductMapId A0 tX b)
                (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
                (coproductFibreObjOfIsoClass A0 tX
                  ((coproductFibreIsoPresheaf A0 tX).map v
                    ((Limits.pullback.fst πP (yoneda.map f)).app b z)))
              = (coproductFibreIsoPresheaf A0 tX).map v
                  ((Limits.pullback.fst πP (yoneda.map f)).app b z) :=
              isoClass_coproductFibreObjOfIsoClass A0 tX _
            _ = (coproductFibreIsoPresheaf A0 tX).map v
                  (isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
                    (fun b => twoFibreProductMapId A0 tX b)
                    (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
                    (coproductFibreObjOfIsoClass A0 tX
                      ((Limits.pullback.fst πP (yoneda.map f)).app b z))) := by
              rw [isoClass_coproductFibreObjOfIsoClass]
            _ = isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
                  (fun b => twoFibreProductMapId A0 tX b)
                  (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj
                    (coproductFibreObjOfIsoClass A0 tX
                      ((Limits.pullback.fst πP (yoneda.map f)).app b z))) :=
              map_coproductFibreObjOfIsoClass A0 tX v _
        obtain ⟨e0⟩ := e0
        have key : ∀ u' : (yoneda.obj V).obj b',
            u' = (yoneda.obj V).map v ((Limits.pullback.snd πP (yoneda.map f)).app b z) →
            ∀ (hc1' : (coproductFibreObjOfIsoClass A0 tX
                ((Limits.pullback.fst πP (yoneda.map f)).app b'
                  ((Limits.pullback πP (yoneda.map f)).map v z))).snd =
              ULift.up (Discrete.mk (u' ≫ f))),
            Nonempty (trObj b' u' (coproductFibreObjOfIsoClass A0 tX
                ((Limits.pullback.fst πP (yoneda.map f)).app b'
                  ((Limits.pullback πP (yoneda.map f)).map v z))) hc1' ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 A0 v).obj (trObj b
                ((Limits.pullback.snd πP (yoneda.map f)).app b z)
                (coproductFibreObjOfIsoClass A0 tX
                  ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z))) := by
          intro u' hu' hc1'
          subst hu'
          have e0' : (coproductFibreObjOfIsoClass A0 tX
                ((Limits.pullback.fst πP (yoneda.map f)).app b'
                  ((Limits.pullback πP (yoneda.map f)).map v z))) ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj
                (coproductFibreObjOfIsoClass A0 tX
                  ((Limits.pullback.fst πP (yoneda.map f)).app b z)) :=
            eqToIso (congrArg (coproductFibreObjOfIsoClass A0 tX) hfstcomp) ≪≫ e0
          have hc2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj
              (coproductFibreObjOfIsoClass A0 tX
                ((Limits.pullback.fst πP (yoneda.map f)).app b z))).snd =
              ULift.up (Discrete.mk (((yoneda.obj V).map v
                ((Limits.pullback.snd πP (yoneda.map f)).app b z)) ≫ f)) :=
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').injective
              (Pseudofunctor.ofPresheaf.eq_of_hom e0'.hom.snd)).symm.trans hc1'
          obtain ⟨e1⟩ := hTrFun hc1' hc2 e0'
          obtain ⟨e2⟩ := hTrRestrict v ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z) hc2
          exact ⟨e1 ≪≫ e2⟩
        exact key _ hsndcomp (hSndChosen b' ((Limits.pullback πP (yoneda.map f)).map v z)) }
  let ψ₁ : Limits.pullback RrepSelf.toBase (yoneda.map w) ⟶
      coproductFibreIsoPresheaf A0 tX :=
    { app := fun b => TypeCat.ofHom fun r => isoClass
        (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
        (fun b => twoFibreProductMapId A0 tX b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
        (trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
          (RrepSelf.objOf ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
          (hSndObjOf b r))
      naturality := by
        intro b b' v
        ext r
        have hfstcomp : (Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b'
            ((Limits.pullback RrepSelf.toBase (yoneda.map w)).map v r) =
            RrepSelf.space.map v
              ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r) :=
          ConcreteCategory.congr_hom
            ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).naturality v) r
        have hsndcomp : (Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b'
            ((Limits.pullback RrepSelf.toBase (yoneda.map w)).map v r) =
            (yoneda.obj V).map v
              ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r) :=
          ConcreteCategory.congr_hom
            ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).naturality v) r
        show isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
            (fun b => twoFibreProductMapId A0 tX b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
            (trInv b' ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b'
                ((Limits.pullback RrepSelf.toBase (yoneda.map w)).map v r))
              (RrepSelf.objOf
                ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b'
                  ((Limits.pullback RrepSelf.toBase (yoneda.map w)).map v r)))
              (hSndObjOf b' _)) =
          (coproductFibreIsoPresheaf A0 tX).map v (isoClass
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
            (fun b => twoFibreProductMapId A0 tX b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
            (trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
              (RrepSelf.objOf
                ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
              (hSndObjOf b r)))
        rw [map_isoClass]
        apply (isoClass_eq_iff _ _ _).mpr
        have eR : RrepSelf.objOf (RrepSelf.space.map v
            ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r)) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 A0 v).obj
              (RrepSelf.objOf
                ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r)) :=
          (RrepSelf.naturality v).app
            (ULift.up (Discrete.mk
              ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r)))
        have key : ∀ (u' : (yoneda.obj V).obj b') (s' : RrepSelf.space.obj b'),
            u' = (yoneda.obj V).map v
              ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r) →
            s' = RrepSelf.space.map v
              ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r) →
            ∀ (hd1' : (RrepSelf.objOf s').snd =
              ULift.up (Discrete.mk (u' ≫ w))),
            Nonempty (trInv b' u' (RrepSelf.objOf s') hd1' ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v).obj (trInv b
                ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
                (RrepSelf.objOf
                  ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
                (hSndObjOf b r))) := by
          intro u' s' hu' hs' hd1'
          subst hu'
          subst hs'
          have hd2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 A0 v).obj
              (RrepSelf.objOf
                ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))).snd =
              ULift.up (Discrete.mk (((yoneda.obj V).map v
                ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)) ≫ w)) :=
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Wsch) b').injective
              (Pseudofunctor.ofPresheaf.eq_of_hom eR.hom.snd)).symm.trans hd1'
          obtain ⟨e1⟩ := hTrInvFun hd1' hd2 eR
          obtain ⟨e2⟩ := hTrInvRestrict v
            ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
            (RrepSelf.objOf
              ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
            (hSndObjOf b r) hd2
          exact ⟨e1 ≪≫ e2⟩
        exact key _ _ hsndcomp hfstcomp
          (hSndObjOf b' ((Limits.pullback RrepSelf.toBase (yoneda.map w)).map v r)) }
  let φ : Limits.pullback πP (yoneda.map f) ⟶
      Limits.pullback RrepSelf.toBase (yoneda.map w) :=
    Limits.pullback.lift φ₁ (Limits.pullback.snd πP (yoneda.map f)) (by
      ext b z
      simp only [NatTrans.comp_app, types_comp_apply]
      show RrepSelf.toBase.app b (RrepSelf.pointOf (trObj b
          ((Limits.pullback.snd πP (yoneda.map f)).app b z)
          (coproductFibreObjOfIsoClass A0 tX
            ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z))) =
        (yoneda.map w).app b ((Limits.pullback.snd πP (yoneda.map f)).app b z)
      rw [SpaceRep.toBase_app]
      have e1 : Nonempty (RrepSelf.objOf (RrepSelf.pointOf (trObj b
            ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z))) ≅
          trObj b ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z)) :=
        (RrepSelf.pointOf_eq_iff).mp (RrepSelf.pointOf_objOf _)
      obtain ⟨e1⟩ := e1
      have hsnd : (RrepSelf.objOf (RrepSelf.pointOf (trObj b
            ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z)))).snd =
          ULift.up (Discrete.mk
            (((Limits.pullback.snd πP (yoneda.map f)).app b z) ≫ w)) :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Wsch) b).injective
          (Pseudofunctor.ofPresheaf.eq_of_hom e1.hom.snd)
      rw [hsnd]
      rfl)
  let ψ : Limits.pullback RrepSelf.toBase (yoneda.map w) ⟶
      Limits.pullback πP (yoneda.map f) :=
    Limits.pullback.lift ψ₁ (Limits.pullback.snd RrepSelf.toBase (yoneda.map w)) (by
      ext b r
      simp only [NatTrans.comp_app, types_comp_apply]
      show πP.app b (isoClass
          (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
          (fun b => twoFibreProductMapId A0 tX b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
          (trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
            (RrepSelf.objOf
              ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
            (hSndObjOf b r))) =
        (yoneda.map f).app b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
      rw [hπP]
      have e2 : Nonempty (coproductFibreObjOfIsoClass A0 tX (isoClass
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
            (fun b => twoFibreProductMapId A0 tX b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
            (trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
              (RrepSelf.objOf
                ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
              (hSndObjOf b r))) ≅
          trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
            (RrepSelf.objOf
              ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
            (hSndObjOf b r)) :=
        (isoClass_eq_iff _ _ _).mp (isoClass_coproductFibreObjOfIsoClass A0 tX _)
      obtain ⟨e2⟩ := e2
      have hsnd : (coproductFibreObjOfIsoClass A0 tX (isoClass
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
            (fun b => twoFibreProductMapId A0 tX b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
            (trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
              (RrepSelf.objOf
                ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
              (hSndObjOf b r)))).snd =
          ULift.up (Discrete.mk
            (((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r) ≫ f)) :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
          (Pseudofunctor.ofPresheaf.eq_of_hom e2.hom.snd)
      rw [hsnd]
      rfl)
  have hφfst : ∀ (b : Scheme.{u}ᵒᵖ) (z : (Limits.pullback πP (yoneda.map f)).obj b),
      (Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b (φ.app b z) = φ₁.app b z :=
    fun b z => by
      have hfstφ : φ ≫ Limits.pullback.fst RrepSelf.toBase (yoneda.map w) = φ₁ :=
        Limits.pullback.lift_fst φ₁ (Limits.pullback.snd πP (yoneda.map f)) _
      exact ConcreteCategory.congr_hom (congrArg
        (fun α : Limits.pullback πP (yoneda.map f) ⟶ RrepSelf.space => α.app b) hfstφ) z
  have hφsnd : ∀ (b : Scheme.{u}ᵒᵖ) (z : (Limits.pullback πP (yoneda.map f)).obj b),
      (Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b (φ.app b z) =
        (Limits.pullback.snd πP (yoneda.map f)).app b z :=
    fun b z => by
      have hsndφ : φ ≫ Limits.pullback.snd RrepSelf.toBase (yoneda.map w) =
          Limits.pullback.snd πP (yoneda.map f) :=
        Limits.pullback.lift_snd φ₁ (Limits.pullback.snd πP (yoneda.map f)) _
      exact ConcreteCategory.congr_hom (congrArg
        (fun α : Limits.pullback πP (yoneda.map f) ⟶ yoneda.obj V => α.app b) hsndφ) z
  have hψfst : ∀ (b : Scheme.{u}ᵒᵖ)
      (r : (Limits.pullback RrepSelf.toBase (yoneda.map w)).obj b),
      (Limits.pullback.fst πP (yoneda.map f)).app b (ψ.app b r) = ψ₁.app b r :=
    fun b r => by
      have hfstψ : ψ ≫ Limits.pullback.fst πP (yoneda.map f) = ψ₁ :=
        Limits.pullback.lift_fst ψ₁ (Limits.pullback.snd RrepSelf.toBase (yoneda.map w)) _
      exact ConcreteCategory.congr_hom (congrArg
        (fun α : Limits.pullback RrepSelf.toBase (yoneda.map w) ⟶
          coproductFibreIsoPresheaf A0 tX => α.app b) hfstψ) r
  have hψsnd : ∀ (b : Scheme.{u}ᵒᵖ)
      (r : (Limits.pullback RrepSelf.toBase (yoneda.map w)).obj b),
      (Limits.pullback.snd πP (yoneda.map f)).app b (ψ.app b r) =
        (Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r :=
    fun b r => by
      have hsndψ : ψ ≫ Limits.pullback.snd πP (yoneda.map f) =
          Limits.pullback.snd RrepSelf.toBase (yoneda.map w) :=
        Limits.pullback.lift_snd ψ₁ (Limits.pullback.snd RrepSelf.toBase (yoneda.map w)) _
      exact ConcreteCategory.congr_hom (congrArg
        (fun α : Limits.pullback RrepSelf.toBase (yoneda.map w) ⟶ yoneda.obj V => α.app b)
        hsndψ) r
  have hφψ : φ ≫ ψ = 𝟙 (Limits.pullback πP (yoneda.map f)) := by
    apply Limits.pullback.hom_ext
    · ext b z
      show (Limits.pullback.fst πP (yoneda.map f)).app b (ψ.app b (φ.app b z)) =
          (Limits.pullback.fst πP (yoneda.map f)).app b z
      rw [hψfst]
      show isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
          (fun b => twoFibreProductMapId A0 tX b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
          (trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b (φ.app b z))
            (RrepSelf.objOf
              ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b (φ.app b z)))
            (hSndObjOf b (φ.app b z))) =
        (Limits.pullback.fst πP (yoneda.map f)).app b z
      simp only [hφsnd, hφfst]
      show isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
          (fun b => twoFibreProductMapId A0 tX b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
          (trInv b ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (RrepSelf.objOf (RrepSelf.pointOf (trObj b
              ((Limits.pullback.snd πP (yoneda.map f)).app b z)
              (coproductFibreObjOfIsoClass A0 tX
                ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z))))
            (by
              have e1 : Nonempty (RrepSelf.objOf (RrepSelf.pointOf (trObj b
                    ((Limits.pullback.snd πP (yoneda.map f)).app b z)
                    (coproductFibreObjOfIsoClass A0 tX
                      ((Limits.pullback.fst πP (yoneda.map f)).app b z))
                    (hSndChosen b z))) ≅
                  trObj b ((Limits.pullback.snd πP (yoneda.map f)).app b z)
                    (coproductFibreObjOfIsoClass A0 tX
                      ((Limits.pullback.fst πP (yoneda.map f)).app b z))
                    (hSndChosen b z)) :=
                (RrepSelf.pointOf_eq_iff).mp (RrepSelf.pointOf_objOf _)
              obtain ⟨e1⟩ := e1
              exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Wsch) b).injective
                (Pseudofunctor.ofPresheaf.eq_of_hom e1.hom.snd))) =
        (Limits.pullback.fst πP (yoneda.map f)).app b z
      conv_rhs => rw [← isoClass_coproductFibreObjOfIsoClass A0 tX
        ((Limits.pullback.fst πP (yoneda.map f)).app b z)]
      apply (isoClass_eq_iff _ _ _).mpr
      have e1 : Nonempty (RrepSelf.objOf (RrepSelf.pointOf (trObj b
            ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z))) ≅
          trObj b ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z)) :=
        (RrepSelf.pointOf_eq_iff).mp (RrepSelf.pointOf_objOf _)
      obtain ⟨e1⟩ := e1
      have hd1 : (RrepSelf.objOf (RrepSelf.pointOf (trObj b
            ((Limits.pullback.snd πP (yoneda.map f)).app b z)
            (coproductFibreObjOfIsoClass A0 tX
              ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z)))).snd =
          ULift.up (Discrete.mk
            (((Limits.pullback.snd πP (yoneda.map f)).app b z) ≫ w)) :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Wsch) b).injective
          (Pseudofunctor.ofPresheaf.eq_of_hom e1.hom.snd)
      obtain ⟨e2⟩ := hTrInvFun hd1 rfl e1
      obtain ⟨e3⟩ := hTrInvTr
        (coproductFibreObjOfIsoClass A0 tX
          ((Limits.pullback.fst πP (yoneda.map f)).app b z)) (hSndChosen b z)
      exact ⟨e2 ≪≫ e3⟩
    · ext b z
      show (Limits.pullback.snd πP (yoneda.map f)).app b (ψ.app b (φ.app b z)) =
          (Limits.pullback.snd πP (yoneda.map f)).app b z
      rw [hψsnd, hφsnd]
  have hψφ : ψ ≫ φ = 𝟙 (Limits.pullback RrepSelf.toBase (yoneda.map w)) := by
    apply Limits.pullback.hom_ext
    · ext b r
      show (Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b (φ.app b (ψ.app b r)) =
          (Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r
      rw [hφfst]
      show RrepSelf.pointOf (trObj b
          ((Limits.pullback.snd πP (yoneda.map f)).app b (ψ.app b r))
          (coproductFibreObjOfIsoClass A0 tX
            ((Limits.pullback.fst πP (yoneda.map f)).app b (ψ.app b r)))
          (hSndChosen b (ψ.app b r))) =
        (Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r
      simp only [hψsnd, hψfst]
      show RrepSelf.pointOf (trObj b
          ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
          (coproductFibreObjOfIsoClass A0 tX (isoClass
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
            (fun b => twoFibreProductMapId A0 tX b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
            (trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
              (RrepSelf.objOf
                ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
              (hSndObjOf b r))))
          (by
            have e2 : Nonempty (coproductFibreObjOfIsoClass A0 tX (isoClass
                  (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
                  (fun b => twoFibreProductMapId A0 tX b)
                  (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
                  (trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
                    (RrepSelf.objOf
                      ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
                    (hSndObjOf b r))) ≅
                trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
                  (RrepSelf.objOf
                    ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
                  (hSndObjOf b r)) :=
              (isoClass_eq_iff _ _ _).mp (isoClass_coproductFibreObjOfIsoClass A0 tX _)
            obtain ⟨e2⟩ := e2
            exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
              (Pseudofunctor.ofPresheaf.eq_of_hom e2.hom.snd))) =
        (Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r
      conv_rhs => rw [← RrepSelf.pointOf_objOf
        ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r)]
      apply (RrepSelf.pointOf_eq_iff).mpr
      have e2 : Nonempty (coproductFibreObjOfIsoClass A0 tX (isoClass
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
            (fun b => twoFibreProductMapId A0 tX b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
            (trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
              (RrepSelf.objOf
                ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
              (hSndObjOf b r))) ≅
          trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
            (RrepSelf.objOf
              ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
            (hSndObjOf b r)) :=
        (isoClass_eq_iff _ _ _).mp (isoClass_coproductFibreObjOfIsoClass A0 tX _)
      obtain ⟨e2⟩ := e2
      have hc1 : (coproductFibreObjOfIsoClass A0 tX (isoClass
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A0 tX v)
            (fun b => twoFibreProductMapId A0 tX b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso A0 tX v w (v ≫ w) rfl)
            (trInv b ((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r)
              (RrepSelf.objOf
                ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r))
              (hSndObjOf b r)))).snd =
          ULift.up (Discrete.mk
            (((Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r) ≫ f)) :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
          (Pseudofunctor.ofPresheaf.eq_of_hom e2.hom.snd)
      obtain ⟨e3⟩ := hTrFun hc1 rfl e2
      obtain ⟨e4⟩ := hTrTrInv
        (RrepSelf.objOf
          ((Limits.pullback.fst RrepSelf.toBase (yoneda.map w)).app b r)) (hSndObjOf b r)
      exact ⟨e3 ≪≫ e4⟩
    · ext b r
      show (Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b (φ.app b (ψ.app b r)) =
          (Limits.pullback.snd RrepSelf.toBase (yoneda.map w)).app b r
      rw [hφsnd, hψsnd]
  refine ⟨⟨φ, ψ, hφψ, hψφ⟩, ?_⟩
  exact Limits.pullback.lift_snd φ₁ (Limits.pullback.snd πP (yoneda.map f)) _

private theorem holdsViaSome_smooth_of_pullback_iso {𝒴 : StackInGroupoids.{u}}
    {Wsch T : Scheme.{u}}
    (A0 : (schemeStack Wsch).toSchPseudofunctor.StrongTrans 𝒴.toSchPseudofunctor)
    (tX : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒴.toSchPseudofunctor)
    (πP : coproductFibreIsoPresheaf A0 tX ⟶ yoneda.obj T)
    (hP : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
      (coproductFibreIsoPresheaf A0 tX))
    (RrepSelf : SpaceRep A0 A0) {R : SchemePresheaf.{u}} (eR : RrepSelf.space ≅ R)
    (tR : R ⟶ yoneda.obj Wsch) (hsmT : HoldsViaSome @Smooth tR)
    (htoBase : RrepSelf.toBase = eR.hom ≫ tR)
    {ι : Type (u + 1)} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T) (w : ∀ i, U i ⟶ Wsch)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (hiso : ∀ i, ∃ e : Limits.pullback πP (yoneda.map (f i)) ≅
        Limits.pullback RrepSelf.toBase (yoneda.map (w i)),
      e.hom ≫ Limits.pullback.snd RrepSelf.toBase (yoneda.map (w i)) =
        Limits.pullback.snd πP (yoneda.map (f i))) :
    HoldsViaSome @Smooth πP := by
  obtain ⟨β, hβ⟩ := hsmT
  have hsmToBase : HoldsViaSome @Smooth RrepSelf.toBase := by
    refine ⟨⟨β.U, β.a ≫ eR.inv, β.isEtaleAtlas.comp_iso eR.symm⟩, ?_⟩
    have hcomp : (β.a ≫ eR.inv) ≫ RrepSelf.toBase = β.a ≫ tR := by
      rw [htoBase]
      simp [Category.assoc]
    rw [hcomp]
    exact hβ
  have hsmBase : ∀ i, HoldsViaSome @Smooth
      (Limits.pullback.snd RrepSelf.toBase (yoneda.map (w i))) :=
    fun i => space_base_change IsSpaceProperty.smooth hsmToBase (w i)
  have hsmLHS : ∀ i, HoldsViaSome @Smooth
      (Limits.pullback.snd πP (yoneda.map (f i))) := by
    intro i
    obtain ⟨e, he⟩ := hiso i
    obtain ⟨γ, hγ⟩ := hsmBase i
    refine ⟨⟨γ.U, γ.a ≫ e.inv, γ.isEtaleAtlas.comp_iso e.symm⟩, ?_⟩
    have hcomp : (γ.a ≫ e.inv) ≫ Limits.pullback.snd πP (yoneda.map (f i)) =
        γ.a ≫ Limits.pullback.snd RrepSelf.toBase (yoneda.map (w i)) := by
      rw [← he]
      simp [Category.assoc]
    rw [hcomp]
    exact hγ
  have hkey : ∀ (α : EtalePresentation (coproductFibreIsoPresheaf A0 tX)) (i : ι),
      Smooth (Limits.pullback.snd (yoneda.preimage (α.a ≫ πP)) (f i)) := by
    intro α i
    set g : α.U ⟶ T := yoneda.preimage (α.a ≫ πP) with hgdef
    have hg : yoneda.map g = α.a ≫ πP := yoneda.map_preimage _
    have hLHSalg : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
        (Limits.pullback πP (yoneda.map (f i))) :=
      isAlgebraicSpace_pullback πP (yoneda.map (f i)) hP
        (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _)
        (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _)
    let e₁ : yoneda.obj (Limits.pullback g (f i)) ≅
        Limits.pullback (yoneda.map g) (yoneda.map (f i)) :=
      Limits.PreservesPullback.iso yoneda g (f i)
    let eα : yoneda.obj (Limits.pullback g (f i)) ≅
        Limits.pullback α.a (Limits.pullback.fst πP (yoneda.map (f i))) :=
      e₁ ≪≫ Limits.pullback.congrHom hg rfl ≪≫
        (Limits.pullbackRightPullbackFstIso πP (yoneda.map (f i)) α.a).symm
    let cα : yoneda.obj (Limits.pullback g (f i)) ⟶
        Limits.pullback πP (yoneda.map (f i)) :=
      eα.hom ≫ Limits.pullback.snd α.a
        (Limits.pullback.fst πP (yoneda.map (f i)))
    let dα : yoneda.obj (Limits.pullback g (f i)) ⟶ yoneda.obj α.U :=
      eα.hom ≫ Limits.pullback.fst α.a
        (Limits.pullback.fst πP (yoneda.map (f i)))
    have hsq : IsPullback dα cα α.a
        (Limits.pullback.fst πP (yoneda.map (f i))) := by
      refine IsPullback.of_iso_pullback
        ⟨by simpa [dα, cα, Category.assoc] using
          (Limits.pullback.condition (f := α.a)
            (g := Limits.pullback.fst πP (yoneda.map (f i))))⟩ eα rfl rfl
    have hcatlas : Spaces.EtaleAtlas cα := etaleAtlas_baseChange hsq α.isEtaleAtlas
    have hcong : (Limits.pullback.congrHom hg rfl).hom ≫
        Limits.pullback.snd (α.a ≫ πP) (yoneda.map (f i)) =
        Limits.pullback.snd (yoneda.map g) (yoneda.map (f i)) := by
      simp [Limits.pullback.congrHom, Limits.pullback.map]
    have hcomp : cα ≫ Limits.pullback.snd πP (yoneda.map (f i)) =
        yoneda.map (Limits.pullback.snd g (f i)) := by
      calc
        cα ≫ Limits.pullback.snd πP (yoneda.map (f i)) =
            e₁.hom ≫ (Limits.pullback.congrHom hg rfl).hom ≫
              Limits.pullback.snd (α.a ≫ πP) (yoneda.map (f i)) := by
          simp [cα, eα, Category.assoc,
            Limits.pullbackRightPullbackFstIso_inv_snd_snd]
        _ = e₁.hom ≫ Limits.pullback.snd (yoneda.map g) (yoneda.map (f i)) := by
          rw [hcong]
        _ = yoneda.map (Limits.pullback.snd g (f i)) :=
          Limits.PreservesPullback.iso_hom_snd yoneda g (f i)
    have hsm := (holdsViaSome_iff_holdsViaEvery (Or.inl rfl) hLHSalg
      (Limits.pullback.snd πP (yoneda.map (f i)))).mp (hsmLHS i)
      ⟨Limits.pullback g (f i), cα, hcatlas⟩
    have hsm' : Smooth (yoneda.preimage
        (cα ≫ Limits.pullback.snd πP (yoneda.map (f i)))) := hsm
    rw [hcomp] at hsm'
    simpa using hsm'
  rw [holdsViaSome_iff_holdsViaEvery (Or.inl rfl) hP πP]
  intro α
  show Smooth (yoneda.preimage (α.a ≫ πP))
  obtain ⟨R, hR, hRle⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition).mp hcover
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd hR ?_
  intro V h _ hhR
  have hhSieve : (Sieve.ofArrows U f).arrows h := hRle _ h hhR
  obtain ⟨i, φ, hφ⟩ := (Sieve.mem_ofArrows_iff U f h).mp hhSieve
  exact MorphismProperty.pullback_snd_of_comp_eq _ _ φ hφ.symm (hkey α i)

private theorem atlasMap_isRepresentableWith_smooth_of_groupoidObject
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (R : SchemePresheaf.{u})
    (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
    (hpt : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p)))
    (hsmS : HoldsViaSome @Smooth s) (hsmT : HoldsViaSome @Smooth t)
    (G : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u})
    (hGX : G.X = yoneda.obj W.left.obj) (hGR : G.R = R)
    (hGs : ∀ (T : Scheme.{u}ᵒᵖ) (a : R.obj T),
      cast (congrFun (congrArg Functor.obj hGX) T)
        (G.s.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm a)) = s.app T a)
    (hGt : ∀ (T : Scheme.{u}ᵒᵖ) (a : R.obj T),
      cast (congrFun (congrArg Functor.obj hGX) T)
        (G.t.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm a)) = t.app T a)
    (hGc : ∀ {T : Scheme.{u}ᵒᵖ} (f g : R.obj T) (h : t.app T f = s.app T g),
      ∃ (h' : G.t.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm f) =
        G.s.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm g)),
        cast (congrFun (congrArg Functor.obj hGR) T)
          (G.c (cast (congrFun (congrArg Functor.obj hGR) T).symm f)
            (cast (congrFun (congrArg Functor.obj hGR) T).symm g) h') =
          c.app T ⟨(g, f), h.symm⟩)
    [G.toPseudofunctor.{u+1}.IsPrestack Scheme.fppfTopology]
    (𝒳 : StackOver S)
    (A0 : (schemeStack W.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hspec : bridgeAtlasSpec S W.left.obj G hGX 𝒳 A0) :
    IsRepresentableWith (HoldsViaSome @Smooth) A0 := by
  haveI : A0.IsLocallyEssSurj Scheme.fppfTopology :=
    atlasMap_isLocallyEssSurj_of_groupoidObject S W.left.obj G hGX 𝒳 A0 hspec
  obtain ⟨UπR, aπR, hπR⟩ := hR.exists_etaleAtlas
  obtain ⟨RrepSelf, eR, πSelf, hcompat, -, -⟩ :=
    exists_spaceRep_atlasMap_of_groupoidObject B S hS W R hR ⟨UπR, aπR, hπR⟩ s t c hpt G
      hGX hGR hGs hGt hGc 𝒳 A0 hspec
  refine ⟨(schemeStack W.left.obj).isGroupoid, 𝒳.X.isGroupoid, fun T tX => ?_⟩
  obtain ⟨E, hEiff, hEnat, hEobj⟩ := exists_equiv_coproductFibreIsoPresheaf A0 tX
  let πP : coproductFibreIsoPresheaf A0 tX ⟶ yoneda.obj T :=
    { app := fun b => TypeCat.ofHom fun x =>
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
          ((E b).obj (ULift.up (Discrete.mk x))).snd
      naturality := by
        intro b b' u
        ext x
        exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
          ((Classical.choice (hEnat u)).hom.app
            (ULift.up (Discrete.mk x))).snd).trans
          (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T)
            u.toLoc _) }
  have hπP : ∀ (b : Scheme.{u}ᵒᵖ) (x : (coproductFibreIsoPresheaf A0 tX).obj b),
      πP.app b x = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
        (coproductFibreObjOfIsoClass A0 tX x).snd := by
    intro b x
    show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
      ((E b).obj (ULift.up (Discrete.mk x))).snd = _
    rw [hEobj b x]
  have hloc : A0.IsLocallyEssSurj Scheme.fppfTopology := inferInstance
  obtain ⟨Sσ, hSσ, hcov⟩ := hloc.exists_covering_lift
    ((tX.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))
  have hcover : Sieve.ofArrows (fun i : Σ (V : Scheme.{u}), { f : V ⟶ T // Sσ.arrows f } => i.1)
      (fun i => i.2.1) ∈ Scheme.fppfTopology T := by
    have hSeq : Sieve.ofArrows
        (fun i : Σ (V : Scheme.{u}), { f : V ⟶ T // Sσ.arrows f } => i.1)
        (fun i => i.2.1) = Sσ := by
      ext V g
      rw [Sieve.mem_ofArrows_iff]
      constructor
      · rintro ⟨i, φ, rfl⟩
        exact Sσ.downward_closed i.2.2 φ
      · intro hg
        exact ⟨⟨V, ⟨g, hg⟩⟩, 𝟙 V, by simp⟩
    rw [hSeq]; exact hSσ
  have hiso : ∀ (V : Scheme.{u}) (f : V ⟶ T) (hf : Sσ.arrows f),
      ∃ w : V ⟶ W.left.obj, ∃ e :
        Limits.pullback πP (yoneda.map f) ≅
          Limits.pullback RrepSelf.toBase (yoneda.map w),
        e.hom ≫ Limits.pullback.snd RrepSelf.toBase (yoneda.map w) =
          Limits.pullback.snd πP (yoneda.map f) := by
      intro V f hf
      obtain ⟨xV, ⟨eV⟩⟩ := hcov f hf
      set w : V ⟶ W.left.obj :=
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj) (op V) xV with hw
      have hxV : xV = ULift.up (Discrete.mk w) := by
        rw [hw]
        exact ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.left.obj)
          (op V)).symm_apply_apply xV).symm
      have eV' : (A0.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk w)) ≅
          (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((tX.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) := by
        rw [← hxV]; exact eV
      have hα : ∀ (U : Scheme.{u}) (u : U ⟶ V),
          (A0.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ w))) ≅
            (tX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ f))) := by
        intro U u
        refine A0.naturalityObjIso u.op.toLoc (ULift.up (Discrete.mk w)) ≪≫
          (𝒳.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.mapIso eV' ≪≫
          (Stacks.CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.mapCompIso
            (F := 𝒳.X.toSchPseudofunctor) (show u ≫ f = u ≫ f from rfl)
            ((tX.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))).symm ≪≫
          ((tX.naturalityObjIso (u ≫ f).op.toLoc
            (ULift.up (Discrete.mk (𝟙 T))))).symm ≪≫ ?_
        exact eqToIso (congrArg (tX.app ⟨op U⟩).toFunctor.obj
          (congrArg (fun z => ULift.up (Discrete.mk z)) (Category.comp_id (u ≫ f))))
      exact ⟨w, pullback_coproductFibre_iso_of_lift A0 tX πP hπP RrepSelf f w hα⟩
  have hpoint : ∀ (V : Scheme.{u}) (f : V ⟶ T) (hf : Sσ.arrows f),
      TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
        (Limits.pullback πP (yoneda.map f)) := by
    intro V f hf
    obtain ⟨w, e, he⟩ := hiso V f hf
    exact TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_iso e.symm
      (isAlgebraicSpace_pullback _ _ RrepSelf.isAlgebraicSpace
        (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj V)
        (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj W.left.obj))
  have hPalg : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
      (coproductFibreIsoPresheaf A0 tX) :=
    isAlgebraicSpace_of_fppf_pullbacks _ hcover _ (coproductFibreIsoPresheaf_isSheaf A0 tX)
      πP (fun i => hpoint i.1 i.2.1 i.2.2)
  let Rrep : SpaceRep A0 tX :=
    { space := coproductFibreIsoPresheaf A0 tX
      isAlgebraicSpace := hPalg
      equiv := E
      isEquivalence := hEiff
      naturality := fun u => Classical.choice (hEnat u) }
  refine ⟨Rrep, ?_⟩
  have htoBase : Rrep.toBase = πP := by
    ext b x
    exact SpaceRep.toBase_app Rrep b x
  rw [htoBase]
  have htoBaseEq : RrepSelf.toBase = eR.hom ≫ t := by
    ext b ρ
    show RrepSelf.toBase.app b ρ = (eR.hom ≫ t).app b ρ
    rw [SpaceRep.toBase_app, SpaceRep.objOf_eq]
    have h1 := (hcompat b (eR.hom.app b ρ)).2
    have hρ : eR.inv.app b (eR.hom.app b ρ) = ρ := by
      have h := Iso.hom_inv_id_app eR b
      simpa using ConcreteCategory.congr_hom h ρ
    rw [hρ] at h1
    rw [h1]
    simp only [Iso.refl_inv, yoneda.map_id, NatTrans.id_app, NatTrans.comp_app]
    rfl
  refine holdsViaSome_smooth_of_pullback_iso
    (ι := Σ (V : Scheme.{u}), { f : V ⟶ T // Sσ.arrows f }) (U := fun i => i.1)
    A0 tX πP hPalg RrepSelf eR t hsmT htoBaseEq
    (fun i => i.2.1) (fun i => Classical.choose (hiso i.1 i.2.1 i.2.2)) hcover
    (fun i => Classical.choose_spec (hiso i.1 i.2.1 i.2.2))

private theorem atlasMap_isRepresentableWith_surjective_of_groupoidObject
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (R : SchemePresheaf.{u})
    (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
    (hpt : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p)))
    (hsmS : HoldsViaSome @Smooth s) (hsmT : HoldsViaSome @Smooth t)
    (G : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u})
    (hGX : G.X = yoneda.obj W.left.obj) (hGR : G.R = R)
    (hGs : ∀ (T : Scheme.{u}ᵒᵖ) (a : R.obj T),
      cast (congrFun (congrArg Functor.obj hGX) T)
        (G.s.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm a)) = s.app T a)
    (hGt : ∀ (T : Scheme.{u}ᵒᵖ) (a : R.obj T),
      cast (congrFun (congrArg Functor.obj hGX) T)
        (G.t.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm a)) = t.app T a)
    (hGc : ∀ {T : Scheme.{u}ᵒᵖ} (f g : R.obj T) (h : t.app T f = s.app T g),
      ∃ (h' : G.t.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm f) =
        G.s.app T (cast (congrFun (congrArg Functor.obj hGR) T).symm g)),
        cast (congrFun (congrArg Functor.obj hGR) T)
          (G.c (cast (congrFun (congrArg Functor.obj hGR) T).symm f)
            (cast (congrFun (congrArg Functor.obj hGR) T).symm g) h') =
          c.app T ⟨(g, f), h.symm⟩)
    [G.toPseudofunctor.{u+1}.IsPrestack Scheme.fppfTopology]
    (𝒳 : StackOver S)
    (A0 : (schemeStack W.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hspec : bridgeAtlasSpec S W.left.obj G hGX 𝒳 A0) :
    IsRepresentableWith (HoldsViaSome @Surjective) A0 := by
  have hloc : A0.IsLocallyEssSurj Scheme.fppfTopology :=
    atlasMap_isLocallyEssSurj_of_groupoidObject S W.left.obj G hGX 𝒳 A0 hspec
  have hsmooth := atlasMap_isRepresentableWith_smooth_of_groupoidObject B S hS W R hR s t c
    hpt hsmS hsmT G hGX hGR hGs hGt hGc 𝒳 A0 hspec
  rw [isRepresentableWith_iff] at hsmooth ⊢
  obtain ⟨hF, hG, hrepS⟩ := hsmooth
  refine ⟨hF, hG, fun T t => ?_⟩
  obtain ⟨R, π, hπ⟩ := hrepS T t
  refine ⟨R, π, ?_⟩
  have hlocSurj : Presheaf.IsLocallySurjective Scheme.fppfTopology R.toBase := by
    refine ⟨fun {b} s => ?_⟩
    let spt : (schemeStack T).toSchPseudofunctor.obj ⟨op b⟩ :=
      ULift.up (Discrete.mk s)
    let y := (t.app ⟨op b⟩).toFunctor.obj spt
    obtain ⟨S, hS, hcov⟩ := hloc.exists_covering_lift y
    refine Scheme.fppfTopology.superset_covering ?_ hS
    intro V f hfS
    obtain ⟨x, ⟨e⟩⟩ := hcov f hfS
    have hnat := t.naturalityObjIso f.op.toLoc spt
    let c : Limits.CategoricalPullback (A0.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor :=
      ⟨x, ((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj spt,
        e ≪≫ hnat.symm⟩
    refine ⟨R.pointOf c, ?_⟩
    rw [R.toBase_app]
    obtain ⟨eiso⟩ := (R.pointOf_eq_iff).1 (R.pointOf_objOf (R.pointOf c))
    have hobj := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) eiso.hom.snd
    rw [hobj]
    refine (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T)
      f.op.toLoc spt).trans ?_
    rfl
  have hatlas : Presheaf.IsLocallySurjective Scheme.fppfTopology π.a := by
    refine ⟨fun {T'} x => ?_⟩
    let g : yoneda.obj T' ⟶ R.space := yonedaEquiv.symm x
    have hr := π.isEtaleAtlas.relativelyRepresentable
    have := π.isEtaleAtlas.etale_snd g
    have := π.isEtaleAtlas.surjective_snd g
    refine Scheme.fppfTopology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck (hr.snd g).singleton_mem_fppfPrecoverage)
    rintro V f ⟨W, b, c, ⟨⟩, rfl⟩
    refine ⟨b ≫ hr.fst' g, ?_⟩
    have hw := congrArg (fun φ ↦ yonedaEquiv (yoneda.map b ≫ φ)) (hr.isPullback' g).w
    simp only [← Functor.map_comp_assoc, yonedaEquiv_comp, yonedaEquiv_yoneda_map] at hw
    refine hw.trans ?_
    simp [g, yonedaEquiv_symm_app_apply]
  haveI : Presheaf.IsLocallySurjective Scheme.fppfTopology π.a := hatlas
  haveI : Presheaf.IsLocallySurjective Scheme.fppfTopology R.toBase := hlocSurj
  have hcomp : Presheaf.IsLocallySurjective Scheme.fppfTopology (π.a ≫ R.toBase) :=
    inferInstance
  have hrepq : yoneda.relativelyRepresentable (π.a ≫ R.toBase) :=
    (Functor.relativelyRepresentable.yoneda_iff_isRepresentable _).mpr inferInstance
  have hsurj := locallySurjective_relativeRepresentable_implies_surjective
    (π.a ≫ R.toBase) hrepq hcomp
  have hsq : IsPullback (𝟙 (yoneda.obj π.U))
      (yoneda.map (yoneda.preimage (π.a ≫ R.toBase))) (π.a ≫ R.toBase)
      (𝟙 (yoneda.obj T)) := by
    apply IsPullback.of_horiz_isIso
    refine ⟨?_⟩
    simp
  exact hsurj.2 (𝟙 (yoneda.obj T)) (𝟙 (yoneda.obj π.U))
    (yoneda.preimage (π.a ≫ R.toBase)) hsq

/-- The extended quotient stack on all schemes, with smooth atlas by `W` and
representing space `R`: stackification of the quotient prestack of the extended
groupoid, with self-fibre product represented by `R` compatibly with source,
target and composition. -/
private theorem exists_quotientStackOver_atlas_spaceRep
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (hW : B.Contains W.left.obj)
    (R : SchemePresheaf.{u}) (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (qR : R ⟶ yoneda.obj S) (πR : EtalePresentation R) (hπR : B.Contains πR.U)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
    (hpt : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p)))
    (hsmS : HoldsViaSome @Smooth s) (hsmT : HoldsViaSome @Smooth t)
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
            exact congrArg _ (Subtype.ext p.property)⟩) :
    ∃ (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
      (Rrep : SpaceRep A.map A.map) (π : EtalePresentation Rrep.space)
      (eW : A.U ≅ W.left.obj) (eR : Rrep.space ≅ R)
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
            eqToHom (congrArg (fun z => (A.map.app ⟨b⟩).toFunctor.obj z) ((hcompat b p.val.1).2.trans ((congrArg (fun z => ULift.up (Discrete.mk ((yoneda.map eW.inv).app b z))) (((Classical.choice (hpt b)).target_comp p.val.1 p.val.2 p.property).symm)).trans (hcompat b (c.app b p)).2.symm))))),
      B.Contains A.U ∧ B.Contains π.U ∧ π.U = πR.U ∧
        eW.hom ≫ B.inclusion.map W.hom = 𝒳.atlasStr A := by
  obtain ⟨G, hGX, hGR, hGs, hGt, hGc⟩ :=
    exists_groupoidObject_of_pointwise W.left.obj R s t c hpt
  haveI : G.toPseudofunctor.{u+1}.IsPrestack Scheme.fppfTopology :=
    TauCeti.CategoryTheory.GroupoidObject.isPrestack_toPseudofunctor (by
      rw [hGR]
      exact (isSheaf_iff_isSheaf_of_type _ _).1 hR.isSheaf)
  obtain ⟨𝒳, A0, hspec, hbase⟩ :=
    exists_stackOver_atlasMap_of_groupoidObject B S hS W R hR qR s t hoverS hoverT c hpt G hGX
      hGR hGs hGt hGc
  have hsm :=
    atlasMap_isRepresentableWith_smooth_of_groupoidObject B S hS W R hR s t c hpt hsmS hsmT G
      hGX hGR hGs hGt hGc 𝒳 A0 hspec
  have hsurj :=
    atlasMap_isRepresentableWith_surjective_of_groupoidObject B S hS W R hR s t c hpt hsmS hsmT G
      hGX hGR hGs hGt hGc 𝒳 A0 hspec
  obtain ⟨Rrep, eR, π, hcompat, hcompcompat, hπU⟩ :=
    exists_spaceRep_atlasMap_of_groupoidObject B S hS W R hR πR s t c hpt G hGX hGR hGs hGt hGc
      𝒳 A0 hspec
  exact ⟨𝒳, ⟨W.left.obj, A0, hsm, hsurj⟩, Rrep, π, Iso.refl _, eR, hcompat, hcompcompat,
    hW, by rw [hπU]; exact hπR, hπU, by simpa using hbase.symm⟩

/-- Restriction of a presented quotient stack to `B`: a stack over `S` on all
schemes with smooth atlas by `W` whose self-fibre product is represented by `R`
compatibly with source, target and composition restricts over `B` to the
quotient stack of `G` (inverse image of a quotient stack). -/
private theorem restriction_equiv_of_quotientStackOver_atlas
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (hW : B.Contains W.left.obj)
    (R : SchemePresheaf.{u}) (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (qR : R ⟶ yoneda.obj S) (πR : EtalePresentation R) (hπR : B.Contains πR.U)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
    (hpt : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p)))
    (hsmS : HoldsViaSome @Smooth s) (hsmT : HoldsViaSome @Smooth t)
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
    Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (toCatFiberedInGroupoids B S hS 𝒳).val.p
      (Stacks.AlgebraicGeometry.Stack.quotientStack G).p) := by
  have h𝒳 : IsAlgebraicStack 𝒳.X := SmoothAtlas.isAlgebraicStack 𝒳.X A
  have hπ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (πR.a ≫ eR.inv) :=
    πR.isEtaleAtlas.comp_iso eR.symm
  have hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U :=
    ⟨A, Rrep, ⟨πR.U, πR.a ≫ eR.inv, hπ⟩, hAU, hπR⟩
  have hY := isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B S hS 𝒳 h𝒳 hA
  obtain ⟨eU, eR', hs, ht, hcomp⟩ := exists_selfIntersection_atlasPoint_groupoid B S hS W
    R qR s t c hpt hoverS hoverT hoverC ιU ιR hcompS hcompT hcompC 𝒳 A Rrep eW eR hAU heW
    hcompat hcompcompat
  have hrep := isRepresentableByAlgebraicSpaces_atlasPoint B S hS 𝒳 hA A hAU _
    ⟨Stacks.CategoryTheory.Functor.TwoYoneda.liftBasedEvaluationIso (toCatFiberedInGroupoids B S hS 𝒳).val.p
      (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids _ _⟩
  obtain ⟨hsurj, hsm⟩ := hasRelativeProperty_atlasPoint B S hS 𝒳 h𝒳 hA A hAU _
    ⟨Stacks.CategoryTheory.Functor.TwoYoneda.liftBasedEvaluationIso (toCatFiberedInGroupoids B S hS 𝒳).val.p
      (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids _ _⟩ hrep
  obtain ⟨eSmall, -⟩ :=
    Stacks.AlgebraicGeometry.Stack.SelfIntersection.exists_equivalenceOver_canonicalMap_of_isSmooth
      (f := Bicategory.InducedBicategory.mkHom (Stacks.CategoryTheory.Functor.TwoYoneda.liftBased
        (toCatFiberedInGroupoids B S hS 𝒳).val.p
        (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids _ _))
      (U := G.objects) (R := G.arrows) eU eR' hY
      (fun T y hy F hF e => hsm T y hy F hF e) (fun T y hy F hF e => hsurj T y hy F hF e)
  have hstack : ∀ {A₁ A₂ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
      (G₁ : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A₁) (G₂ : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A₂),
      G₁.toGroupoidInFunctors = G₂.toGroupoidInFunctors →
      Stacks.AlgebraicGeometry.Stack.quotientStack G₁ = Stacks.AlgebraicGeometry.Stack.quotientStack G₂ := by
    intro A₁ A₂ G₁ G₂ h
    have hfib : ∀ F : Stacks.Deformation.GroupoidInFunctors (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ,
        (BasedCategory.ofFunctor ((ULiftHom.down : ULiftHom.{u + 1}
          (Stacks.CategoryTheory.presheafOfGroupoids (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor F)).obj ⥤ _) ⋙
          (Stacks.CategoryTheory.presheafOfGroupoids (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor F)).p)).p.IsFibered :=
      fun F => (Stacks.AlgebraicGeometry.Stack.isFiberedInGroupoids_uliftHom _
        (Stacks.CategoryTheory.isFiberedInGroupoids_presheafOfGroupoids _)).isFibered
    exact congrArg (fun F => letI := hfib F
      BasedCategory.ofFunctor
        (Stacks.CategoryTheory.Functor.stageThreeProj (BasedCategory.ofFunctor ((ULiftHom.down : ULiftHom.{u + 1}
          (Stacks.CategoryTheory.presheafOfGroupoids (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor F)).obj ⥤ _) ⋙
          (Stacks.CategoryTheory.presheafOfGroupoids (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor F)).p)).p
          (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS))) h
  have hgrp : ∀ (s' t' : G.arrows ⟶ G.objects)
      (c' : Stacks.Deformation.composableArrows G.objects.obj G.arrows.obj s'.hom t'.hom ⟶ G.arrows.obj)
      (hG' : ∀ T, Nonempty (Stacks.Deformation.PointwiseGroupoid (s'.hom.app T) (t'.hom.app T)
        (fun p => c'.app T p)))
      (hs' : s'.hom = G.source.hom) (ht' : t'.hom = G.target.hom),
      (∀ (T : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (p), c'.app T p = G.toGroupoidInFunctors.comp.app T
        ⟨p.val, (congrArg (fun α => α.app T p.val.1) hs').symm.trans
          (p.property.trans (congrArg (fun α => α.app T p.val.2) ht'))⟩) →
      (Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.ofComposable G.objects G.arrows s' t' c' hG').toGroupoidInFunctors
        = G.toGroupoidInFunctors := by
    intro s' t' c' hG' hs' ht' hc'
    obtain rfl : s' = G.source := ObjectProperty.hom_ext _ hs'
    obtain rfl : t' = G.target := ObjectProperty.hom_ext _ ht'
    obtain rfl : c' = G.toGroupoidInFunctors.comp := by
      ext T p
      exact hc' T p
    have key : Stacks.AlgebraicGeometry.composableToPullback G.source.hom G.target.hom ≫
        Stacks.AlgebraicGeometry.compOfComposable G.source.hom G.target.hom G.toGroupoidInFunctors.comp =
        G.toGroupoidInFunctors.comp :=
      Stacks.AlgebraicGeometry.composableToPullback_comp_compOfComposable _ _ _
    unfold Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.toGroupoidInFunctors at key ⊢
    congr 1
  have hQ := hstack _ G (hgrp
    (ObjectProperty.homMk (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationSourceMap eU eR'))
    (ObjectProperty.homMk (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relationTargetMap eU eR'))
    (Stacks.AlgebraicGeometry.Stack.SelfIntersection.compositionLaw eU eR'
      (Stacks.AlgebraicGeometry.Stack.SelfIntersection.isFiberedInSetoids_source eU))
    (Stacks.AlgebraicGeometry.Stack.SelfIntersection.nonempty_pointwiseGroupoid eU eR'
      (Stacks.AlgebraicGeometry.Stack.SelfIntersection.isFiberedInSetoids_source eU))
    hs ht hcomp)
  rw [← hQ]
  exact ⟨eSmall.symm⟩

/-- The quotient stack of the extended groupoid on all schemes, with its smooth atlas by
the scheme `W` and the representing space `R`, restricts to the quotient stack of `G`:
restriction commutes with forming the quotient stack along the site inclusion. -/
private theorem exists_quotientStackOver_restriction_equiv
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (hW : B.Contains W.left.obj)
    (R : SchemePresheaf.{u}) (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (qR : R ⟶ yoneda.obj S) (πR : EtalePresentation R) (hπR : B.Contains πR.U)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
    (hpt : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p)))
    (hsmS : HoldsViaSome @Smooth s) (hsmT : HoldsViaSome @Smooth t)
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
            exact congrArg _ (Subtype.ext p.property)⟩) :
    ∃ (𝒳 : StackOver S)
      (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (Rrep : SpaceRep A.map A.map)
      (π : EtalePresentation Rrep.space),
      B.Contains A.U ∧ B.Contains π.U ∧
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (toCatFiberedInGroupoids B S hS 𝒳).val.p
        (Stacks.AlgebraicGeometry.Stack.quotientStack G).p) := by
  obtain ⟨𝒳, A, Rrep, π, eW, eR, hcompat, hcompcompat, hAU, hπU, -, heW⟩ :=
    exists_quotientStackOver_atlas_spaceRep B S hS W hW R hR qR πR hπR s t c hpt hsmS
      hsmT hoverS hoverT hoverC ιU ιR hcompS hcompT hcompC
  exact ⟨𝒳, A, Rrep, π, hAU, hπU,
    restriction_equiv_of_quotientStackOver_atlas B S hS W hW R hR qR πR hπR s t c hpt
      hsmS hsmT hoverS hoverT hoverC ιU ιR hcompS hcompT hcompC 𝒳 A Rrep eW eR hAU heW
      hcompat hcompcompat⟩

/-- D3 (quotient stack of the extended groupoid, Stacks 04TK and 04WX): from the extended
smooth groupoid data of D2, the quotient stack on all schemes (stackification of the
pointwise groupoid prestack) is an algebraic stack with the atlas scheme `W` and the
representing space `R` (with its étale presentation from D2), and its restriction to `B`
is equivalent over `B` to the StacksFrontier quotient stack of `G` (restriction commutes
with forming the quotient stack along the continuous and cocontinuous site inclusion). -/
private theorem exists_quotientStack_restriction_equiv
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (hW : B.Contains W.left.obj)
    (R : SchemePresheaf.{u}) (hR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R)
    (qR : R ⟶ yoneda.obj S) (πR : EtalePresentation R) (hπR : B.Contains πR.U)
    (s t : R ⟶ yoneda.obj W.left.obj)
    (c : Stacks.Deformation.composableArrows (yoneda.obj W.left.obj) R s t ⟶ R)
    (hpt : ∀ T : Scheme.{u}ᵒᵖ, Nonempty (Stacks.Deformation.PointwiseGroupoid
      (s.app T) (t.app T) (fun p => c.app T p)))
    (hsmS : HoldsViaSome @Smooth s) (hsmT : HoldsViaSome @Smooth t)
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
            exact congrArg _ (Subtype.ext p.property)⟩) :
    ∃ (𝒳 : StackOver S) (_ : IsAlgebraicStack 𝒳.X)
      (_ : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (Rrep : SpaceRep A.map A.map)
        (π : EtalePresentation Rrep.space), B.Contains A.U ∧ B.Contains π.U),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (toCatFiberedInGroupoids B S hS 𝒳).val.p
        (Stacks.AlgebraicGeometry.Stack.quotientStack G).p) := by
  obtain ⟨𝒳, A, Rrep, π, hAU, hπU, equiv⟩ :=
    exists_quotientStackOver_restriction_equiv B S hS W hW R hR qR πR hπR s t c hpt hsmS
      hsmT hoverS hoverT hoverC ιU ιR hcompS hcompT hcompC
  exact ⟨𝒳, SmoothAtlas.isAlgebraicStack 𝒳.X A, ⟨A, Rrep, π, hAU, hπU⟩, equiv⟩

/-- Reverse stack bridge, objects: every `StacksFrontier` algebraic stack over `S` on the big fppf
site `B` is equivalent over `B` to the restriction of an algebraic stack over `S` on all schemes
whose presentation lies in `B` (our quotient stack of the smooth groupoid `R ⇒ U` of a
presentation in `B`). -/
@[blueprint "def.stack_layer.stacks_bridge.to_algebraic_stack_ess_surj"]
theorem exists_toCatFiberedInGroupoids_equivalenceOver
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒴 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS))
    (h𝒴 : Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S hS 𝒴.val) :
    ∃ (𝒳 : StackOver S) (_ : IsAlgebraicStack 𝒳.X)
      (_ : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
        (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (toCatFiberedInGroupoids B S hS 𝒳).val.p 𝒴.val.p) := by
  obtain ⟨W, A, G, hGsm, hW, ⟨isoU⟩, ⟨equivGY⟩⟩ :=
    exists_smoothPresentation_schemeAtlas B S hS 𝒴 h𝒴
  obtain ⟨R, hR, qR, πR, hπR, s, t, c, hpt, hsmS, hsmT, hoverS, hoverT, hoverC,
    ιU, ιR, hcompS, hcompT, hcompC⟩ :=
    exists_extension_groupoid B S hS hGsm W isoU
  obtain ⟨𝒳, h𝒳, hA, ⟨equivXG⟩⟩ :=
    exists_quotientStack_restriction_equiv B S hS W hW R hR qR πR hπR s t c hpt hsmS
      hsmT hoverS hoverT hoverC ιU ιR hcompS hcompT hcompC
  exact ⟨𝒳, h𝒳, hA, ⟨equivXG.trans equivGY⟩⟩

end HodgeAtoms.Stack.StacksBridge
