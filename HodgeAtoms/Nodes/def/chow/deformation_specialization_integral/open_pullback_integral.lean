module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.scheme_fibre
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stack_lift
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
public import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme_eq_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.atlas_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The punctured affine line over a field, viewed as a scheme over the base, is smooth, flat,
locally of finite presentation, universally open, geometrically reduced, surjective and
geometrically irreducible. -/
private theorem puncturedAffineLine_properties (K : Type u) [Field K] :
    let B := Spec (CommRingCat.of K)
    let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
    let gG : G.toScheme ⟶ B := G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)
    Smooth gG ∧ Flat gG ∧ LocallyOfFinitePresentation gG ∧
      UniversallyOpen gG ∧ GeometricallyReduced gG ∧
      Surjective gG ∧ GeometricallyIrreducible gG := by
  intro B G gG
  haveI hSmooth : Smooth gG := inferInstanceAs (Smooth (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)))
  have hFlat : Flat gG := inferInstanceAs (Flat (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)))
  have hPres : LocallyOfFinitePresentation gG :=
    inferInstanceAs (LocallyOfFinitePresentation (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)))
  have hUnivOpen : UniversallyOpen gG := UniversallyOpen.of_flat gG
  have hRed : GeometricallyReduced gG := Stacks.AlgebraicGeometry.geometricallyReduced_of_smooth gG
  -- Surjectivity: `s₁ : B ⟶ 𝔸¹` has image in `G`, so it lifts to a section `s : B ⟶ G.toScheme`.
  have hs₁G : (AffineSpace.homOfVector (𝟙 B) (fun _ => 1)) ⁻¹ᵁ G = ⊤ := by
    have h1 : (AffineSpace.homOfVector (𝟙 B) (fun _ => 1)) ⁻¹ᵁ
        (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
        = B.basicOpen ((AffineSpace.homOfVector (𝟙 B) (fun _ => 1)).appTop
          (AffineSpace.coord B PUnit.unit)) :=
      Scheme.preimage_basicOpen_top _ _
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.basicOpen_one] at h1
    exact h1
  have hrange : Set.range (AffineSpace.homOfVector (𝟙 B) (fun _ => 1)) ⊆ Set.range G.ι := by
    rintro y ⟨b, rfl⟩
    have hb : (AffineSpace.homOfVector (𝟙 B) (fun _ => 1)) b ∈ G := by
      have : b ∈ (AffineSpace.homOfVector (𝟙 B) (fun _ => 1)) ⁻¹ᵁ G := by
        rw [hs₁G]; exact Set.mem_univ b
      exact this
    exact ⟨⟨_, hb⟩, rfl⟩
  let s : B ⟶ G.toScheme := IsOpenImmersion.lift G.ι _ hrange
  have hs : s ≫ G.ι = AffineSpace.homOfVector (𝟙 B) (fun _ => 1) :=
    IsOpenImmersion.lift_fac _ _ _
  have hsgG : s ≫ (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)) = 𝟙 B := by
    rw [← Category.assoc, hs]
    exact AffineSpace.homOfVector_over _ _
  haveI hSurj : Surjective (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)) := by
    refine ⟨fun b => ⟨s b, ?_⟩⟩
    have key := congrArg (fun ψ : B ⟶ B => ⇑ψ b) hsgG
    rw [Scheme.Hom.comp_apply] at key
    simpa using key
  have hGeomIrr : GeometricallyIrreducible gG :=
    inferInstanceAs (GeometricallyIrreducible (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)))
  exact ⟨hSmooth, hFlat, hPres, hUnivOpen, hRed, hSurj, hGeomIrr⟩

private theorem stackOver_str_eq_of_iso {B : Scheme.{u}} (X : StackOver B) {T : Scheme.{u}}
    {x y : X.X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) :
    X.str x = X.str y :=
  hom_eq (yoneda.obj B) ((X.toBase.app (.mk (op T))).toFunctor.map e.hom)

private theorem stackOver_str_naturality {B : Scheme.{u}} (X : StackOver B) {S T : Scheme.{u}}
    (k : S ⟶ T) (x : X.X.toSchPseudofunctor.obj (.mk (op T))) :
    X.str ((X.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) = k ≫ X.str x :=
  hom_eq (yoneda.obj B) ((Cat.Hom.toNatIso (X.toBase.naturality k.op.toLoc)).hom.app x)

/-- The point of a pullback of an object of the stack of `B` is the point pulled back. -/
private theorem pt_schemeStack_map {B : Scheme.{u}} {S T : Scheme.{u}} (t : S ⟶ T)
    (M : (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩) :
    pt (yoneda.obj B) (((schemeStack B).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj M) =
      t ≫ pt (yoneda.obj B) M := rfl

/-- The structure map of `Z` of the pullback of an object of `Z` along `p` is its structure map
restricted along `s`. -/
private theorem incl_base_str {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))} {T S : Scheme.{u}}
    (V : IntegralSubstack.IntegralClosedSubstack Z)
    (p : StackInGroupoids.Hom (schemeStack T) V.W.toStack) (s : S ⟶ T) :
    Z.str (((V.W.inclusionOver Z).left.app ⟨op S⟩).toFunctor.obj
        ((p.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩)) =
      s ≫ Z.str (((V.W.inclusionOver Z).left.app ⟨op T⟩).toFunctor.obj
        ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) := by
  have hmap : ((schemeStack T).toSchPseudofunctor.map s.op.toLoc).toFunctor.obj ⟨⟨𝟙 T⟩⟩ =
      ⟨⟨s⟩⟩ :=
    congrArg (fun h : S ⟶ T => (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩))
      (Category.comp_id s)
  have e1 : (p.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
      (V.W.toStack.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
        ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
    have hnat := (Cat.Hom.toNatIso (p.naturality s.op.toLoc)).app ⟨⟨𝟙 T⟩⟩
    have h1 : ((schemeStack T).toSchPseudofunctor.map s.op.toLoc ≫
        p.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ =
        (p.app ⟨op S⟩).toFunctor.obj
          (((schemeStack T).toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
            ⟨⟨𝟙 T⟩⟩) := rfl
    have h2 : (p.app ⟨op T⟩ ≫
        V.W.toStack.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj ⟨⟨𝟙 T⟩⟩ =
        (V.W.toStack.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
          ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := rfl
    rw [h1, h2, hmap] at hnat
    exact hnat
  have e2 : (Z.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
        (((V.W.inclusionOver Z).left.app ⟨op T⟩).toFunctor.obj
          ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) ≅
      ((V.W.inclusionOver Z).left.app ⟨op S⟩).toFunctor.obj
        ((p.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩) := by
    have hnat := (Cat.Hom.toNatIso
      ((V.W.inclusionOver Z).left.naturality s.op.toLoc)).app
        ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    exact hnat.symm ≪≫ (((V.W.inclusionOver Z).left.app ⟨op S⟩).toFunctor.mapIso e1).symm
  calc Z.str (((V.W.inclusionOver Z).left.app ⟨op S⟩).toFunctor.obj
        ((p.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩))
      = Z.str ((Z.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
          (((V.W.inclusionOver Z).left.app ⟨op T⟩).toFunctor.obj
            ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))) :=
        (stackOver_str_eq_of_iso Z e2).symm
    _ = s ≫ Z.str (((V.W.inclusionOver Z).left.app ⟨op T⟩).toFunctor.obj
          ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :=
        stackOver_str_naturality Z s _

/-- A chart of the open complement of the zero fibre over a closed substack. An étale atlas of
`V` pulled back along the punctured affine line gives an integral-chart of the closed substack
of the open complement supported on `V`: the pulled-back scheme is reduced, the square is
2-Cartesian, and the projection to the atlas is étale and surjective. -/
private theorem openPullback_product_atlas {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (hZ : IsSeparatedDMFiniteType Z)
    (V : IntegralSubstack.IntegralClosedSubstack Z) :
    let B := Spec (CommRingCat.of K)
    let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
    let gG : G.toScheme ⟶ B := G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)
    let U := (D.zero.openComplement D.total).1
    let V₀ : ClosedSubstack U.X := V.W.inverseImage D.openProjection.left
    ∃ (b : StackInGroupoids.Hom U.X (schemeStack G.toScheme))
      (u : StackInGroupoids.Hom V₀.toStack V.W.toStack)
      (T_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack T_V) V.W.toStack)
      (f_TV : T_V ⟶ B)
      (q₀ : StackInGroupoids.Hom (schemeStack (Limits.pullback f_TV gG)) V₀.toStack),
      IsTwoCartesian ((V₀.inclusionOver U).left.vcomp b) u
        (schemeStackMap gG) ((V.W.inclusionOver Z).left.vcomp Z.toBase) ∧
      IsRepresentableWith (HoldsViaSome @Etale) p_V ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p_V ∧
      p_V.vcomp ((V.W.inclusionOver Z).left.vcomp Z.toBase) = schemeStackMap f_TV ∧
      IsReduced (Limits.pullback f_TV gG) ∧
      q₀.vcomp ((V₀.inclusionOver U).left.vcomp b) =
        schemeStackMap (Limits.pullback.snd f_TV gG) ∧
      Nonempty (@Iso ((schemeStack (Limits.pullback f_TV gG)).toSchPseudofunctor ⟶
          V.W.toStack.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (q₀.vcomp u) ((schemeStackMap (Limits.pullback.fst f_TV gG)).vcomp p_V)) ∧
      IsTwoCartesian q₀ (schemeStackMap (Limits.pullback.fst f_TV gG)) u p_V ∧
      IsRepresentableWith (HoldsViaSome @Etale) q₀ ∧
      IsRepresentableWith (HoldsViaSome @Surjective) q₀ := by
  intro B G gG U V₀
  obtain ⟨b, _, hUG⟩ := HodgeAtoms.Stack.exists_isTwoCartesian_openPart w hZ D
  haveI hV₀ic : (V.W.inverseImage D.openProjection.left).objects.IsClosedUnderMapObj :=
    (V.W.inverseImage D.openProjection.left).isClosedUnderMapObj
  let u : StackInGroupoids.Hom V₀.toStack V.W.toStack :=
    V.W.lift ((V.W.inverseImage D.openProjection.left).objects.ι.vcomp D.openProjection.left)
      (fun T w => (V.W.mem_inverseImage_iff D.openProjection.left T w.obj).mp w.property)
  have hV₀U := HodgeAtoms.Stack.cartier_inverseImage_lift_isTwoCartesian D.openProjection V.W
  have hV₀G : IsTwoCartesian ((V₀.inclusionOver U).left.vcomp b) u
      (schemeStackMap gG) ((V.W.inclusionOver Z).left.vcomp Z.toBase) :=
    isTwoCartesian_paste_left (isTwoCartesian_swap hUG) (isTwoCartesian_swap hV₀U) rfl rfl
  -- An étale surjective atlas of the closed substack.
  obtain ⟨T_V, p_V, hEt_V, hSurj_V⟩ := V.etaleAtlas_exists
  haveI hRedT_V : IsReduced T_V := V.etaleAtlases_reduced T_V p_V hEt_V hSurj_V
  let f_TV : T_V ⟶ B :=
    (((p_V.vcomp ((V.W.inclusionOver Z).left.vcomp Z.toBase)).app ⟨op T_V⟩).toFunctor.obj
      ⟨⟨𝟙 T_V⟩⟩).down.as
  have hpV_base : p_V.vcomp ((V.W.inclusionOver Z).left.vcomp Z.toBase) = schemeStackMap f_TV := by
    refine strongTrans_eq_of_pt fun S x => ?_
    obtain ⟨⟨s⟩⟩ := x
    show (((p_V.vcomp ((V.W.inclusionOver Z).left.vcomp Z.toBase)).app (.mk (op S))).toFunctor.obj
        ⟨⟨s⟩⟩).down.as =
      (((schemeStackMap f_TV).app (.mk (op S))).toFunctor.obj ⟨⟨s⟩⟩).down.as
    have hL : (((p_V.vcomp ((V.W.inclusionOver Z).left.vcomp Z.toBase)).app (.mk (op S))).toFunctor.obj
        ⟨⟨s⟩⟩).down.as =
        Z.str (((V.W.inclusionOver Z).left.app (.mk (op S))).toFunctor.obj
          ((p_V.app (.mk (op S))).toFunctor.obj ⟨⟨s⟩⟩)) := rfl
    rw [hL, incl_base_str V p_V s]
    rfl
  let T₀ : Scheme.{u} := Limits.pullback f_TV gG
  let π₁ : T₀ ⟶ T_V := Limits.pullback.fst f_TV gG
  let π₂ : T₀ ⟶ G.toScheme := Limits.pullback.snd f_TV gG
  have hGeom : GeometricallyReduced gG := Stacks.AlgebraicGeometry.geometricallyReduced_of_smooth gG
  haveI := hGeom
  have hRedT₀ : IsReduced T₀ := by
    have hpull : IsReduced (Limits.pullback gG f_TV) :=
      Stacks.AlgebraicGeometry.isReduced_pullback gG f_TV
    haveI : IsOpenImmersion (pullbackSymmetry f_TV gG).hom :=
      ((isIso_iff_isOpenImmersion_and_surjective _).mp inferInstance).1
    exact isReduced_of_isOpenImmersion (pullbackSymmetry f_TV gG).hom
  -- Lift the classified map to the closed substack of the open complement.
  have hγ : ((schemeStackMap gG).app (.mk (op T₀))).toFunctor.obj ⟨⟨π₂⟩⟩ ≅
      (((V.W.inclusionOver Z).left.vcomp Z.toBase).app (.mk (op T₀))).toFunctor.obj
        ((p_V.app (.mk (op T₀))).toFunctor.obj ⟨⟨π₁⟩⟩) := by
    have hmn : (((schemeStackMap gG).app (.mk (op T₀))).toFunctor.obj ⟨⟨π₂⟩⟩).down.as =
        ((((V.W.inclusionOver Z).left.vcomp Z.toBase).app (.mk (op T₀))).toFunctor.obj
          ((p_V.app (.mk (op T₀))).toFunctor.obj ⟨⟨π₁⟩⟩)).down.as := by
      have hL : (((schemeStackMap gG).app (.mk (op T₀))).toFunctor.obj ⟨⟨π₂⟩⟩).down.as =
          π₂ ≫ gG := rfl
      have hR : ((((V.W.inclusionOver Z).left.vcomp Z.toBase).app (.mk (op T₀))).toFunctor.obj
          ((p_V.app (.mk (op T₀))).toFunctor.obj ⟨⟨π₁⟩⟩)).down.as = π₁ ≫ f_TV := by
        show Z.str (((V.W.inclusionOver Z).left.app (.mk (op T₀))).toFunctor.obj
          ((p_V.app (.mk (op T₀))).toFunctor.obj ⟨⟨π₁⟩⟩)) = π₁ ≫ f_TV
        rw [incl_base_str V p_V π₁]
        rfl
      rw [hL, hR, pullback.condition]
    exact CategoryTheory.Pseudofunctor.ofPresheaf.isoMk hmn
  obtain ⟨y₀, ⟨hy₁⟩, ⟨hy₂⟩⟩ := exists_lift_of_isTwoCartesian hV₀G T₀ ⟨⟨π₂⟩⟩
    ((p_V.app (.mk (op T₀))).toFunctor.obj ⟨⟨π₁⟩⟩) hγ
  let q₀ : StackInGroupoids.Hom
      (schemeStack (Limits.pullback f_TV gG)) V₀.toStack :=
    pointTrans V₀.toStack.toSchPseudofunctor (Limits.pullback f_TV gG) y₀
  have htop : q₀.vcomp ((V₀.inclusionOver U).left.vcomp b) = schemeStackMap π₂ := by
    refine strongTrans_eq_of_pt fun S x => ?_
    obtain ⟨⟨t⟩⟩ := x
    have hpt := schemeStackHom_pt_map (P := V₀.toStack.toSchPseudofunctor)
      ((V₀.inclusionOver U).left.vcomp b) t.op.toLoc y₀
    have hy₁' : ((((V₀.inclusionOver U).left.vcomp b).app (.mk (op T₀))).toFunctor.obj y₀).down.as =
        π₂ :=
      hom_eq (yoneda.obj G.toScheme) hy₁.hom
    show ((((q₀.vcomp ((V₀.inclusionOver U).left.vcomp b)).app (.mk (op S))).toFunctor.obj ⟨⟨t⟩⟩).down.as) =
        ((((schemeStackMap π₂).app (.mk (op S))).toFunctor.obj ⟨⟨t⟩⟩).down.as)
    rw [show (q₀.vcomp ((V₀.inclusionOver U).left.vcomp b)).app (.mk (op S)) =
        q₀.app (.mk (op S)) ≫ ((V₀.inclusionOver U).left.vcomp b).app (.mk (op S)) from rfl]
    change ((((V₀.inclusionOver U).left.vcomp b).app (.mk (op S))).toFunctor.obj
          ((q₀.app (.mk (op S))).toFunctor.obj ⟨⟨t⟩⟩)).down.as = _
    rw [show (q₀.app (.mk (op S))).toFunctor.obj ⟨⟨t⟩⟩ =
        (V₀.toStack.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y₀ from rfl]
    rw [hpt, hy₁']
    rfl
  have cellL : @Iso ((schemeStack (Limits.pullback f_TV gG)).toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (q₀.vcomp u) ((schemeStackMap π₁).vcomp p_V) := by
    let F := V.W.toStack.toSchPseudofunctor
    let η := q₀.vcomp u
    let θ := (schemeStackMap π₁).vcomp p_V
    have e_mapId : (q₀.app (.mk (op T₀))).toFunctor.obj ⟨⟨𝟙 T₀⟩⟩ ≅ y₀ :=
      (Cat.Hom.toNatIso (V₀.toStack.toSchPseudofunctor.mapId (.mk (op T₀)))).app y₀
    have hθ : (θ.app (.mk (op T₀))).toFunctor.obj ⟨⟨𝟙 T₀⟩⟩ =
        (p_V.app (.mk (op T₀))).toFunctor.obj ⟨⟨π₁⟩⟩ :=
      congrArg (p_V.app (.mk (op T₀))).toFunctor.obj
        (congrArg (fun h : T₀ ⟶ T_V =>
          (show ULift.{u + 1} (Discrete (T₀ ⟶ T_V)) from ⟨⟨h⟩⟩))
          (Category.id_comp π₁))
    have φ : (η.app (.mk (op T₀))).toFunctor.obj ⟨⟨𝟙 T₀⟩⟩ ≅
        (θ.app (.mk (op T₀))).toFunctor.obj ⟨⟨𝟙 T₀⟩⟩ :=
      ((u.app (.mk (op T₀))).toFunctor.mapIso e_mapId) ≪≫ hy₂ ≪≫ eqToIso hθ.symm
    exact CategoryTheory.Pseudofunctor.yonedaUnitIsoApp F T₀ η ≪≫
      (CategoryTheory.Pseudofunctor.yonedaPullback F T₀).mapIso φ ≪≫
      (CategoryTheory.Pseudofunctor.yonedaUnitIsoApp F T₀ θ).symm
  have hOuter : IsTwoCartesian (schemeStackMap π₂) (schemeStackMap π₁) (schemeStackMap gG)
      (schemeStackMap f_TV) :=
    schemePullbackIsTwoCartesian ((IsPullback.of_hasPullback f_TV gG).flip)
  have hT₀V₀ : IsTwoCartesian q₀ (schemeStackMap π₁) u p_V :=
    isTwoCartesian_paste_cancel_scheme B htop.symm hpV_base.symm hV₀G hOuter cellL
  have hq₀Et : IsRepresentableWith (HoldsViaSome @Etale) q₀ :=
    isRepresentableWith_fst_of_isTwoCartesian hT₀V₀ hEt_V
  have hq₀Surj : IsRepresentableWith (HoldsViaSome @Surjective) q₀ :=
    isRepresentableWith_fst_of_isTwoCartesian hT₀V₀ hSurj_V
  exact ⟨b, u, T_V, p_V, f_TV, q₀, hV₀G, hEt_V, hSurj_V, hpV_base, hRedT₀, htop,
    ⟨cellL⟩, hT₀V₀, hq₀Et, hq₀Surj⟩

/-- Pulling back an integral closed substack along the flat separated morphism formed by the
zero section chart of a deformation space produces, on the open complement of the zero fibre,
an integral closed substack of the expected dimension `a + 1`. -/
theorem openPullback_exists_integralClosedSubstack {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (hZ : IsSeparatedDMFiniteType Z)
    (hU : IsSeparatedDMFiniteType (D.zero.openComplement D.total).1)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (a : ℤ) (ha : 0 ≤ a) (V : IntegralSubstack.IntegralClosedSubstack Z)
    (hV : V.dimension = WithBot.some (Int.toNat a : ℕ∞)) :
    ∃ V₀_int : IntegralSubstack.IntegralClosedSubstack (D.zero.openComplement D.total).1,
      V₀_int.W = V.W.inverseImage D.openProjection.left ∧
      V₀_int.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) := by
  let B := Spec (CommRingCat.of K)
  let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
  let gG : G.toScheme ⟶ B := G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)
  let U := (D.zero.openComplement D.total).1
  let V₀ : ClosedSubstack U.X := V.W.inverseImage D.openProjection.left
  obtain ⟨-, -, -, hUnivG, -, -, hGeomIrrG⟩ := puncturedAffineLine_properties K
  haveI := hUnivG
  haveI := hGeomIrrG
  obtain ⟨b, u, T_V, p_V, f_TV, q₀, hV₀G, hEt_V, hSurj_V, hpV_base, hRedT₀, htop,
    ⟨cellL⟩, -, hq₀Et, hq₀Surj⟩ := openPullback_product_atlas D hZ V
  let T₀ : Scheme.{u} := Limits.pullback f_TV gG
  let π₁ : T₀ ⟶ T_V := Limits.pullback.fst f_TV gG
  let π₂ : T₀ ⟶ G.toScheme := Limits.pullback.snd f_TV gG
  -- Smooth atlases of `V` and `V₀`.
  have hSmV : IsRepresentableWith (HoldsViaSome @Smooth) p_V := by
    refine ⟨hEt_V.1, hEt_V.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hEt_V.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have hSm₀ : IsRepresentableWith (HoldsViaSome @Smooth) q₀ := by
    refine ⟨hq₀Et.1, hq₀Et.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hq₀Et.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let A_V : SmoothAtlas V.W.toStack.toSchPseudofunctor := ⟨T_V, p_V, hSmV, hSurj_V⟩
  let A₀ : SmoothAtlas V₀.toStack.toSchPseudofunctor := ⟨T₀, q₀, hSm₀, hq₀Surj⟩
  let φ_V : T_V → dmFiniteTypeProperStacks.points V.W.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T_V p_V
  let φ₀ : T₀ → dmFiniteTypeProperStacks.points V₀.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme V₀.toStack T₀ q₀
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V₀.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points U.X) :=
    dmFiniteTypeProperStacks.pointsTopology U.X
  have hφV_open : IsOpenMap φ_V := smoothAtlas_pointOfScheme_isOpenMap V.W.toStack A_V
  have hφ₀_cont : Continuous φ₀ := smoothAtlas_pointOfScheme_continuous V₀.toStack A₀
  have hφ₀_surj : Function.Surjective φ₀ := smoothAtlas_pointOfScheme_surjective V₀.toStack A₀
  -- A generic point of the atlas.
  obtain ⟨z, _, _, _, hz_gen⟩ :=
    integralClosedSubstack_atlas_genericPoint V T_V p_V hEt_V hSurj_V
  have hz_univ : closure {dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T_V p_V z} =
      Set.univ := isGenericPoint_def.mp hz_gen
  -- The fibre of the atlas over `z`.
  let F_z : Scheme.{u} := Limits.pullback (T_V.fromSpecResidueField z ≫ f_TV) gG
  haveI hSpecIrr : IrreducibleSpace (Spec (T_V.residueField z)) :=
    AlgebraicGeometry.instIrreducibleSpaceCarrierCarrierCommRingCatSpecOfIsDomainCarrier
  haveI hF_z_irr : IrreducibleSpace F_z :=
    AlgebraicGeometry.instIrreducibleSpaceCarrierCarrierCommRingCatPullbackSchemeOfGeometricallyIrreducibleOfUniversallyOpen_1
      (T_V.fromSpecResidueField z ≫ f_TV) gG
  let ι_z : F_z ⟶ T₀ := Limits.pullback.lift
    (Limits.pullback.fst (T_V.fromSpecResidueField z ≫ f_TV) gG ≫
      T_V.fromSpecResidueField z)
    (Limits.pullback.snd (T_V.fromSpecResidueField z ≫ f_TV) gG)
    (by rw [Category.assoc]; exact Limits.pullback.condition)
  let S_z : Set (dmFiniteTypeProperStacks.points V₀.toStack) :=
    Set.range fun t => φ₀ (ι_z t)
  have hS_z_irr : IsIrreducible S_z := by
    have h1 : IsIrreducible (Set.univ : Set F_z) :=
      IrreducibleSpace.isIrreducible_univ F_z
    have h2 := IsIrreducible.image h1 (fun t : F_z => φ₀ (ι_z t))
      (hφ₀_cont.comp ι_z.continuous).continuousOn
    rw [Set.image_univ] at h2
    exact h2
  -- Density of the fibre in the points of `V₀`.
  have hDense : Dense S_z := by
    rw [dense_iff_inter_open]
    intro O hO hO_nonempty
    let O₀ : Set T₀ := φ₀ ⁻¹' O
    have hO₀_open : IsOpen O₀ := hO.preimage hφ₀_cont
    have hO₀_nonempty : O₀.Nonempty := by
      obtain ⟨y, hy⟩ := hO_nonempty
      obtain ⟨t, rfl⟩ := hφ₀_surj y
      exact ⟨t, hy⟩
    have hπ₁_open : IsOpenMap π₁ := Scheme.Hom.isOpenMap π₁
    have hPV : IsOpen (φ_V '' (π₁ '' O₀)) := hφV_open _ (hπ₁_open _ hO₀_open)
    have hPV_nonempty : (φ_V '' (π₁ '' O₀)).Nonempty := by
      obtain ⟨t, ht⟩ := hO₀_nonempty
      exact ⟨φ_V (π₁ t), π₁ t, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := hPV_nonempty
    have hyU : y ∈ closure {dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T_V p_V z} := by
      rw [hz_univ]; exact Set.mem_univ y
    obtain ⟨w, hwU, hwz⟩ := mem_closure_iff.mp hyU _ hPV hy
    rw [Set.mem_singleton_iff] at hwz
    rw [hwz] at hwU
    obtain ⟨s, hs_mem, hs_eq⟩ := hwU
    obtain ⟨t₀, ht₀O₀, rfl⟩ := hs_mem
    have ht₀O₀' : φ₀ t₀ ∈ O := ht₀O₀
    have hφV_eq : StackPoints.ofScheme p_V (π₁ t₀) = StackPoints.ofScheme p_V z := hs_eq
    rw [StackPoints.ofScheme_eq_iff] at hφV_eq
    obtain ⟨L, hL, l, i', j', hi', hj', ⟨e⟩⟩ := hφV_eq
    -- Factor the maps to the atlas through the residue fields.
    obtain ⟨hsubL, _⟩ := isSpecOfField_subsingleton hL
    letI := hsubL
    have hfact : ∀ (t : L ⟶ T_V) (s : T_V), t l = s →
        ∃ i : L ⟶ Spec (T_V.residueField s), i ≫ T_V.fromSpecResidueField s = t := by
      intro t s ht
      obtain ⟨K, hK, ⟨eK⟩⟩ := hL
      letI := hK.toField
      let t' : Spec (CommRingCat.of K) ⟶ T_V := eK.inv ≫ t
      have ht' : t' (IsLocalRing.closedPoint K) = s := by
        have h1 : eK.inv (IsLocalRing.closedPoint K) = l := Subsingleton.elim _ _
        show t (eK.inv (IsLocalRing.closedPoint K)) = s
        rw [h1, ht]
      subst ht'
      refine ⟨eK.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t')), ?_⟩
      have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K T_V t'
      calc (eK.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t'))) ≫
              T_V.fromSpecResidueField (t' (IsLocalRing.closedPoint K))
          = eK.hom ≫ (Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t')) ≫
              T_V.fromSpecResidueField (t' (IsLocalRing.closedPoint K))) := Category.assoc _ _ _
        _ = eK.hom ≫ t' := by rw [hdesc]
        _ = t := by
            show eK.hom ≫ eK.inv ≫ t = t
            rw [← Category.assoc, eK.hom_inv_id, Category.id_comp]
    obtain ⟨iL, hiL⟩ := hfact i' (π₁ t₀) hi'
    obtain ⟨jL, hjL⟩ := hfact j' z hj'
    -- Naturality isomorphism, in the shape used below.
    have nat_map : ∀ {S T : Scheme.{u}} (f : S ⟶ T) (g : T ⟶ T_V),
        (p_V.app (.mk (op S))).toFunctor.obj ⟨⟨f ≫ g⟩⟩ ≅
          (V.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((p_V.app (.mk (op T))).toFunctor.obj ⟨⟨g⟩⟩) := by
      intro S T f g
      have hnat := (Cat.Hom.toNatIso (p_V.naturality f.op.toLoc)).app ⟨⟨g⟩⟩
      have h1 : (((schemeStack T_V).toSchPseudofunctor.map f.op.toLoc) ≫
            p_V.app (.mk (op S))).toFunctor.obj ⟨⟨g⟩⟩ =
          (p_V.app (.mk (op S))).toFunctor.obj ⟨⟨f ≫ g⟩⟩ := rfl
      have h2 : ((p_V.app (.mk (op T)) ≫
            V.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨g⟩⟩) =
          (V.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((p_V.app (.mk (op T))).toFunctor.obj ⟨⟨g⟩⟩) := rfl
      rw [h1, h2] at hnat
      exact hnat
    -- The field points over the residue fields of `T₀` at `t₀` and of `T_V` at `π₁ t₀` and `z`.
    let Ω₀ : Scheme.{u} := Spec (T₀.residueField t₀)
    have hΩ₀ : IsSpecOfField Ω₀ :=
      ⟨T₀.residueField t₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let u₀ : Ω₀ ⟶ Spec (T_V.residueField (π₁ t₀)) := Spec.map (π₁.residueFieldMap t₀)
    have hu₀ := AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField π₁ t₀
    let a : StackFieldPoint V.W.toStack.toSchPseudofunctor :=
      ⟨Ω₀, hΩ₀, (p_V.app (.mk (op Ω₀))).toFunctor.obj
        ⟨⟨T₀.fromSpecResidueField t₀ ≫ π₁⟩⟩⟩
    let bpt : StackFieldPoint V.W.toStack.toSchPseudofunctor :=
      ⟨Spec (T_V.residueField (π₁ t₀)),
        ⟨T_V.residueField (π₁ t₀), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (p_V.app (.mk (op (Spec (T_V.residueField (π₁ t₀)))))).toFunctor.obj
          ⟨⟨T_V.fromSpecResidueField (π₁ t₀)⟩⟩⟩
    let cpt : StackFieldPoint V.W.toStack.toSchPseudofunctor :=
      ⟨Spec (T_V.residueField z),
        ⟨T_V.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (p_V.app (.mk (op (Spec (T_V.residueField z))))).toFunctor.obj
          ⟨⟨T_V.fromSpecResidueField z⟩⟩⟩
    have hax : a.x = (p_V.app (.mk (op Ω₀))).toFunctor.obj
        ⟨⟨u₀ ≫ T_V.fromSpecResidueField (π₁ t₀)⟩⟩ := by
      show (p_V.app (.mk (op Ω₀))).toFunctor.obj ⟨⟨T₀.fromSpecResidueField t₀ ≫ π₁⟩⟩ = _
      exact congrArg (fun h : Ω₀ ⟶ T_V => (p_V.app (.mk (op Ω₀))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Ω₀ ⟶ T_V)) from ⟨⟨h⟩⟩)) hu₀.symm
    -- Rel between `a` and `bpt`.
    have e_ab : (V.W.toStack.toSchPseudofunctor.map (𝟙 Ω₀).op.toLoc).toFunctor.obj a.x ≅
        (V.W.toStack.toSchPseudofunctor.map u₀.op.toLoc).toFunctor.obj bpt.x :=
      (Cat.Hom.toNatIso
        (V.W.toStack.toSchPseudofunctor.mapId (.mk (op Ω₀)))).app a.x ≪≫
        eqToIso hax ≪≫
        nat_map u₀ (T_V.fromSpecResidueField (π₁ t₀))
    have h_ab : ∃ (L' : Scheme.{u}) (_ : IsSpecOfField L') (i : L' ⟶ a.S) (j : L' ⟶ bpt.S),
        Nonempty ((V.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (V.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj bpt.x) :=
      ⟨Ω₀, hΩ₀, 𝟙 Ω₀, u₀, ⟨e_ab⟩⟩
    -- Rel between `bpt` and `cpt`.
    have e_bi : (V.W.toStack.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj bpt.x ≅
        (p_V.app (.mk (op L))).toFunctor.obj ⟨⟨i'⟩⟩ :=
      (nat_map iL (T_V.fromSpecResidueField (π₁ t₀))).symm ≪≫
        eqToIso (congrArg
          (fun h : L ⟶ T_V => (p_V.app (.mk (op L))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ T_V)) from ⟨⟨h⟩⟩)) hiL)
    have e_cj : (V.W.toStack.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj cpt.x ≅
        (p_V.app (.mk (op L))).toFunctor.obj ⟨⟨j'⟩⟩ :=
      (nat_map jL (T_V.fromSpecResidueField z)).symm ≪≫
        eqToIso (congrArg
          (fun h : L ⟶ T_V => (p_V.app (.mk (op L))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ T_V)) from ⟨⟨h⟩⟩)) hjL)
    have h_bc : ∃ (L' : Scheme.{u}) (_ : IsSpecOfField L') (i : L' ⟶ bpt.S) (j : L' ⟶ cpt.S),
        Nonempty ((V.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj bpt.x ≅
          (V.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj cpt.x) :=
      ⟨L, hL, iL, jL, ⟨e_bi ≪≫ e ≪≫ e_cj.symm⟩⟩
    -- Transitivity.
    obtain ⟨Ω, hΩ, k₁, k₂, ⟨eΩ⟩⟩ := StackPoints.rel_trans h_ab h_bc
    -- Convert to an iso between the `p_V`-images of `Ω`-points.
    let m₁ : Ω ⟶ T₀ := k₁ ≫ T₀.fromSpecResidueField t₀
    have hm1 : m₁ ≫ π₁ = k₁ ≫ (u₀ ≫ T_V.fromSpecResidueField (π₁ t₀)) := by
      show (k₁ ≫ T₀.fromSpecResidueField t₀) ≫ π₁ = _
      rw [Category.assoc, ← hu₀]
    have eV1 : (p_V.app (.mk (op Ω))).toFunctor.obj ⟨⟨m₁ ≫ π₁⟩⟩ ≅
        (V.W.toStack.toSchPseudofunctor.map k₁.op.toLoc).toFunctor.obj a.x :=
      eqToIso (congrArg (fun h : Ω ⟶ T_V => (p_V.app (.mk (op Ω))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Ω ⟶ T_V)) from ⟨⟨h⟩⟩)) hm1) ≪≫
        nat_map k₁ (u₀ ≫ T_V.fromSpecResidueField (π₁ t₀)) ≪≫
        (V.W.toStack.toSchPseudofunctor.map k₁.op.toLoc).toFunctor.mapIso
          (eqToIso hax.symm)
    have eV2 : (V.W.toStack.toSchPseudofunctor.map k₂.op.toLoc).toFunctor.obj cpt.x ≅
        (p_V.app (.mk (op Ω))).toFunctor.obj ⟨⟨k₂ ≫ T_V.fromSpecResidueField z⟩⟩ :=
      (nat_map k₂ (T_V.fromSpecResidueField z)).symm
    have eV : (p_V.app (.mk (op Ω))).toFunctor.obj ⟨⟨m₁ ≫ π₁⟩⟩ ≅
        (p_V.app (.mk (op Ω))).toFunctor.obj ⟨⟨k₂ ≫ T_V.fromSpecResidueField z⟩⟩ :=
      eV1 ≪≫ eΩ ≪≫ eV2
    -- The structure maps agree after pushing to the base.
    let ι := (V.W.inclusionOver Z).left.vcomp Z.toBase
    have hι1 : (ι.app (.mk (op Ω))).toFunctor.obj
        ((p_V.app (.mk (op Ω))).toFunctor.obj ⟨⟨m₁ ≫ π₁⟩⟩) =
        ⟨⟨m₁ ≫ π₁ ≫ f_TV⟩⟩ := by
      have h := congrArg (fun ψ => (ψ.app (.mk (op Ω))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Ω ⟶ T_V)) from ⟨⟨m₁ ≫ π₁⟩⟩)) hpV_base
      exact h
    have hι2 : (ι.app (.mk (op Ω))).toFunctor.obj
        ((p_V.app (.mk (op Ω))).toFunctor.obj ⟨⟨k₂ ≫ T_V.fromSpecResidueField z⟩⟩) =
        ⟨⟨k₂ ≫ T_V.fromSpecResidueField z ≫ f_TV⟩⟩ := by
      have h := congrArg (fun ψ => (ψ.app (.mk (op Ω))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Ω ⟶ T_V)) from
          ⟨⟨k₂ ≫ T_V.fromSpecResidueField z⟩⟩)) hpV_base
      exact h
    have h_map_eq : m₁ ≫ π₁ ≫ f_TV = k₂ ≫ T_V.fromSpecResidueField z ≫ f_TV := by
      have h := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
        ((ι.app (.mk (op Ω))).toFunctor.mapIso eV).hom
      rw [hι1, hι2] at h
      exact h
    have hcd : π₁ ≫ f_TV = π₂ ≫ gG := Limits.pullback.condition
    have h1 : m₁ ≫ π₁ ≫ f_TV = (m₁ ≫ π₂) ≫ gG := by
      rw [hcd]
      exact (Category.assoc m₁ π₂ gG).symm
    have h2 : k₂ ≫ T_V.fromSpecResidueField z ≫ f_TV = (m₁ ≫ π₂) ≫ gG := by
      rw [← h_map_eq]
      exact h1
    -- The point of `F_z` over `Ω`.
    let r : Ω ⟶ F_z := Limits.pullback.lift k₂ (m₁ ≫ π₂) h2
    have r_fst : r ≫ Limits.pullback.fst (T_V.fromSpecResidueField z ≫ f_TV) gG = k₂ :=
      Limits.pullback.lift_fst _ _ _
    have r_snd : r ≫ Limits.pullback.snd (T_V.fromSpecResidueField z ≫ f_TV) gG = m₁ ≫ π₂ :=
      Limits.pullback.lift_snd _ _ _
    have ι_z_fst : ι_z ≫ π₁ =
        Limits.pullback.fst (T_V.fromSpecResidueField z ≫ f_TV) gG ≫
          T_V.fromSpecResidueField z := Limits.pullback.lift_fst _ _ _
    have ι_z_snd : ι_z ≫ π₂ = Limits.pullback.snd (T_V.fromSpecResidueField z ≫ f_TV) gG :=
      Limits.pullback.lift_snd _ _ _
    have hι_z_π₁ : (r ≫ ι_z) ≫ π₁ = k₂ ≫ T_V.fromSpecResidueField z := by
      rw [Category.assoc, ι_z_fst, ← Category.assoc r _ (T_V.fromSpecResidueField z), r_fst]
    have hι_z_π₂ : (r ≫ ι_z) ≫ π₂ = m₁ ≫ π₂ := by
      rw [Category.assoc, ι_z_snd, r_snd]
    -- The comparison object `x₂ := q₀(r ≫ ι_z)` versus `x₁ := q₀(m₁)`.
    have htopΩ : ∀ {m : Ω ⟶ T₀},
        (((V₀.inclusionOver U).left.vcomp b).app (.mk (op Ω))).toFunctor.obj
          ((q₀.app (.mk (op Ω))).toFunctor.obj ⟨⟨m⟩⟩) = ⟨⟨m ≫ π₂⟩⟩ := by
      intro m
      have E : (((V₀.inclusionOver U).left.vcomp b).app (.mk (op Ω))).toFunctor.obj
          ((q₀.app (.mk (op Ω))).toFunctor.obj ⟨⟨m⟩⟩) =
          (((q₀.vcomp ((V₀.inclusionOver U).left.vcomp b)).app (.mk (op Ω))).toFunctor.obj
            ⟨⟨m⟩⟩) := rfl
      rw [E, htop]
      rfl
    let x₁ := (q₀.app (.mk (op Ω))).toFunctor.obj ⟨⟨m₁⟩⟩
    let x₂ := (q₀.app (.mk (op Ω))).toFunctor.obj ⟨⟨r ≫ ι_z⟩⟩
    have h_fst : (((V₀.inclusionOver U).left.vcomp b).app (.mk (op Ω))).toFunctor.obj x₁ =
        (((V₀.inclusionOver U).left.vcomp b).app (.mk (op Ω))).toFunctor.obj x₂ := by
      have h2' : (((V₀.inclusionOver U).left.vcomp b).app (.mk (op Ω))).toFunctor.obj x₂ =
          ⟨⟨m₁ ≫ π₂⟩⟩ := by
        have h := htopΩ (m := r ≫ ι_z)
        rw [hι_z_π₂] at h
        exact h
      exact (htopΩ (m := m₁)).trans h2'.symm
    -- The iso under `u`.
    have e_snd : (u.app (.mk (op Ω))).toFunctor.obj x₁ ≅
        (u.app (.mk (op Ω))).toFunctor.obj x₂ := by
      have hcell : ∀ {m : Ω ⟶ T₀},
          (u.app (.mk (op Ω))).toFunctor.obj ((q₀.app (.mk (op Ω))).toFunctor.obj ⟨⟨m⟩⟩) ≅
            (p_V.app (.mk (op Ω))).toFunctor.obj ⟨⟨m ≫ π₁⟩⟩ := by
        intro m
        have h1 : (((q₀.vcomp u).app (.mk (op Ω))).toFunctor.obj ⟨⟨m⟩⟩) =
            (u.app (.mk (op Ω))).toFunctor.obj ((q₀.app (.mk (op Ω))).toFunctor.obj
              ⟨⟨m⟩⟩) := rfl
        have h2 : ((((schemeStackMap π₁).vcomp p_V).app (.mk (op Ω))).toFunctor.obj ⟨⟨m⟩⟩) =
            (p_V.app (.mk (op Ω))).toFunctor.obj ⟨⟨m ≫ π₁⟩⟩ := rfl
        rw [← h1, ← h2]
        exact asIso ((cellL.hom.as.app (.mk (op Ω))).toNatTrans.app ⟨⟨m⟩⟩)
      have e1 : (u.app (.mk (op Ω))).toFunctor.obj x₁ ≅
          (p_V.app (.mk (op Ω))).toFunctor.obj ⟨⟨m₁ ≫ π₁⟩⟩ := hcell
      have e2' : (p_V.app (.mk (op Ω))).toFunctor.obj ⟨⟨k₂ ≫ T_V.fromSpecResidueField z⟩⟩ ≅
          (u.app (.mk (op Ω))).toFunctor.obj x₂ :=
        eqToIso (congrArg (fun h : Ω ⟶ T_V => (p_V.app (.mk (op Ω))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Ω ⟶ T_V)) from ⟨⟨h⟩⟩)) hι_z_π₁.symm) ≪≫
          (hcell (m := r ≫ ι_z)).symm
      exact e1 ≪≫ eV ≪≫ e2'
    -- The iso in the categorical pullback, then reflect along the equivalence.
    obtain ⟨cell, hcellEquiv⟩ := hV₀G.exists_lift_isEquivalence
    let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeStackMap gG)
      ((V.W.inclusionOver Z).left.vcomp Z.toBase) ((V₀.inclusionOver U).left.vcomp b) u cell).app
      ⟨op Ω⟩).toFunctor
    -- The fibre of `h_B` is discrete, so any two parallel morphisms in it agree.
    haveI hBdisc : IsDiscrete ((schemeStack B).toSchPseudofunctor.obj (.mk (op Ω))) := by
      unfold schemeStack
      infer_instance
    have hLx1 : L.obj x₁ =
        ⟨(((V₀.inclusionOver U).left.vcomp b).app (.mk (op Ω))).toFunctor.obj x₁,
          (u.app (.mk (op Ω))).toFunctor.obj x₁,
          TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} (schemeStackMap gG)
            ((V.W.inclusionOver Z).left.vcomp Z.toBase) ((V₀.inclusionOver U).left.vcomp b) u
            cell (.mk (op Ω)) x₁⟩ := rfl
    have hLx2 : L.obj x₂ =
        ⟨(((V₀.inclusionOver U).left.vcomp b).app (.mk (op Ω))).toFunctor.obj x₂,
          (u.app (.mk (op Ω))).toFunctor.obj x₂,
          TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} (schemeStackMap gG)
            ((V.W.inclusionOver Z).left.vcomp Z.toBase) ((V₀.inclusionOver U).left.vcomp b) u
            cell (.mk (op Ω)) x₂⟩ := rfl
    have eL : L.obj x₁ ≅ L.obj x₂ := by
      rw [hLx1, hLx2]
      exact CategoricalPullback.mkIso (eqToIso h_fst) e_snd (Subsingleton.elim _ _)
    haveI : L.IsEquivalence := hcellEquiv (op Ω)
    have e_x : x₁ ≅ x₂ := Functor.preimageIso L eL
    -- `φ₀ t₀` lies in the range of `φ₀ ∘ ι_z`.
    obtain ⟨ω⟩ := (isSpecOfField_subsingleton hΩ).2
    have m1_ω : m₁ ω = t₀ := by
      show T₀.fromSpecResidueField t₀ (k₁ ω) = t₀
      exact T₀.fromSpecResidueField_apply t₀ (k₁ ω)
    have hφ0_eq : φ₀ t₀ = φ₀ (ι_z (r ω)) := by
      show StackPoints.ofScheme q₀ t₀ = StackPoints.ofScheme q₀ (ι_z (r ω))
      exact Iff.mpr (StackPoints.ofScheme_eq_iff q₀ t₀ (ι_z (r ω)))
        ⟨Ω, hΩ, ω, m₁, r ≫ ι_z, m1_ω, rfl, ⟨e_x⟩⟩
    have hmem : φ₀ t₀ ∈ S_z := by
      rw [hφ0_eq]
      exact ⟨r ω, rfl⟩
    exact ⟨φ₀ t₀, ⟨ht₀O₀', hmem⟩⟩
  -- Irreducibility of `|V₀|`.
  have hS_closure : closure S_z = Set.univ := hDense.closure_eq
  have hIrr_univ : IsIrreducible (Set.univ : Set (dmFiniteTypeProperStacks.points V₀.toStack)) := by
    rw [← hS_closure]
    exact IsIrreducible.closure hS_z_irr
  haveI hIrrSpace : IrreducibleSpace (dmFiniteTypeProperStacks.points V₀.toStack) :=
    (irreducibleSpace_def _).mpr hIrr_univ
  -- The closed substack of `U` supported on the image of `V₀`.
  let T_V₀ : Set (dmFiniteTypeProperStacks.points U.X) := Set.range V₀.pointsMap
  have hT_closed : IsClosed T_V₀ := ClosedSubstack.pointsMap_isClosed_range V₀
  have hT_irr : IsIrreducible T_V₀ := by
    have h1 : IsIrreducible (Set.univ : Set (dmFiniteTypeProperStacks.points V₀.toStack)) :=
      IrreducibleSpace.isIrreducible_univ _
    have h2 := IsIrreducible.image h1 V₀.pointsMap
      ((ClosedSubstack.pointsMap_embedding V₀).continuous.continuousOn)
    rw [Set.image_univ] at h2
    exact h2
  obtain ⟨V₀_int, hV₀_int⟩ :=
    exists_integralClosedSubstack_of_isClosed_of_isIrreducible U hU T_V₀ hT_closed hT_irr
  -- `V₀_int.W = V₀`.
  have hV₀_le : V₀_int.W ≤ V₀ := by
    have hfield : ∀ a : StackFieldPoint V₀_int.W.toStack.toSchPseudofunctor,
        V₀.objects.prop ⟨op a.S⟩
          (((V₀_int.W.inclusionOver U).left.app ⟨op a.S⟩).toFunctor.obj a.x) := by
      intro a
      have hprop : V₀_int.W.objects.prop ⟨op a.S⟩
          (((V₀_int.W.inclusionOver U).left.app ⟨op a.S⟩).toFunctor.obj a.x) := a.x.property
      have hmem := (hV₀_int ⟨a.S, a.isSpecOfField,
          ((V₀_int.W.inclusionOver U).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mp hprop
      rw [Set.mem_range] at hmem
      obtain ⟨c, hc⟩ := hmem
      induction c using Quot.ind with
      | _ b =>
        have hb : V₀.pointsMap (Quot.mk _ b) = Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩ :=
          rfl
        rw [hb] at hc
        exact ClosedSubstack.mem_of_points_eq V₀
          ⟨a.S, a.isSpecOfField, ((V₀_int.W.inclusionOver U).left.app ⟨op a.S⟩).toFunctor.obj
            a.x⟩
          ⟨b.S, b.isSpecOfField, b.x.obj⟩ hc.symm b.x.property
    rw [ClosedSubstack.le_iff]
    intro T x hx
    exact IntegralClosedSubstack.map_mem_of_fieldPoints V₀_int
      (V₀_int.W.inclusionOver U).left V₀ hfield T ⟨x, hx⟩
  have hpre : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (t : (schemeStack T₀).toSchPseudofunctor.obj T),
      V₀_int.W.objects.prop T
        (((V₀.inclusionOver U).left.app T).toFunctor.obj ((q₀.app T).toFunctor.obj t)) := by
    intro T t
    haveI := hRedT₀
    exact ClosedSubstack.map_mem_of_isReduced_of_fieldPoints
      (q₀.vcomp (V₀.inclusionOver U).left) V₀_int.W (fun S hS g => by
        obtain ⟨⟨s⟩⟩ := g
        have hmem : (show dmFiniteTypeProperStacks.points U.X from
            Quot.mk _ ⟨S, hS,
              ((V₀.inclusionOver U).left.app ⟨op S⟩).toFunctor.obj
                ((q₀.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩)⟩) ∈ T_V₀ := by
          refine ⟨Quot.mk _ ⟨S, hS, (q₀.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩⟩, ?_⟩
          exact rfl
        exact (hV₀_int ⟨S, hS,
          ((V₀.inclusionOver U).left.app ⟨op S⟩).toFunctor.obj
            ((q₀.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩)⟩).mpr hmem) T t
  have hV₀_ge : V₀ ≤ V₀_int.W := by
    rw [ClosedSubstack.le_iff]
    intro T x hx
    exact ClosedSubstack.map_mem_of_etaleAtlas q₀ hq₀Et hq₀Surj (V₀.inclusionOver U).left
      V₀_int.W hpre T ⟨x, hx⟩
  have hV₀_eq : V₀_int.W = V₀ := le_antisymm hV₀_le hV₀_ge
  -- Dimension.
  have hcont : IsContainedInInverseImage D.openProjection.left V.W V₀_int.W := by
    refine (isContainedInInverseImage_iff _ _ _).mpr ?_
    intro T x hx
    exact (ClosedSubstack.mem_inverseImage_iff V.W D.openProjection.left T x).mp
      (ClosedSubstack.le_iff.mp hV₀_le T x hx)
  have hmax : ∀ Z' : IntegralSubstack.IntegralClosedSubstack U,
      IsContainedInInverseImage D.openProjection.left V.W Z'.W →
        V₀_int.W ≤ Z'.W → Z'.W ≤ V₀_int.W := by
    intro Z' hZ' _
    rw [hV₀_eq, ClosedSubstack.le_iff]
    intro T x hx
    exact (ClosedSubstack.mem_inverseImage_iff V.W D.openProjection.left T x).mpr
      (isContainedInInverseImage_apply hZ' T x hx)
  have hcomp₀ : IsInverseImageComponent D.openProjection V V₀_int := ⟨hcont, hmax⟩
  have hdim : V₀_int.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) :=
    flat_pullback_dimension_over_field K hU hZ D.openProjection hp 1 hpdim a V hV ha V₀_int
      hcomp₀
  exact ⟨V₀_int, hV₀_eq, hdim⟩

end HodgeAtoms.Stack

