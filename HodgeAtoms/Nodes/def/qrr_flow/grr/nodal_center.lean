module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.def.qrr_flow.grr.nodal_saturated
import HodgeAtoms.Nodes.def.qrr_flow.grr.nodal_scheme
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_point_free.cartesian_point_range
import HodgeAtoms.Nodes.def.chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.def.chow.stack_points_scheme
import HodgeAtoms.Nodes.def.chow.transverse_gysin.open_part
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.reduced_closed_subset
import HodgeAtoms.Nodes.def.stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
public noncomputable section
open TauCeti.AlgebraicGeometry.Spaces

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver B₀)

theorem qrrNodalCenter {T M : StackOver B₀} (ht : IsSeparatedDMFiniteType T)
    (hm : IsSeparatedDMFiniteType M) (ρ : StackOver.Hom T M)
    (sm : IsSmoothOver M) (st : IsSmoothOver T) (chart : NodalSchemeChart ρ.left)
    (et : IsRepresentableWith (HoldsViaSome @Etale) chart.toBase)
    (sur : IsRepresentableWith (HoldsViaSome @Surjective) chart.toBase) :
    ∃ (N : StackOver B₀) (_ : IsSeparatedDMFiniteType N) (_ : IsSmoothOver N)
      (i : StackOver.Hom N T) (_ : IsStackRegularClosedImmersionOfCodimension 2 i.left)
      (L : Scheme.{0}) (l : L ⟶ chart.curve) (_ : AlgebraicGeometry.IsClosedImmersion l)
      (u : StackInGroupoids.Hom (schemeStack L) N.X)
      (_ : IsTwoCartesian u (schemeStackMap l) i.left chart.toCurve)
      (fp : LocallyOfFinitePresentation chart.family),
      Set.range l = (show Set chart.curve from @Scheme.Hom.smoothLocus _ _ chart.family fp)ᶜ := by
  have sq : IsTwoCartesian chart.toCurve (schemeStackMap chart.family) ρ.left chart.toBase :=
    ⟨chart.cartesian.square, chart.cartesian.apex_eq, chart.cartesian.fst_heq,
      chart.cartesian.snd_heq⟩
  have he := isRepresentableWith_fst_of_isTwoCartesian sq et
  have hu := isRepresentableWith_fst_of_isTwoCartesian sq sur
  let c : SmoothAtlas T.X.toSchPseudofunctor :=
    ⟨chart.curve, chart.toCurve, isRepresentableWith_smooth_of_etale he, hu⟩
  have : PrestableFamily chart.family := chart.prestable
  have fp : LocallyOfFinitePresentation chart.family :=
    chart.prestable.atWorstNodalOfRelativeDimensionOne.syntomic.locallyOfFinitePresentation
  let D : Set (StackPoints T.X) :=
    (StackPoints.ofScheme chart.toCurve '' (chart.family.smoothLocus : Set chart.curve))ᶜ
  have hD : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology T.X) D := by
    let := dmFiniteTypeProperStacks.pointsTopology T.X
    exact (smoothAtlas_pointOfScheme_isOpenMap T.X c _ chart.family.smoothLocus.isOpen).isClosed_compl
  obtain ⟨W, hw, -, hr⟩ := exists_closedSubstack_reduced_of_isClosed T ht D hD
  let i := W.inclusionOver T
  have him : Set.range (stackPointsMap i.left) = D := by
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨⟨⟨S, hs, y⟩⟩, rfl⟩
      erw [stackPointsMap_mk]
      exact (hw ⟨S, hs, y.obj⟩).mp y.property
    · obtain ⟨⟨S, hs, y⟩⟩ := x
      intro h
      exact ⟨Quot.mk _ ⟨S, hs, ⟨y, (hw ⟨S, hs, y⟩).mpr h⟩⟩, by erw [stackPointsMap_mk]; rfl⟩
  have hi : Stack.IsClosedImmersion i.left := W.isClosedImmersion
  obtain ⟨Q, j, hj, b, hsq, hb, hs, hbsm⟩ := exists_isClosedImmersion_chart hi c he hu
  let B : SmoothAtlas (W.toStackOver T).X.toSchPseudofunctor := ⟨Q, b, hbsm, hs⟩
  have : IsReduced Q := hr Q b hb hs
  have hset : Set.range j = (chart.family.smoothLocus : Set chart.curve)ᶜ := by
    ext x
    have hh := stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _ (isTwoCartesian_swap hsq)
      (StackPoints.ofScheme (𝟙 (schemeStack c.U).toSchPseudofunctor) x)
    rw [stackPointsMap_ofScheme_id, him, range_stackPointsMap_schemeStackMap] at hh
    refine Iff.trans (b := StackPoints.ofScheme c.map x ∈ D) ?_ ?_
    · rw [hh]
      exact ⟨fun h => Set.mem_image_of_mem _ h, fun ⟨y,hy,e⟩ =>
        (isHomeomorph_stackPointsOfScheme_id c.U).injective e ▸ hy⟩
    change (¬ ∃ y ∈ chart.family.smoothLocus, StackPoints.ofScheme chart.toCurve y =
      StackPoints.ofScheme chart.toCurve x) ↔ x ∉ chart.family.smoothLocus
    refine ⟨fun h hx => h ⟨x,hx,rfl⟩, ?_⟩
    rintro hx ⟨y,hy,e⟩
    exact hx (qrrNodalSaturated chart y x e hy)
  have : Smooth (T.atlasStr c) :=
    (isSmoothOver_iff_forall_atlas T ht.1.isAlgebraicStack).mp st c
  obtain ⟨hsm,hreg⟩ := qrrNodalScheme chart.family (T.atlasStr c) j hset
  refine ⟨W.toStackOver T, isSeparatedDMFiniteType_closedSubstack T ht W, ⟨B, ?_⟩, i,
    isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square c j b hsq hreg
      (fun a => isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack ht.2.2 a),
    Q,j,hj,b,hsq,fp,hset⟩
  change Smooth ((W.toStackOver T).atlasStr B)
  rw [atlasStr_eq_comp_of_iso i B c j (IsTwoCartesian.twoCell hsq)]
  exact hsm

end HodgeAtoms
