module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
import HodgeAtoms.Nodes.«def».chow.stack_points.api
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_points_exists_of_scheme_eq_mk
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.atlas_cover
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Small affine charts of a closed immersion on which a bundle is trivial
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every point of a stack lies in the image of an étale surjective map from a scheme. -/
theorem exists_ofScheme_eq_of_etale_surjective {S : Scheme.{u}} {Z : StackOver S} {T : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack T) Z.X) (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) p) (x : StackPoints Z.X) :
    ∃ y : T, StackPoints.ofScheme p y = x := by
  obtain ⟨a, rfl⟩ := StackPoints.exists_rep x
  obtain ⟨t, s, hts⟩ := exists_ofScheme_eq_mk a
  obtain ⟨x', e, -, he, ⟨k⟩⟩ := exists_etale_cover_to_atlas p hp hs (schemePointObject t)
  obtain ⟨s', hs'⟩ := he.surj s
  let e₀ : x'.base ⟶ a.S := e.base
  let t' : StackInGroupoids.Hom (schemeStack x'.base) Z.X := (schemeStackMap e₀).vcomp t
  obtain ⟨v, hv, -⟩ := StackBigFlatSite.factor_over Z.X.toSchPseudofunctor Z.X.isGroupoid
    (evalArrow t e₀) e (𝟙 _) ((Category.id_comp _).trans (evalArrow_base t e₀).symm)
  let k₀ : x'.base ⟶ T := k.base
  obtain ⟨i⟩ := nonempty_iso_of_schemePointObject_arrow t' p (v ≫ k) k₀
    ((congrArg (· ≫ k₀) hv).trans (Category.id_comp _))
  refine ⟨k₀ s', ?_⟩
  rw [← ofScheme_schemeStackMap_vcomp p k₀ s', ofScheme_eq_of_iso i s',
    ofScheme_schemeStackMap_vcomp t e₀ s']
  exact (congrArg (StackPoints.ofScheme t) hs').trans hts

/-- Every point of a scheme has a neighbourhood on which a bundle is trivial, in the form: the pullback
along every map into the neighbourhood is free. -/
theorem exists_open_trivial {U : Scheme.{u}} (E : FiniteLocallyFreeSheaf U) (y : U) :
    ∃ (O : U.Opens) (_ : y ∈ O) (I : Type u) (_ : Fintype I), ∀ {V : Scheme.{u}} (h : V ⟶ U),
      Set.range h ⊆ O → Nonempty ((FiniteLocallyFreeSheaf.pullback h).obj E ≅
        FiniteLocallyFreeSheaf.free V I) := by
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).1 E.property
  obtain ⟨i, y', hy'⟩ := 𝒰.exists_eq y
  obtain ⟨I, hI, ⟨e⟩⟩ := h𝒰 i
  have := Fintype.ofFinite I
  refine ⟨(𝒰.f i).opensRange, ⟨y', hy'⟩, I, inferInstance, fun {V} h hr => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : V ⟶ 𝒰.X i, l ≫ 𝒰.f i = h := ⟨_, IsOpenImmersion.lift_fac (𝒰.f i) h hr⟩
  have e₁ : ((FiniteLocallyFreeSheaf.pullback (l ≫ 𝒰.f i)).obj E).obj ≅
      (Scheme.Modules.pullback (l ≫ 𝒰.f i)).obj E.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ E)
  have e₂ : (Scheme.Modules.pullback (l ≫ 𝒰.f i)).obj E.obj ≅
      (Scheme.Modules.pullback l).obj ((Scheme.Modules.pullback (𝒰.f i)).obj E.obj) :=
    ((Scheme.Modules.pullbackComp l (𝒰.f i)).app E.obj).symm
  have e₃ : (Scheme.Modules.pullback l).obj ((Scheme.Modules.pullback (𝒰.f i)).obj E.obj) ≅
      (Scheme.Modules.pullback l).obj (SheafOfModules.free I) := (Scheme.Modules.pullback l).mapIso e
  have e₄ : (Scheme.Modules.pullback l).obj (SheafOfModules.free I) ≅
      (FiniteLocallyFreeSheaf.free V I).obj :=
    SheafOfModules.pullbackObjFreeIso l.toRingCatSheafHom I
  exact ⟨ObjectProperty.isoMk _ (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄)⟩

/-- **Small affine charts.** Let `w : W ⟶ M` be a closed immersion to a Deligne–Mumford stack and `N` a bundle
on `W`. Near every point of `W` there is an étale chart of `w`, that is an étale chart `t` of `M` with its
base change `j` to `W`, such that the source of `j` is affine and `N` is trivial on it. -/
theorem exists_trivial_affine_chart {S : Scheme.{u}} {W M : StackOver S} (hM : IsDeligneMumford M.X)
    (w : StackOver.Hom W M) (hw : IsClosedImmersion w.left) (N : StackFiniteLocallyFreeModule W.X)
    (x : StackPoints W.X) :
    ∃ (B : ClosedBaseChangeChart w.left) (_ : IsRepresentableWith (HoldsViaSome @Etale) B.t)
      (U : Scheme.{u}) (_ : IsAffine U) (j : StackInGroupoids.Hom (schemeStack U) W.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) j) (_ : B.u = schemePointObject j) (u₀ : U)
      (_ : StackPoints.ofScheme j u₀ = x) (I : Type u) (_ : Fintype I),
      Nonempty (N.pullback (schemePointObject j) ≅ FiniteLocallyFreeSheaf.free U I) := by
  obtain ⟨T₀, t₀, ht₀, hs₀⟩ := hM.exists_etale_atlas
  obtain ⟨U₀, i₀, j₀, hi₀, hT₀⟩ := exists_scheme_closed_chart w.left hw t₀
  obtain ⟨u₁, hu₁⟩ := exists_ofScheme_eq_of_etale_surjective j₀
    (isRepresentableWith_fst_of_isTwoCartesian hT₀ ht₀)
    (isRepresentableWith_fst_of_isTwoCartesian hT₀ hs₀) x
  obtain ⟨O, hO, I, hI, htriv⟩ := exists_open_trivial (N.pullback (schemePointObject j₀)) u₁
  -- an affine open of `T₀` whose inverse image lies in `O`
  obtain ⟨O', hO', hOO'⟩ := i₀.isClosedEmbedding.isInducing.isOpen_iff.1 O.isOpen
  have hmem : i₀ u₁ ∈ (⟨O', hO'⟩ : T₀.Opens) := by
    have : u₁ ∈ i₀ ⁻¹' O' := hOO' ▸ hO
    exact this
  obtain ⟨T, hT, hxT, hTO⟩ := exists_isAffineOpen_mem_and_subset hmem
  let U : U₀.Opens := i₀ ⁻¹ᵁ T
  have hUO : ∀ y : U₀, y ∈ U → y ∈ O := fun y hy => by
    have : y ∈ i₀ ⁻¹' O' := hTO hy
    rwa [hOO'] at this
  let i : U.toScheme ⟶ T.toScheme := i₀ ∣_ T
  have hi : AlgebraicGeometry.IsClosedImmersion i := inferInstance
  have : IsAffine T.toScheme := hT
  have hU : IsAffine U.toScheme := isAffine_of_isAffineHom i
  let t : StackInGroupoids.Hom (schemeStack T.toScheme) M.X := (schemeStackMap T.ι).vcomp t₀
  let j : StackInGroupoids.Hom (schemeStack U.toScheme) W.X := (schemeStackMap U.ι).vcomp j₀
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
    compositionRepresentableEtale _ _ (schemeStackMap_representableEtale T.ι) ht₀
  have hj : IsRepresentableWith (HoldsViaSome @Etale) j :=
    compositionRepresentableEtale _ _ (schemeStackMap_representableEtale U.ι)
      (isRepresentableWith_fst_of_isTwoCartesian hT₀ ht₀)
  have hcart : IsTwoCartesian j (schemeStackMap i) w.left t :=
    isTwoCartesian_paste_left hT₀ (schemePullbackIsTwoCartesian (isPullback_morphismRestrict i₀ T).flip) rfl rfl
  obtain ⟨c, hc, hct⟩ := hcart.exists_terminal_arrow
  have hcl : AlgebraicGeometry.IsClosedImmersion (show U.toScheme ⟶ T.toScheme from c.base) := hc ▸ hi
  let u₀ : U.toScheme := ⟨u₁, hxT⟩
  refine ⟨{ T := T.toScheme, t := t, u := schemePointObject j, arrow := c, closed := hcl, cartesian := hct },
    ht, U.toScheme, hU, j, hj, rfl, u₀, (ofScheme_schemeStackMap_vcomp j₀ U.ι u₀).trans hu₁, I, hI, ?_⟩
  have hr : Set.range (show U.toScheme ⟶ U₀ from (evalArrow j₀ U.ι).base) ⊆ (show U₀.Opens from O) := by
    have hb : (show U.toScheme ⟶ U₀ from (evalArrow j₀ U.ι).base) = U.ι := evalArrow_base j₀ U.ι
    rintro _ ⟨y, rfl⟩
    exact (congrArg (fun k : U.toScheme ⟶ U₀ => k y ∈ (show U₀.Opens from O)) hb).mpr (hUO _ y.2)
  obtain ⟨e⟩ := htriv (show U.toScheme ⟶ U₀ from (evalArrow j₀ U.ι).base) hr
  exact ⟨(stackFiniteLocallyFree_trans N (evalArrow j₀ U.ι)).symm ≪≫ e⟩

end HodgeAtoms.Stack
