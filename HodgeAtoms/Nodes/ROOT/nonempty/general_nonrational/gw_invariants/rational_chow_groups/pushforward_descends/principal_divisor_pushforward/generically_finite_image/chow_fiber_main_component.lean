module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_fiber_main_component.main_component_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.stacks_088U_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.algebraic_space_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.proper_stack_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_points_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc.separated_scheme_to_stack_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_atlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.alg_space_reduction_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_point_lifts_to_reduction
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.decent_etale_points_generalizing
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.scheme_dense_open_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed.spaceRep_fibFactor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem presheaf_comp_yoneda_cfmc {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange]
    (hcomp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (hiso : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso f → P f)
    {A B : Scheme.{u}} {F : SchemePresheaf.{u}}
    (f : A ⟶ B) (g : yoneda.obj B ⟶ F) (hf : P f) (hg : P.presheaf g) :
    P.presheaf (yoneda.map f ≫ g) := by
  have hrep : yoneda.relativelyRepresentable (yoneda.map f ≫ g) := by
    intro T h
    let Pg := hg.rep.pullback h
    let p₁ : Pg ⟶ B := hg.rep.fst' h
    let p₂ : Pg ⟶ T := hg.rep.snd h
    let Q := pullback f p₁
    refine ⟨Q, pullback.snd f p₁ ≫ p₂, yoneda.map (pullback.fst f p₁), ?_⟩
    rw [yoneda.map_comp]
    exact ((IsPullback.of_hasPullback f p₁).map yoneda).paste_vert (hg.rep.isPullback' h)
  refine MorphismProperty.relative_of_snd hrep fun T h => ?_
  let Pg := hg.rep.pullback h
  let p₁ : Pg ⟶ B := hg.rep.fst' h
  let p₂ : Pg ⟶ T := hg.rep.snd h
  let Q := pullback f p₁
  have hpb_Q : IsPullback (yoneda.map (pullback.fst f p₁))
      (yoneda.map (pullback.snd f p₁ ≫ p₂)) (yoneda.map f ≫ g) h := by
    rw [yoneda.map_comp]
    exact ((IsPullback.of_hasPullback f p₁).map yoneda).paste_vert (hg.rep.isPullback' h)
  let e : hrep.pullback h ≅ Q :=
    yoneda.preimageIso ((hrep.isPullback h).isoPullback ≪≫ hpb_Q.isoPullback.symm)
  have he : e.hom ≫ pullback.snd f p₁ ≫ p₂ = hrep.snd h := by
    apply yoneda.map_injective
    rw [yoneda.map_comp]
    have hmap : yoneda.map e.hom = ((hrep.isPullback h).isoPullback ≪≫ hpb_Q.isoPullback.symm).hom :=
      yoneda.map_preimage _
    rw [hmap]
    simp
  have hQ_P : P (pullback.snd f p₁ ≫ p₂) :=
    hcomp _ _ (P.of_isPullback (IsPullback.of_hasPullback f p₁) hf) (hg.property_snd h)
  rw [← he]
  exact hcomp e.hom _ (hiso e.hom inferInstance) hQ_P

private theorem isOpenMap_pointsMap_etale_cfmc
    {F : SchemePresheaf.{u}} {U : Scheme.{u}} (a : yoneda.obj U ⟶ F)
    (ha : MorphismProperty.presheaf @Etale a) :
    IsOpenMap (fun x : U => Points.map a (schemePoint U x)) := by
  have hfield : ∀ {T : Scheme.{u}}, IsSpecOfField T → Nonempty T := by
    intro T ⟨L, hL, ⟨e⟩⟩
    let : Field L := hL.toField
    exact ⟨e.inv (Classical.choice (inferInstance : Nonempty (Spec (.of L))))⟩
  intro V hV
  rw [show Points.instTopologicalSpace F = ⨆ (T : Scheme.{u}) (u : yoneda.obj T ⟶ F),
    TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y)) inferInstance from rfl]
  rw [isOpen_iSup_iff]; intro T
  rw [isOpen_iSup_iff]; intro u
  rw [isOpen_coinduced]
  let P := ha.rep.pullback u
  let p₁ : P ⟶ U := ha.rep.fst' u
  let p₂ : P ⟶ T := ha.rep.snd u
  have : Etale p₂ := ha.property_snd u
  have hset : (fun y : T => Points.map u (schemePoint T y)) ⁻¹'
      ((fun x : U => Points.map a (schemePoint U x)) '' V) = p₂ '' (p₁ ⁻¹' V) := by
    ext y
    constructor
    · rintro ⟨x, hxV, hx⟩
      obtain ⟨L, hL, i₁, i₂, hcomm⟩ :=
        points_mk_eq_iff.1 (by simpa [schemePoint, Points.map_mk] using hx.symm)
      have hEq : yoneda.map (i₂ ≫ U.fromSpecResidueField x) ≫ a =
          yoneda.map (i₁ ≫ T.fromSpecResidueField y) ≫ u := by
        apply yonedaEquiv.injective
        have h1 := u.naturality_apply i₁.op (T.fromSpecResidueField y)
        have h2 := a.naturality_apply i₂.op (U.fromSpecResidueField x)
        change F.map i₁.op (u.app (op (Spec (T.residueField y))) (T.fromSpecResidueField y)) =
          F.map i₂.op (a.app (op (Spec (U.residueField x))) (U.fromSpecResidueField x)) at hcomm
        simpa [yonedaEquiv, ← h1, ← h2] using hcomm.symm
      let m : L ⟶ P := ha.rep.lift' (i₂ ≫ U.fromSpecResidueField x)
        (i₁ ≫ T.fromSpecResidueField y) hEq
      obtain ⟨l⟩ := hfield hL
      refine ⟨m l, ?_, ?_⟩
      · change p₁ (m l) ∈ V
        have h1 := congrArg (fun k : L ⟶ U => k l)
          (ha.rep.lift'_fst (i₂ ≫ U.fromSpecResidueField x)
            (i₁ ≫ T.fromSpecResidueField y) hEq)
        simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h1
        rwa [h1]
      · have h2 := congrArg (fun k : L ⟶ T => k l)
          (ha.rep.lift'_snd (i₂ ≫ U.fromSpecResidueField x)
            (i₁ ≫ T.fromSpecResidueField y) hEq)
        simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h2
        exact h2
    · rintro ⟨z, hzV, rfl⟩
      refine ⟨p₁ z, hzV, ?_⟩
      calc Points.map a (schemePoint U (p₁ z))
          = Points.map (yoneda.map p₁ ≫ a) (schemePoint P z) := by
            rw [pointsMap_comp, schemePoint_map]
        _ = Points.map (yoneda.map p₂ ≫ u) (schemePoint P z) := by
            rw [(ha.rep.isPullback' u).w]
        _ = Points.map u (schemePoint T (p₂ z)) := by
            rw [pointsMap_comp, schemePoint_map]
  rw [hset]
  exact p₂.isOpenMap _ (p₁.continuous.isOpen_preimage V hV)

private theorem isOpenEmbedding_pointsMap_open_cfmc
    {F : SchemePresheaf.{u}} {U : Scheme.{u}} (a : yoneda.obj U ⟶ F)
    (ha : MorphismProperty.presheaf @IsOpenImmersion a) :
    Topology.IsOpenEmbedding (fun x : U => Points.map a (schemePoint U x)) := by
  have hcont : Continuous (fun x : U => Points.map a (schemePoint U x)) :=
    continuous_iff_coinduced_le.mpr
      (le_iSup₂ (f := fun (V : Scheme.{u}) (u : yoneda.obj V ⟶ F) =>
        TopologicalSpace.coinduced (fun y : V => Points.map u (schemePoint V y)) inferInstance) U a)
  have hfield : ∀ {T : Scheme.{u}}, IsSpecOfField T → Nonempty T := by
    intro T ⟨L, hL, ⟨e⟩⟩
    let : Field L := hL.toField
    exact ⟨e.inv (Classical.choice (inferInstance : Nonempty (Spec (.of L))))⟩
  have ha_mono : Mono a :=
    MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone (fun _ _ f hf => by
        have : IsOpenImmersion f := hf
        exact inferInstance) _ ha)
  have hinj : Function.Injective (fun x : U => Points.map a (schemePoint U x)) := by
    intro x₁ x₂ hx
    obtain ⟨L, hL, i₁, i₂, hcomm⟩ :=
      points_mk_eq_iff.1 (by simpa [schemePoint, Points.map_mk] using hx)
    have hEq : a.app (op L) (i₁ ≫ U.fromSpecResidueField x₁) =
        a.app (op L) (i₂ ≫ U.fromSpecResidueField x₂) := by
      have h1 := a.naturality_apply i₁.op (U.fromSpecResidueField x₁)
      have h2 := a.naturality_apply i₂.op (U.fromSpecResidueField x₂)
      change F.map i₁.op (a.app (op (Spec (U.residueField x₁))) (U.fromSpecResidueField x₁)) =
        F.map i₂.op (a.app (op (Spec (U.residueField x₂))) (U.fromSpecResidueField x₂)) at hcomm
      simpa [← h1, ← h2] using hcomm
    have hmor : i₁ ≫ U.fromSpecResidueField x₁ = i₂ ≫ U.fromSpecResidueField x₂ :=
      (CategoryTheory.mono_iff_injective (a.app (op L))).1 inferInstance hEq
    obtain ⟨l⟩ := hfield hL
    have hpt := congrArg (fun m : L ⟶ U => m l) hmor
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at hpt
    exact hpt
  have ha_et : MorphismProperty.presheaf @Etale a :=
    MorphismProperty.relative_monotone (fun _ _ f hf => by
      have : IsOpenImmersion f := hf; exact inferInstance) _ ha
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    (isOpenMap_pointsMap_etale_cfmc a ha_et)

private theorem isProperAlgSpaceMap_of_presheaf_isProper_cfmc
    {X Y : AlgSpace.{u}} {f : X.obj ⟶ Y.obj}
    (hf : MorphismProperty.presheaf @IsProper f) :
    IsProperAlgSpaceMap f :=
  IsProperAlgSpaceMap.mk fun T g => by
    have hP : IsProper (hf.rep.snd g) := hf.property_snd g
    have hHom : IsProperHom (yoneda.map (hf.rep.snd g)) :=
      (scheme_agreement (hf.rep.snd g)).2.2.2.2.2.2.2.2.mpr hP
    let e : pullback f g ≅ yoneda.obj (hf.rep.pullback g) := (hf.rep.isPullback g).isoPullback.symm
    have he : e.hom ≫ yoneda.map (hf.rep.snd g) = pullback.snd f g := by simp [e]
    exact (isProperHom_iff_of_iso e he).mpr hHom

private theorem isReduced_image_cfmc {V X₀ : Scheme.{u}} (f : V ⟶ X₀)
    [QuasiCompact f] [IsReduced V] : IsReduced f.image := by
  let 𝒰 := f.image.openCoverOfIsOpenCover (fun Ua : X₀.affineOpens => f.imageι ⁻¹ᵁ Ua.1) (by
    apply TopologicalSpace.Opens.ext
    ext x
    simp only [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top, Set.mem_iUnion,
      Set.mem_univ, iff_true]
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.imageι x)) isOpen_univ
    exact ⟨⟨U, hU⟩, hxU⟩)
  have h𝒰_red : ∀ Ua : X₀.affineOpens, IsReduced (𝒰.X Ua) := fun Ua => by
    let W : f.image.Opens := f.imageι ⁻¹ᵁ Ua.1
    have : IsAffine (W : Scheme.{u}) := IsAffineHom.isAffine_preimage (f := f.imageι) Ua.1 Ua.2
    have : _root_.IsReduced Γ(f.image, W) :=
      isReduced_of_injective (f.toImage.app W).hom (f.toImage_app_injective Ua)
    have : _root_.IsReduced Γ((W : Scheme.{u}), ⊤) :=
      isReduced_of_injective (W.topIso.hom).hom W.topIso.commRingCatIsoToRingEquiv.injective
    exact isReduced_of_isAffine_isReduced (W : Scheme.{u})
  exact @IsReduced.of_openCover f.image 𝒰 h𝒰_red

/-- If `P = A ×_Z B` is the fibre product of two schemes over an algebraic space `Z` and
`B ⟶ Z` is universally closed on stack points, then `p₁ : P ⟶ A` is universally closed. -/
private theorem universallyClosed_of_pullback_closedStack
    {Z : AlgSpace.{u}} {A B P : Scheme.{u}}
    (g : yoneda.obj A ⟶ Z.obj) (h : yoneda.obj B ⟶ Z.obj)
    (p₁ : P ⟶ A) (p₂ : P ⟶ B)
    (hpbP : IsPullback (yoneda.map p₁) (yoneda.map p₂) g h)
    (hS : StackInGroupoids.Hom (schemeStack B) (ofAlgSpace Z))
    (hhS : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ B),
      (hS.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩ = ⟨⟨h.app b x⟩⟩)
    (hClosed : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace Z)),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _)
        (Classical.choose (points_map_continuous
          (X := twoFibreProductStack hS t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} hS t)))) :
    UniversallyClosed p₁ := by
  let _ : ∀ {C : Type u} [Category.{u, u} C], Category.{u, u + 1} (ULift.{u + 1, u} C) :=
    fun {C} _ => CategoryTheory.uliftCategory C
  have subDisc : ∀ {Q : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj ⟨b⟩} (m n : x ⟶ y),
      m = n := by
    intro Q b x y m n; rcases m with ⟨hm⟩; rcases n with ⟨hn⟩; rfl
  have eqOfDiscHom : ∀ {Q : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj ⟨b⟩},
      (x ⟶ y) → x = y := by
    intro Q b x y m
    rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
    have hxy : x = y := Discrete.eq_of_hom m
    subst hxy; rfl
  have subPB : ∀ {T : Scheme.{u}} {t : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace Z)}
      {b : Scheme.{u}ᵒᵖ}
      {x y : Limits.CategoricalPullback (hS.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
      (m n : x ⟶ y), m = n := by
    intro T t b x y m n
    ext
    · exact subDisc m.fst n.fst
    · exact subDisc m.snd n.snd
  rw [universallyClosed_iff]
  intro X' Y' i₁ i₂ f' hpb
  have hpb_tot : IsPullback (yoneda.map (i₁ ≫ p₂)) (yoneda.map f') h (yoneda.map i₂ ≫ g) := by
    rw [yoneda.map_comp]
    exact (hpb.map yoneda).flip.paste_horiz hpbP.flip
  let t : StackInGroupoids.Hom (schemeStack Y') (ofAlgSpace Z) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₂ ≫ g)
  let equivX : ∀ b : Scheme.{u}ᵒᵖ,
      (schemeStack X').toSchPseudofunctor.obj ⟨b⟩ ⥤
        Limits.CategoricalPullback (hS.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x =>
        { fst := ⟨⟨x.down.as ≫ i₁ ≫ p₂⟩⟩
          snd := ⟨⟨x.down.as ≫ f'⟩⟩
          iso := eqToIso (by
            rw [hhS b (x.down.as ≫ i₁ ≫ p₂)]
            have hw := congrArg (fun ν : yoneda.obj X' ⟶ Z.obj => ν.app b x.down.as) hpb_tot.w
            exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (Z.obj.obj b)))) hw) }
      map := fun {x y} m => by obtain rfl := eqOfDiscHom m; exact 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun {x y z} m n => by
        obtain rfl := eqOfDiscHom m; obtain rfl := eqOfDiscHom n; simp }
  have hequivX : ∀ b, (equivX b).IsEquivalence := fun b =>
    { faithful := ⟨fun {x y} m n _ => subDisc m n⟩
      full := ⟨fun {x y} k => by
        have h1 : x.down.as ≫ i₁ ≫ p₂ = y.down.as ≫ i₁ ≫ p₂ :=
          congrArg (fun z => z.down.as) (eqOfDiscHom k.fst)
        have h2 : x.down.as ≫ f' = y.down.as ≫ f' :=
          congrArg (fun z => z.down.as) (eqOfDiscHom k.snd)
        have hxy : x = y := by
          rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
          have : x = y := yoneda.map_injective (hpb_tot.hom_ext
            (by rw [← yoneda.map_comp, ← yoneda.map_comp, h1])
            (by rw [← yoneda.map_comp, ← yoneda.map_comp, h2]))
          subst this; rfl
        subst hxy
        exact ⟨𝟙 _, subPB _ _⟩⟩
      essSurj := ⟨fun p => by
        rcases p with ⟨⟨⟨a⟩⟩, ⟨⟨c⟩⟩, e⟩
        have h1 : (hS.app ⟨b⟩).toFunctor.obj ⟨⟨a⟩⟩ = ⟨⟨h.app b a⟩⟩ := hhS b a
        have heq : (⟨⟨h.app b a⟩⟩ : ULift.{u + 1} (Discrete (Z.obj.obj b))) =
            ⟨⟨(yoneda.map i₂ ≫ g).app b c⟩⟩ := h1.symm.trans (eqOfDiscHom e.hom)
        have hcomm : yoneda.map a ≫ h = yoneda.map c ≫ yoneda.map i₂ ≫ g := by
          apply yonedaEquiv.injective
          exact congrArg (fun z => z.down.as) heq
        let x : b.unop ⟶ X' := yoneda.preimage (hpb_tot.lift (yoneda.map a) (yoneda.map c) hcomm)
        have hx1 : x ≫ i₁ ≫ p₂ = a := yoneda.map_injective (by
          rw [yoneda.map_comp, yoneda.map_preimage]; exact hpb_tot.lift_fst _ _ _)
        have hx2 : x ≫ f' = c := yoneda.map_injective (by
          rw [yoneda.map_comp, yoneda.map_preimage]; exact hpb_tot.lift_snd _ _ _)
        refine ⟨⟨⟨x⟩⟩, ⟨Limits.CategoricalPullback.mkIso
          (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ B)))) hx1))
          (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ Y')))) hx2))
          (subDisc _ _)⟩⟩⟩ }
  let R : SpaceRep hS t :=
    { space := yoneda.obj X'
      isAlgebraicSpace := (AlgSpace.ofScheme.obj X').2
      equiv := equivX
      isEquivalence := hequivX
      naturality := fun {b b'} u => NatIso.ofComponents
        (fun x => Limits.CategoricalPullback.mkIso
          (eqToIso (by
            change (⟨⟨(u.unop ≫ x.down.as) ≫ i₁ ≫ p₂⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ B))) =
              ⟨⟨u.unop ≫ x.down.as ≫ i₁ ≫ p₂⟩⟩
            rw [Category.assoc]))
          (eqToIso (by
            change (⟨⟨(u.unop ≫ x.down.as) ≫ f'⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ Y'))) =
              ⟨⟨u.unop ≫ x.down.as ≫ f'⟩⟩
            rw [Category.assoc]))
          (subDisc _ _))
        (fun {x y} m => subPB _ _) }
  have hR_toBase : R.toBase = yoneda.map f' := by ext b x; rfl
  obtain ⟨ψ, eY, hfac⟩ :=
    spaceRep_fibFactor hS Y' t R X' (Iso.refl _) f' (by simp [hR_toBase])
  have hcl := hClosed Y' t
  change IsClosedMap (Classical.choose (points_map_continuous
    (X := twoFibreProductStack hS t) (Y := schemeStack Y')
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} hS t)) :
      StackPoints (twoFibreProductStack hS t) → StackPoints (schemeStack Y')) at hcl
  rw [hfac] at hcl
  have hcomp : (f' : X' → Y') = eY.symm ∘ (eY ∘ f' ∘ ψ.symm) ∘ ψ := by ext x; simp
  change IsClosedMap (f' : X' → Y')
  rw [hcomp]
  exact eY.symm.isClosedMap.comp (hcl.comp ψ.isClosedMap)

/-- Dimension of an algebraic space with a whole-support integral closed substack equals the
Krull dimension of any dense open subscheme. -/
private theorem dimension_eq_dense_open_cfmc {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (W : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hW_surj : Function.Surjective W.W.pointsMap)
    (U : Scheme.{u}) (j : yoneda.obj U ⟶ M.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hj_dense : DenseRange (Points.map j)) :
    topologicalKrullDim U = W.dimension := by
  have hDecent : decentAlgebraicSpace M.left := by
    intro x L hL α hα
    have hYqc : IsAlgebraicStack (StackOver.ofAlgSpace M).X ∧
        ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom
          (schemeStack T) (StackOver.ofAlgSpace M).X),
          (StackOver.ofAlgSpace M).str
              ((a.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
            (StackOver.ofAlgSpace M).str
              ((b.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
          ∀ R : SpaceRep a b, IsQuasiCompactHom R.isomToBase := by
      refine ⟨W.isSeparated.1, fun T a b hab R => (W.isSeparated.2 T a b hab R).2.1.1⟩
    let Lspec : Scheme.{u} := Spec (.of L)
    have hbase : QuasiCompact ((StackOver.ofAlgSpace M).str
        ((α.app (.mk (op Lspec))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Lspec ⟶ Lspec)) from ⟨⟨𝟙 Lspec⟩⟩))) := inferInstance
    exact separated_scheme_to_stack_quasi_compact hYqc α hbase
  have hPoints : topologicalKrullDim U = topologicalKrullDim (Points M.left.obj) := by
    apply le_antisymm
    · exact (isOpenEmbedding_pointsMap_open_cfmc j hj).isInducing.topologicalKrullDim_le
    · obtain ⟨U_at, a_at, ha_et, ha_surj, hU_at_qc, hU_at_lft⟩ :=
        exists_compact_etale_atlas_lft M W.isFiniteType
      let fStr : U_at ⟶ Spec (.of K) := yoneda.preimage (a_at ≫ M.hom.hom)
      have : LocallyOfFiniteType fStr := hU_at_lft
      have : CompactSpace U_at := hU_at_qc
      have : IsLocallyNoetherian U_at := LocallyOfFiniteType.isLocallyNoetherian fStr
      have : IsNoetherian U_at := ⟨⟩
      have _ : TopologicalSpace.NoetherianSpace U_at :=
        AlgebraicGeometry.IsNoetherian.noetherianSpace
      let f : U_at → Points M.left.obj := fun y => Points.map a_at (schemePoint U_at y)
      have hfCont : Continuous f :=
        continuous_iSup_rng (i := U_at) (continuous_iSup_rng (i := a_at) continuous_coinduced_rng)
      have hfOpen : IsOpenMap f := isOpenMap_pointsMap_etale_cfmc a_at ha_et
      have hfSurj : Function.Surjective f := etale_atlas_points_surjective M.left a_at ⟨ha_et, ha_surj⟩
      have hfGen : GeneralizingMap f := decentEtale_points_generalizing M.left hDecent U_at a_at ha_et
      have : QuasiSober (Points M.left.obj) := by
        refine { sober := @fun T hTirr hTclosed => ?_ }
        let P : Set U_at := f ⁻¹' T
        have hPclosed : IsClosed P := hTclosed.preimage hfCont
        obtain ⟨P0, hP0fin, hP0closed, hP0irr, hPeq⟩ :=
          TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hPclosed
        have hfP : f '' P = T := by
          rw [Set.image_preimage_eq_inter_range, hfSurj.range_eq, Set.inter_univ]
        have hTeq : T = ⋃₀ (Set.image (fun t => closure (f '' t)) P0) := by
          apply Set.Subset.antisymm
          · intro y hy
            obtain ⟨x, hxP, rfl⟩ := hfP.symm ▸ hy
            obtain ⟨t, htP0, hxt⟩ := Set.mem_sUnion.mp (hPeq ▸ hxP)
            exact Set.mem_sUnion.mpr
              ⟨closure (f '' t), Set.mem_image_of_mem _ htP0, subset_closure ⟨x, hxt, rfl⟩⟩
          · intro y hy
            obtain ⟨V, ⟨t, htP0, rfl⟩, hyV⟩ := Set.mem_sUnion.mp hy
            refine closure_minimal ?_ hTclosed hyV
            rintro _ ⟨x, hxt, rfl⟩
            exact (hPeq.symm ▸ Set.subset_sUnion_of_mem htP0 hxt : x ∈ P)
        classical
        let famFinset : Finset (Set (Points M.left.obj)) :=
          (hP0fin.image (fun t => closure (f '' t))).toFinset
        have hfamEq : (famFinset : Set (Set (Points M.left.obj))) =
            Set.image (fun t => closure (f '' t)) P0 := by simp [famFinset]
        have hFamClosed : ∀ V ∈ famFinset, IsClosed V := by
          intro V hV
          have hV' : V ∈ (fun t => closure (f '' t)) '' P0 := by simpa [famFinset] using hV
          obtain ⟨t, _, rfl⟩ := hV'
          exact isClosed_closure
        obtain ⟨V, hVmem, hTV⟩ :=
          (isIrreducible_iff_sUnion_isClosed.mp hTirr) famFinset hFamClosed (by rw [hfamEq, ← hTeq])
        have hVmem' : V ∈ (fun t => closure (f '' t)) '' P0 := by simpa [famFinset] using hVmem
        obtain ⟨t0, ht0mem, rfl⟩ := hVmem'
        have hTclosure : T = closure (f '' t0) := by
          refine Set.Subset.antisymm hTV (closure_minimal ?_ hTclosed)
          rintro _ ⟨x, hxt0, rfl⟩
          exact (hPeq.symm ▸ Set.subset_sUnion_of_mem ht0mem hxt0 : x ∈ P)
        obtain ⟨η, hη⟩ := QuasiSober.sober (hP0irr t0 ht0mem) (hP0closed t0 ht0mem)
        refine ⟨f η, ?_⟩
        change closure ({f η} : Set (Points M.left.obj)) = T
        rw [hTclosure, ← hη.def]
        apply Set.Subset.antisymm
        · exact closure_mono (Set.singleton_subset_iff.mpr ⟨η, subset_closure rfl, rfl⟩)
        · exact closure_minimal ((image_closure_subset_closure_image hfCont).trans
            (by simp)) isClosed_closure
      have hle_Uat : topologicalKrullDim (Points M.left.obj) ≤ topologicalKrullDim U_at :=
        hfGen.topologicalKrullDim_le_of_surjective hfCont hfSurj
      let Q : Scheme.{u} := hj.rep.pullback a_at
      let q₁ : Q ⟶ U := hj.rep.fst' a_at
      let q₂ : Q ⟶ U_at := hj.rep.snd a_at
      have hq₂_open : IsOpenImmersion q₂ := hj.property_snd a_at
      have hpb_Q : IsPullback (yoneda.map q₁) (yoneda.map q₂) j a_at := hj.rep.isPullback' a_at
      have : Etale q₁ := ha_et.property j (yoneda.map q₂) q₁ hpb_Q.flip
      have : Surjective q₁ := ha_surj.property j (yoneda.map q₂) q₁ hpb_Q.flip
      have hQ_U : topologicalKrullDim Q = topologicalKrullDim U :=
        q₁.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite
      have hq₂_dense : Dense (q₂.opensRange : Set U_at) := by
        have hfield : ∀ {T : Scheme.{u}}, IsSpecOfField T → Nonempty T := by
          intro T ⟨L, hL, ⟨e⟩⟩
          let : Field L := hL.toField
          exact ⟨e.inv (Classical.choice (inferInstance : Nonempty (Spec (.of L))))⟩
        rw [dense_iff_inter_open]
        rintro O hO ⟨y₀, hy₀⟩
        obtain ⟨_, ⟨y, hyO, hfy⟩, ⟨p, hp⟩⟩ :=
          hj_dense.inter_open_nonempty _ (hfOpen O hO) ⟨f y₀, y₀, hy₀, rfl⟩
        obtain ⟨a_p, rfl⟩ := Points.exists_rep p
        obtain ⟨K₀, hK₀, ⟨eL⟩⟩ := a_p.isSpecOfField
        let : Field K₀ := hK₀.toField
        let ax : a_p.S ⟶ U := a_p.x
        let g : Spec (.of K₀) ⟶ U := eL.inv ≫ ax
        have hres := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K₀ U g
        have hu_ex : ∃ u : U, schemePoint U u = Points.mk a_p := by
          refine ⟨g (IsLocalRing.closedPoint K₀), ?_⟩
          rw [schemePoint]
          refine Points.sound ⟨a_p.S, a_p.isSpecOfField,
            eL.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo g)), 𝟙 a_p.S, ?_⟩
          change (eL.hom ≫ Spec.map _) ≫ U.fromSpecResidueField _ = 𝟙 a_p.S ≫ ax
          rw [Category.assoc, hres, Category.id_comp, Iso.hom_inv_id_assoc]
        obtain ⟨u, hpu⟩ := hu_ex
        have hpt_eq : Points.map j (schemePoint U u) = Points.map a_at (schemePoint U_at y) := by
          rw [hpu, hp, ← hfy]
        obtain ⟨L, hL, i₁, i₂, hcomm⟩ :=
          points_mk_eq_iff.1 (by simpa [schemePoint, Points.map_mk] using hpt_eq)
        have hEq : yoneda.map (i₁ ≫ U.fromSpecResidueField u) ≫ j =
            yoneda.map (i₂ ≫ U_at.fromSpecResidueField y) ≫ a_at := by
          apply yonedaEquiv.injective
          have h1 := j.naturality_apply i₁.op (U.fromSpecResidueField u)
          have h2 := a_at.naturality_apply i₂.op (U_at.fromSpecResidueField y)
          change M.left.obj.map i₁.op (j.app (op (Spec (U.residueField u))) (U.fromSpecResidueField u)) =
            M.left.obj.map i₂.op (a_at.app (op (Spec (U_at.residueField y))) (U_at.fromSpecResidueField y)) at hcomm
          simpa [yonedaEquiv, ← h1, ← h2] using hcomm
        let m : L ⟶ Q := hj.rep.lift' (i₁ ≫ U.fromSpecResidueField u)
          (i₂ ≫ U_at.fromSpecResidueField y) hEq
        obtain ⟨l⟩ := hfield hL
        have hm_y : q₂ (m l) = y := by
          have hfac := congrArg (fun k : L ⟶ U_at => k l) (hj.rep.lift'_snd _ _ hEq)
          change q₂ (m l) = (U_at.fromSpecResidueField y) (i₂ l) at hfac
          rw [hfac, Scheme.fromSpecResidueField_apply]
        exact ⟨y, hyO, m l, hm_y⟩
      have hUat_eq : topologicalKrullDim (q₂.opensRange : U_at.Opens) = topologicalKrullDim U_at :=
        HodgeAtoms.scheme_denseOpen_dimension_eq fStr q₂.opensRange hq₂_dense
      have hQ_range : topologicalKrullDim Q = topologicalKrullDim (q₂.opensRange : U_at.Opens) := by
        let eQ : Q ≃ₜ (q₂.opensRange : U_at.Opens) :=
          TopCat.homeoOfIso (Scheme.forgetToTop.mapIso q₂.isoOpensRange)
        exact IsHomeomorph.topologicalKrullDim_eq eQ eQ.isHomeomorph
      calc topologicalKrullDim (Points M.left.obj)
          ≤ topologicalKrullDim U_at := hle_Uat
        _ = topologicalKrullDim (q₂.opensRange : U_at.Opens) := hUat_eq.symm
        _ = topologicalKrullDim Q := hQ_range.symm
        _ = topologicalKrullDim U := hQ_U
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M.left)
  obtain ⟨e, _⟩ := points_space_agreement_homeomorph M.left
  have hM : topologicalKrullDim (Points M.left.obj) =
      topologicalKrullDim (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
    IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph
  let X := StackOver.ofAlgSpace M
  have hStack : X.X = HodgeAtoms.Stack.ofAlgSpace M.left := by
    change (StackOver.toOver X).left = HodgeAtoms.Stack.ofAlgSpace M.left
    exact StackOver.ofAlgSpace_toOver_left M
  have hDimStack :
      @topologicalKrullDim (dmFiniteTypeProperStacks.points (ofAlgSpace M.left))
          (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M.left)) =
        @topologicalKrullDim (dmFiniteTypeProperStacks.points X.X)
          (dmFiniteTypeProperStacks.pointsTopology X.X) :=
    congrArg (fun A : StackInGroupoids.{u} =>
      @topologicalKrullDim (dmFiniteTypeProperStacks.points A)
        (dmFiniteTypeProperStacks.pointsTopology A)) hStack.symm
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have hHomeo : IsHomeomorph W.W.pointsMap := by
    refine ⟨W.W.pointsMap_embedding.continuous, ?_, W.W.pointsMap_embedding.injective, hW_surj⟩
    intro s hs
    obtain ⟨t, ht, rfl⟩ := W.W.pointsMap_embedding.isInducing.isOpen_iff.mp hs
    rw [Set.image_preimage_eq t hW_surj]
    exact ht
  have hWX : topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) =
      topologicalKrullDim (dmFiniteTypeProperStacks.points X.X) :=
    IsHomeomorph.topologicalKrullDim_eq W.W.pointsMap hHomeo
  have hWdim : topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) =
      W.dimension := integralClosedSubstack_points_dimension X W
  calc topologicalKrullDim U
      = topologicalKrullDim (Points M.left.obj) := hPoints
    _ = topologicalKrullDim (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) := hM
    _ = topologicalKrullDim (dmFiniteTypeProperStacks.points X.X) := hDimStack
    _ = topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) := hWX.symm
    _ = W.dimension := hWdim

/-- The main component over a proper birational scheme modification, before applying Chow's
lemma. Its projections are proper birational to the original space and proper dominant to the
scheme modification. -/
@[blueprint "generically_finite_image.chow_fiber_main_component"]
theorem chowFiberMainComponent {K : Type u} [Field K] {X Z : Over (AlgSpace.ofScheme.obj
      (Spec (CommRingCat.of K)))}
    (hX : IsDeligneMumford (StackOver.ofAlgSpace X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace X))
    (hZ : IsDeligneMumford (StackOver.ofAlgSpace Z).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace Z) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace Z))
    (hZ_int : integralAlgebraicSpace Z.left)
    (W : IntegralClosedSubstack (StackOver.ofAlgSpace X)) (hW_top : Function.Surjective W.W.pointsMap)
    (f : X ⟶ Z) (fStack : StackOver.Hom (StackOver.ofAlgSpace X) (StackOver.ofAlgSpace Z))
    (hf_eq : fStack.left = HodgeAtoms.Stack.ofPresheafHom f.left.hom)
    (hf_proper : IsProperMorphismDMStacks hX hZ fStack)
    (hf_dense : DenseRange (Points.map f.left.hom))
    (Y : Scheme.{u}) [Y.Over (Spec (.of K))] (hY_int : IsIntegral Y)
    (YAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hYAlg : YAlg = Over.mk (AlgSpace.ofScheme.map (Y ↘ Spec (.of K))))
    (hY : IsDeligneMumford (StackOver.ofAlgSpace YAlg).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace YAlg) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace YAlg))
    (b : YAlg ⟶ Z) (bStack : StackOver.Hom (StackOver.ofAlgSpace YAlg) (StackOver.ofAlgSpace Z))
    (hb_eq : bStack.left = HodgeAtoms.Stack.ofPresheafHom b.left.hom)
    (hb_proper : IsProperMorphismDMStacks hY hZ bStack)
    (hb_birat : ∃ (U : Scheme.{u}) (i : yoneda.obj U ⟶ YAlg.left.obj)
      (j : yoneda.obj U ⟶ Z.left.obj),
      Nonempty U ∧ (@IsOpenImmersion).presheaf i ∧ DenseRange (Points.map i) ∧
      (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧ i ≫ b.left.hom = j) :
    ∃ (T : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
      (hT : IsDeligneMumford (StackOver.ofAlgSpace T).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace T) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace T))
      (WT : IntegralClosedSubstack (StackOver.ofAlgSpace T))
      (p : T ⟶ X) (q : T ⟶ YAlg)
      (pStack : StackOver.Hom (StackOver.ofAlgSpace T) (StackOver.ofAlgSpace X))
      (qStack : StackOver.Hom (StackOver.ofAlgSpace T) (StackOver.ofAlgSpace YAlg)),
      Function.Surjective WT.W.pointsMap ∧ WT.dimension = W.dimension ∧
      (W.W.objects.prop = ⊤ → WT.W.objects.prop = ⊤) ∧ p ≫ f = q ≫ b ∧
      pStack.left = HodgeAtoms.Stack.ofPresheafHom p.left.hom ∧
      qStack.left = HodgeAtoms.Stack.ofPresheafHom q.left.hom ∧
      IsProperMorphismDMStacks hT hX pStack ∧ IsProperMorphismDMStacks hT hY qStack ∧
      (∃ (U : Scheme.{u}) (i : yoneda.obj U ⟶ T.left.obj)
        (j : yoneda.obj U ⟶ X.left.obj),
        Nonempty U ∧ (@IsOpenImmersion).presheaf i ∧ DenseRange (Points.map i) ∧
        (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧ i ≫ p.left.hom = j) ∧
      DenseRange (Points.map q.left.hom) := by
  classical
  let _ := hZ_int
  let _ := hY_int
  subst hYAlg
  -- Step 1: Apply Stacks 088U to `X` to get a proper birational scheme cover `p₀ : X₀ ⟶ X`.
  have hX_sep : IsSeparatedHom X.hom.hom := (algebraic_space_agreement_separated X).mp hX.2.1
  obtain ⟨U_at, a_at, ha_et, ha_surj, hU_at_qc, hU_at_lft⟩ :=
    exists_compact_etale_atlas_lft X hX.2.2
  obtain ⟨X₀, xK, p₀, U₀, i₀, j₀, hp₀_fK, hxK_sep, hxK_lft, hxK_qc, hp₀_proper,
      hi₀_open, hj₀_open, hi₀j₀, hdense_Uat⟩ :=
    exists_proper_birational_scheme_cover_over_field X.left.obj X.hom.hom
      X.left.property.isSheaf
      (Functor.relativelyRepresentable.diag_iff.2
        (representableDiagonal_iff.1 X.left.property.representableDiagonal))
      hX_sep U_at a_at ha_et ha_surj hU_at_qc hU_at_lft
  let X₀_over : X₀.Over (Spec (.of K)) := ⟨xK⟩
  let X₀Alg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
    Over.mk (AlgSpace.ofScheme.map xK)
  have hX₀_good : IsDeligneMumford (StackOver.ofAlgSpace X₀Alg).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace X₀Alg) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace X₀Alg) :=
    @schemeStackOver_dm_ft (Spec (.of K)) (Over.mk xK) hxK_sep hxK_lft hxK_qc
  let p₀_mor : X₀Alg.left ⟶ X.left := ObjectProperty.homMk p₀
  have hp₀_w : p₀_mor ≫ X.hom = X₀Alg.hom := ObjectProperty.hom_ext _ hp₀_fK
  let p₀_alg : X₀Alg ⟶ X := Over.homMk p₀_mor hp₀_w
  obtain ⟨p₀Stack, hp₀Stack_eq, hp₀Stack_proper⟩ :=
    properAlgSpaceMap_inducesProperStackMorphism X₀Alg X hX p₀_alg
      (isProperAlgSpaceMap_of_presheaf_isProper_cfmc hp₀_proper)
  have hX₀Z_proper : IsProperMorphismDMStacks hX₀_good hZ
      (show (StackOver.ofAlgSpace X₀Alg).toOver ⟶ (StackOver.ofAlgSpace Z).toOver from
        p₀Stack ≫ fStack) :=
    dmStackProperComposition hX₀_good hX hZ p₀Stack fStack (hp₀Stack_proper hX₀_good) hf_proper
  -- Step 2: Form the scheme fibre product `P_raw = X₀ ×_Z Y` as a closed subscheme of `X₀ ×_K Y`.
  let yK : Y ⟶ Spec (.of K) := Y ↘ Spec (.of K)
  have hyK_sep : IsSeparated yK :=
    (scheme_agreement yK).2.2.2.2.2.1.mp ((algebraic_space_agreement_separated _).mp hY.2.1)
  have hyK_ft := (algebraic_space_agreement_finite_type _ inferInstance inferInstance).mp hY.2.2
  have hyK_qc : QuasiCompact yK := (scheme_agreement yK).2.2.2.2.2.2.1.mp hyK_ft.1
  have hyK_lft : LocallyOfFiniteType yK := (scheme_agreement yK).2.2.2.2.1.mp hyK_ft.2
  let XY : Scheme.{u} := pullback xK yK
  have hXY_sep : IsSeparated (pullback.fst xK yK ≫ xK) := inferInstance
  have hXY_lft : LocallyOfFiniteType (pullback.fst xK yK ≫ xK) := inferInstance
  have hXY_qc : QuasiCompact (pullback.fst xK yK ≫ xK) := inferInstance
  let p₀f : yoneda.obj X₀ ⟶ Z.left.obj := p₀ ≫ f.left.hom
  let b_hom : yoneda.obj Y ⟶ Z.left.obj := b.left.hom
  have hp₀f_K : p₀f ≫ Z.hom.hom = yoneda.map xK := by
    have hf_w : f.left.hom ≫ Z.hom.hom = X.hom.hom := congrArg (·.hom) f.w
    dsimp only [p₀f]
    rw [Category.assoc, hf_w]
    exact hp₀_fK
  have hb_K : b_hom ≫ Z.hom.hom = yoneda.map yK := congrArg (·.hom) b.w
  let g_pair : yoneda.obj XY ⟶ pullback Z.hom.hom Z.hom.hom :=
    pullback.lift (yoneda.map (pullback.fst xK yK) ≫ p₀f) (yoneda.map (pullback.snd xK yK) ≫ b_hom)
      (by
        rw [Category.assoc (yoneda.map (pullback.fst xK yK)) p₀f Z.hom.hom,
          Category.assoc (yoneda.map (pullback.snd xK yK)) b_hom Z.hom.hom, hp₀f_K, hb_K]
        change yoneda.map (pullback.fst xK yK) ≫ yoneda.map xK =
          yoneda.map (pullback.snd xK yK) ≫ yoneda.map yK
        rw [← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])
  have hZ_sep : IsSeparatedHom Z.hom.hom := (algebraic_space_agreement_separated Z).mp hZ.2.1
  let P_raw : Scheme.{u} := hZ_sep.rep.pullback g_pair
  let ι_P : P_raw ⟶ XY := hZ_sep.rep.snd g_pair
  have hι_P_closed : AlgebraicGeometry.IsClosedImmersion ι_P := hZ_sep.property_snd g_pair
  let π₁ : P_raw ⟶ X₀ := ι_P ≫ pullback.fst xK yK
  let π₂ : P_raw ⟶ Y := ι_P ≫ pullback.snd xK yK
  have hP_K_sep : IsSeparated (π₁ ≫ xK) := by
    change IsSeparated (ι_P ≫ pullback.fst xK yK ≫ xK); infer_instance
  have hP_K_lft : LocallyOfFiniteType (π₁ ≫ xK) := by
    change LocallyOfFiniteType (ι_P ≫ pullback.fst xK yK ≫ xK); infer_instance
  have hP_K_qc : QuasiCompact (π₁ ≫ xK) := by
    change QuasiCompact (ι_P ≫ pullback.fst xK yK ≫ xK); infer_instance
  have hpb_P : IsPullback (yoneda.map π₁) (yoneda.map π₂) p₀f b_hom := by
    have hpb_diag := hZ_sep.rep.isPullback g_pair
    have hdiag_fst : hZ_sep.rep.fst g_pair = yoneda.map π₁ ≫ p₀f :=
      calc hZ_sep.rep.fst g_pair
          = hZ_sep.rep.fst g_pair ≫ 𝟙 Z.left.obj := (Category.comp_id _).symm
        _ = hZ_sep.rep.fst g_pair ≫ (pullback.diagonal Z.hom.hom ≫ pullback.fst Z.hom.hom Z.hom.hom) := by
              rw [pullback.diagonal_fst]
        _ = (hZ_sep.rep.fst g_pair ≫ pullback.diagonal Z.hom.hom) ≫ pullback.fst Z.hom.hom Z.hom.hom :=
              (Category.assoc _ _ _).symm
        _ = (yoneda.map ι_P ≫ g_pair) ≫ pullback.fst Z.hom.hom Z.hom.hom :=
              congrArg (· ≫ pullback.fst Z.hom.hom Z.hom.hom) hpb_diag.w
        _ = yoneda.map ι_P ≫ (g_pair ≫ pullback.fst Z.hom.hom Z.hom.hom) := Category.assoc _ _ _
        _ = yoneda.map ι_P ≫ (yoneda.map (pullback.fst xK yK) ≫ p₀f) := by
              dsimp only [g_pair]; rw [pullback.lift_fst]
        _ = yoneda.map π₁ ≫ p₀f := by
              dsimp only [π₁]; rw [← Category.assoc, ← yoneda.map_comp]
    have hdiag_snd : hZ_sep.rep.fst g_pair = yoneda.map π₂ ≫ b_hom :=
      calc hZ_sep.rep.fst g_pair
          = hZ_sep.rep.fst g_pair ≫ 𝟙 Z.left.obj := (Category.comp_id _).symm
        _ = hZ_sep.rep.fst g_pair ≫ (pullback.diagonal Z.hom.hom ≫ pullback.snd Z.hom.hom Z.hom.hom) := by
              rw [pullback.diagonal_snd]
        _ = (hZ_sep.rep.fst g_pair ≫ pullback.diagonal Z.hom.hom) ≫ pullback.snd Z.hom.hom Z.hom.hom :=
              (Category.assoc _ _ _).symm
        _ = (yoneda.map ι_P ≫ g_pair) ≫ pullback.snd Z.hom.hom Z.hom.hom :=
              congrArg (· ≫ pullback.snd Z.hom.hom Z.hom.hom) hpb_diag.w
        _ = yoneda.map ι_P ≫ (g_pair ≫ pullback.snd Z.hom.hom Z.hom.hom) := Category.assoc _ _ _
        _ = yoneda.map ι_P ≫ (yoneda.map (pullback.snd xK yK) ≫ b_hom) := by
              dsimp only [g_pair]; rw [pullback.lift_snd]
        _ = yoneda.map π₂ ≫ b_hom := by
              dsimp only [π₂]; rw [← Category.assoc, ← yoneda.map_comp]
    have hw : yoneda.map π₁ ≫ p₀f = yoneda.map π₂ ≫ b_hom := hdiag_fst.symm.trans hdiag_snd
    have mkConeK : ∀ c : PullbackCone p₀f b_hom,
        c.fst ≫ yoneda.map xK = c.snd ≫ yoneda.map yK := fun c => by
      have h1 : c.fst ≫ (yoneda.map xK : yoneda.obj X₀ ⟶ (AlgSpace.ofScheme.obj (Spec (.of K))).obj) =
          c.fst ≫ p₀f ≫ Z.hom.hom := congrArg (c.fst ≫ ·) hp₀f_K.symm
      have h2 : c.snd ≫ (yoneda.map yK : yoneda.obj Y ⟶ (AlgSpace.ofScheme.obj (Spec (.of K))).obj) =
          c.snd ≫ b_hom ≫ Z.hom.hom := congrArg (c.snd ≫ ·) hb_K.symm
      exact h1.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Z.hom.hom) c.condition).trans ((Category.assoc _ _ _).trans h2.symm)))
    have hXY_pb : IsPullback (yoneda.map (pullback.fst xK yK)) (yoneda.map (pullback.snd xK yK))
        (yoneda.map xK) (yoneda.map yK) := (IsPullback.of_hasPullback xK yK).map yoneda
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_⟩⟩
    · intro c
      let c_XY : c.pt ⟶ yoneda.obj XY := hXY_pb.lift c.fst c.snd (mkConeK c)
      have hc_diag : (c.fst ≫ p₀f) ≫ pullback.diagonal Z.hom.hom = c_XY ≫ g_pair := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc]
          have hlift : g_pair ≫ pullback.fst Z.hom.hom Z.hom.hom =
              yoneda.map (pullback.fst xK yK) ≫ p₀f := pullback.lift_fst _ _ _
          rw [hlift, ← Category.assoc c_XY, hXY_pb.lift_fst]
        · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc]
          have hlift : g_pair ≫ pullback.snd Z.hom.hom Z.hom.hom =
              yoneda.map (pullback.snd xK yK) ≫ b_hom := pullback.lift_snd _ _ _
          rw [hlift, ← Category.assoc c_XY, hXY_pb.lift_snd, c.condition]
      exact hpb_diag.lift (c.fst ≫ p₀f) c_XY hc_diag
    · intro c
      exact ((congrArg (_ ≫ ·) (yoneda.map_comp ι_P (pullback.fst xK yK))).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ yoneda.map (pullback.fst xK yK)) (hpb_diag.lift_snd _ _ _)).trans
            (hXY_pb.lift_fst _ _ _))))
    · intro c
      exact ((congrArg (_ ≫ ·) (yoneda.map_comp ι_P (pullback.snd xK yK))).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ yoneda.map (pullback.snd xK yK)) (hpb_diag.lift_snd _ _ _)).trans
            (hXY_pb.lift_snd _ _ _))))
    · intro c m hm1 hm2
      apply hpb_diag.hom_ext
      · exact ((congrArg (m ≫ ·) hdiag_fst).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ p₀f) hm1))).trans (hpb_diag.lift_fst _ _ _).symm
      · refine (hXY_pb.hom_ext ?_ ?_).trans (hpb_diag.lift_snd _ _ _).symm
        · exact ((Category.assoc _ _ _).trans
            ((congrArg (m ≫ ·) (yoneda.map_comp ι_P (pullback.fst xK yK)).symm).trans
              (hm1.trans (hXY_pb.lift_fst _ _ _).symm)))
        · exact ((Category.assoc _ _ _).trans
            ((congrArg (m ≫ ·) (yoneda.map_comp ι_P (pullback.snd xK yK)).symm).trans
              (hm2.trans (hXY_pb.lift_snd _ _ _).symm)))
  -- Prove `IsProper π₁` and `IsProper π₂`.
  have hπ₁_proper : IsProper π₁ := by
    rw [isProper_iff]
    have hsep : IsSeparated π₁ := IsSeparated.of_comp π₁ xK
    have hlft : LocallyOfFiniteType π₁ := by
      dsimp only [π₁]; infer_instance
    have huc : UniversallyClosed π₁ :=
      universallyClosed_of_pullback_closedStack p₀f b_hom π₁ π₂ hpb_P bStack.left
        (fun b x => by rw [hb_eq]; rfl) hb_proper.2.2.2
    exact ⟨hsep, huc, hlft⟩
  have hπ₂_proper : IsProper π₂ := by
    rw [isProper_iff]
    have hπ₂_K : π₂ ≫ yK = π₁ ≫ xK := by
      dsimp only [π₁, π₂]; rw [Category.assoc, Category.assoc, pullback.condition]
    have : IsSeparated (π₂ ≫ yK) := by rw [hπ₂_K]; exact hP_K_sep
    have hsep : IsSeparated π₂ := IsSeparated.of_comp π₂ yK
    have hlft : LocallyOfFiniteType π₂ := by
      dsimp only [π₂]; infer_instance
    have huc : UniversallyClosed π₂ :=
      universallyClosed_of_pullback_closedStack b_hom p₀f π₂ π₁ hpb_P.flip
        (p₀Stack.left.vcomp fStack.left)
        (fun b x => by rw [hp₀Stack_eq, hf_eq]; rfl) hX₀Z_proper.2.2.2
    exact ⟨hsep, huc, hlft⟩
  -- Step 3: Dense open `U₀ ⊆ X` and `V₁ = U₀ ×_Z U_Y` embedded as an open subscheme of `P_raw`.
  have hj₀_dense_sch : Dense (Set.range (fun u : U₀ => Points.map j₀ (schemePoint U₀ u))) := by
    rw [dense_iff_inter_open]
    intro E hE hEne
    have ha_cont : Continuous (fun v : U_at => Points.map a_at (schemePoint U_at v)) :=
      continuous_iff_coinduced_le.mpr
        (le_iSup₂ (f := fun (V : Scheme.{u}) (u : yoneda.obj V ⟶ X.left.obj) =>
          TopologicalSpace.coinduced (fun y : V => Points.map u (schemePoint V y)) inferInstance)
          U_at a_at)
    let O : U_at.Opens := ⟨(fun v : U_at => Points.map a_at (schemePoint U_at v)) ⁻¹' E, hE.preimage ha_cont⟩
    obtain ⟨e, heE⟩ := hEne
    obtain ⟨v₀, hv₀⟩ := etale_atlas_points_surjective X.left a_at ⟨ha_et, ha_surj⟩ e
    have hOne : (O : Set U_at).Nonempty :=
      ⟨v₀, by change Points.map a_at (schemePoint U_at v₀) ∈ E; rwa [show Points.map a_at (schemePoint U_at v₀) = e from hv₀]⟩
    obtain ⟨u, v, hvO, Ω, instΩ, f₁, f₂, hEq⟩ := hdense_Uat O hOne
    refine ⟨Points.map j₀ (schemePoint U₀ u), ?_, ⟨u, rfl⟩⟩
    have hpt_eq : Points.map j₀ (schemePoint U₀ u) = Points.map a_at (schemePoint U_at v) := by
      rw [schemePoint, schemePoint, Points.map_mk, Points.map_mk]
      refine Points.sound ⟨Spec (.of Ω), ⟨CommRingCat.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩, f₁, f₂, ?_⟩
      have hnat1 := j₀.naturality_apply (U₀.fromSpecResidueField u).op (𝟙 U₀)
      have hnat2 := a_at.naturality_apply (U_at.fromSpecResidueField v).op (𝟙 U_at)
      have h1 : j₀.app (op (Spec (U₀.residueField u))) (U₀.fromSpecResidueField u) =
          X.left.obj.map (U₀.fromSpecResidueField u).op (yonedaEquiv j₀) := by
        simpa [yonedaEquiv] using hnat1
      have h2 : a_at.app (op (Spec (U_at.residueField v))) (U_at.fromSpecResidueField v) =
          X.left.obj.map (U_at.fromSpecResidueField v).op (yonedaEquiv a_at) := by
        simpa [yonedaEquiv] using hnat2
      rw [h1, h2, ← X.left.obj.map_comp_apply, ← X.left.obj.map_comp_apply, ← op_comp, ← op_comp]
      exact hEq
    rw [hpt_eq]; exact hvO
  have hX_irr : IsIrreducible (Set.univ : Set (Points X.left.obj)) :=
    chowFiberMainComponent_mainComponentIrreducible W hW_top
  have hX_irr_sp : IrreducibleSpace (Points X.left.obj) :=
    { isPreirreducible_univ := hX_irr.2, toNonempty := ⟨hX_irr.1.some⟩ }
  have hj₀_emb : Topology.IsOpenEmbedding (fun u : U₀ => Points.map j₀ (schemePoint U₀ u)) :=
    isOpenEmbedding_pointsMap_open_cfmc j₀ hj₀_open
  have hU₀_ne : Nonempty U₀ := by
    obtain ⟨_, -, ⟨u, rfl⟩⟩ := hj₀_dense_sch.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
    exact ⟨u⟩
  have hU₀_irr : IrreducibleSpace U₀ := by
    refine { toNonempty := hU₀_ne, isPreirreducible_univ := ?_ }
    intro s t hs ht hsn htn
    obtain ⟨u₁, -, hu₁s⟩ := hsn; obtain ⟨u₂, -, hu₂t⟩ := htn
    obtain ⟨_, -, ⟨u, hus, h1⟩, ⟨u', hu't, h2⟩⟩ :=
      hX_irr.2 _ _ (hj₀_emb.isOpenMap s hs) (hj₀_emb.isOpenMap t ht)
        ⟨_, trivial, u₁, hu₁s, rfl⟩ ⟨_, trivial, u₂, hu₂t, rfl⟩
    exact ⟨u, trivial, hus, (hj₀_emb.injective (h1.trans h2.symm)) ▸ hu't⟩
  obtain ⟨U_Y, i_Y, j_Z, hU_Y_ne, hi_Y_open, hi_Y_dense, hj_Z_open, hj_Z_dense, hij_b⟩ := hb_birat
  let i_Y_sch : U_Y ⟶ Y := yoneda.preimage i_Y
  have hi_Y_eq : yoneda.map i_Y_sch = i_Y := yoneda.map_preimage i_Y
  have hi_Y_sch_open : IsOpenImmersion i_Y_sch := by
    have hpb_id : IsPullback (𝟙 (yoneda.obj U_Y)) (yoneda.map i_Y_sch) i_Y (𝟙 (yoneda.obj Y)) := by
      rw [hi_Y_eq]; exact IsPullback.of_id_fst
    exact hi_Y_open.property (𝟙 (yoneda.obj Y)) (𝟙 (yoneda.obj U_Y)) i_Y_sch hpb_id
  have hi_Y_sch_dense : DenseRange i_Y_sch := by
    rw [← schemePointsDenseRange_iff, hi_Y_eq]; exact hi_Y_dense
  -- Pull back `j_Z : U_Y ⟶ Z` along `j₀ ≫ f : U₀ ⟶ Z`.
  let V₁ : Scheme.{u} := hj_Z_open.rep.pullback (j₀ ≫ f.left.hom)
  let v₁_to_UY : V₁ ⟶ U_Y := hj_Z_open.rep.fst' (j₀ ≫ f.left.hom)
  let v₁_to_U₀ : V₁ ⟶ U₀ := hj_Z_open.rep.snd (j₀ ≫ f.left.hom)
  have hv₁_U₀_open : IsOpenImmersion v₁_to_U₀ := hj_Z_open.property_snd (j₀ ≫ f.left.hom)
  have hv₁_pb : IsPullback (yoneda.map v₁_to_UY) (yoneda.map v₁_to_U₀) j_Z (j₀ ≫ f.left.hom) :=
    hj_Z_open.rep.isPullback' (j₀ ≫ f.left.hom)
  have hv₁_comm : yoneda.map (v₁_to_U₀ ≫ i₀) ≫ p₀f = yoneda.map (v₁_to_UY ≫ i_Y_sch) ≫ b_hom := by
    calc yoneda.map (v₁_to_U₀ ≫ i₀) ≫ p₀f
        = yoneda.map v₁_to_U₀ ≫ (yoneda.map i₀ ≫ p₀) ≫ f.left.hom := by
          rw [yoneda.map_comp, Category.assoc, Category.assoc]
      _ = yoneda.map v₁_to_U₀ ≫ j₀ ≫ f.left.hom := by rw [hi₀j₀]
      _ = yoneda.map v₁_to_UY ≫ j_Z := hv₁_pb.w.symm
      _ = yoneda.map v₁_to_UY ≫ (yoneda.map i_Y_sch ≫ b_hom) := by
          have hb_iY : yoneda.map i_Y_sch ≫ b_hom = j_Z := by
            change yoneda.map i_Y_sch ≫ b.left.hom = j_Z
            exact (congrArg (· ≫ b.left.hom) hi_Y_eq).trans hij_b
          rw [hb_iY]
      _ = yoneda.map (v₁_to_UY ≫ i_Y_sch) ≫ b_hom := by rw [yoneda.map_comp, Category.assoc]
  let v₁_to_P : V₁ ⟶ P_raw :=
    yoneda.preimage (hpb_P.lift (yoneda.map (v₁_to_U₀ ≫ i₀)) (yoneda.map (v₁_to_UY ≫ i_Y_sch)) hv₁_comm)
  have hv₁_π₁ : v₁_to_P ≫ π₁ = v₁_to_U₀ ≫ i₀ := yoneda.map_injective (by
    rw [yoneda.map_comp, yoneda.map_preimage]; exact hpb_P.lift_fst _ _ _)
  have hv₁_π₂ : v₁_to_P ≫ π₂ = v₁_to_UY ≫ i_Y_sch := yoneda.map_injective (by
    rw [yoneda.map_comp, yoneda.map_preimage]; exact hpb_P.lift_snd _ _ _)
  -- Prove `IsOpenImmersion v₁_to_P` by realizing `V₁` as `(P_raw ×_Y U_Y) ×_{X₀} U₀`.
  have hv₁_P_open : IsOpenImmersion v₁_to_P := by
    let P_U : Scheme.{u} := pullback π₂ i_Y_sch
    let q_U : P_U ⟶ P_raw := pullback.fst π₂ i_Y_sch
    have : IsOpenImmersion q_U := inferInstance
    let P_UU : Scheme.{u} := pullback (q_U ≫ π₁) i₀
    let r_UU : P_UU ⟶ P_U := pullback.fst (q_U ≫ π₁) i₀
    have : IsOpenImmersion r_UU := inferInstance
    have hcomp_UU : yoneda.map (pullback.snd (q_U ≫ π₁) i₀) ≫ (j₀ ≫ f.left.hom) =
        yoneda.map (r_UU ≫ pullback.snd π₂ i_Y_sch) ≫ j_Z := by
      calc yoneda.map (pullback.snd (q_U ≫ π₁) i₀) ≫ (j₀ ≫ f.left.hom)
          = yoneda.map (pullback.snd (q_U ≫ π₁) i₀ ≫ i₀) ≫ p₀f := by
            rw [← hi₀j₀, yoneda.map_comp, Category.assoc, Category.assoc]
        _ = yoneda.map (r_UU ≫ q_U ≫ π₁) ≫ p₀f := by rw [pullback.condition]
        _ = yoneda.map (r_UU ≫ q_U) ≫ (yoneda.map π₁ ≫ p₀f) := by
            rw [← Category.assoc r_UU q_U π₁, yoneda.map_comp, Category.assoc]
        _ = yoneda.map (r_UU ≫ q_U) ≫ (yoneda.map π₂ ≫ b_hom) := by rw [hpb_P.w]
        _ = yoneda.map (r_UU ≫ pullback.snd π₂ i_Y_sch ≫ i_Y_sch) ≫ b_hom := by
            rw [← Category.assoc, ← yoneda.map_comp, Category.assoc, pullback.condition]
        _ = yoneda.map (r_UU ≫ pullback.snd π₂ i_Y_sch) ≫ j_Z := by
            rw [← Category.assoc r_UU (pullback.snd π₂ i_Y_sch) i_Y_sch, yoneda.map_comp,
              Category.assoc]
            have hb_iY : yoneda.map i_Y_sch ≫ b_hom = j_Z := by
              change yoneda.map i_Y_sch ≫ b.left.hom = j_Z
              exact (congrArg (· ≫ b.left.hom) hi_Y_eq).trans hij_b
            rw [hb_iY]
    let toV₁ : P_UU ⟶ V₁ :=
      hj_Z_open.rep.lift' (r_UU ≫ pullback.snd π₂ i_Y_sch) (pullback.snd (q_U ≫ π₁) i₀) hcomp_UU.symm
    let fromV₁ : V₁ ⟶ P_UU :=
      pullback.lift (pullback.lift v₁_to_P v₁_to_UY hv₁_π₂) v₁_to_U₀ (by
        rw [pullback.lift_fst_assoc, hv₁_π₁])
    have he_inv1 : fromV₁ ≫ toV₁ = 𝟙 V₁ := by
      apply hj_Z_open.rep.hom_ext'
      · rw [Category.assoc, Category.id_comp]
        dsimp only [toV₁]
        rw [hj_Z_open.rep.lift'_fst]
        simp only [fromV₁, r_UU, pullback.lift_fst_assoc, pullback.lift_snd]
        rfl
      · rw [Category.assoc, Category.id_comp]
        dsimp only [toV₁]
        rw [hj_Z_open.rep.lift'_snd]
        simp only [fromV₁, pullback.lift_snd]
        rfl
    have he_inv2 : toV₁ ≫ fromV₁ = 𝟙 P_UU := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · apply yoneda.map_injective
          apply hpb_P.hom_ext
          · simp only [Category.assoc, fromV₁, pullback.lift_fst_assoc, Category.id_comp,
              ← yoneda.map_comp]
            rw [hv₁_π₁, ← Category.assoc, hj_Z_open.rep.lift'_snd, pullback.condition]
          · simp only [Category.assoc, fromV₁, pullback.lift_fst_assoc, Category.id_comp,
              ← yoneda.map_comp]
            rw [hv₁_π₂, ← Category.assoc, hj_Z_open.rep.lift'_fst, Category.assoc,
              ← pullback.condition]
        · simp only [Category.assoc, fromV₁, toV₁, pullback.lift_fst_assoc, pullback.lift_snd,
            Category.id_comp]
          exact hj_Z_open.rep.lift'_fst _ _ _
      · simp only [Category.assoc, fromV₁, pullback.lift_snd, Category.id_comp]
        exact hj_Z_open.rep.lift'_snd _ _ _
    let e_V₁ : V₁ ≅ P_UU := ⟨fromV₁, toV₁, he_inv1, he_inv2⟩
    have : IsIso e_V₁.hom := Iso.isIso_hom e_V₁
    have hv₁_eq : v₁_to_P = e_V₁.hom ≫ r_UU ≫ q_U := by
      simp [e_V₁, fromV₁, r_UU, q_U]
    rw [hv₁_eq]
    infer_instance
  -- Prove `DenseRange v₁_to_UY` and `Nonempty V₁`.
  have hv₁_UY_dense : DenseRange v₁_to_UY := by
    have hfield : ∀ {T : Scheme.{u}}, IsSpecOfField T → Nonempty T := by
      intro T ⟨L, hL, ⟨e⟩⟩
      let : Field L := hL.toField
      exact ⟨e.inv (Classical.choice (inferInstance : Nonempty (Spec (.of L))))⟩
    have hj_Z_emb : Topology.IsOpenEmbedding (fun u : U_Y => Points.map j_Z (schemePoint U_Y u)) :=
      isOpenEmbedding_pointsMap_open_cfmc j_Z hj_Z_open
    have hf_cont : Continuous (Points.map f.left.hom) := by
      rw [show Points.instTopologicalSpace X.left.obj = ⨆ (T : Scheme.{u}) (u : yoneda.obj T ⟶ X.left.obj),
        TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y)) inferInstance from rfl]
      refine continuous_iSup_dom.mpr fun T => continuous_iSup_dom.mpr fun u =>
        continuous_coinduced_dom.mpr ?_
      have heq : (Points.map f.left.hom ∘ fun y : T => Points.map u (schemePoint T y)) =
          (fun y : T => Points.map (u ≫ f.left.hom) (schemePoint T y)) := by
        ext y; exact (pointsMap_comp u f.left.hom (schemePoint T y)).symm
      rw [heq]
      exact continuous_iSup_rng (i := T) (continuous_iSup_rng (i := u ≫ f.left.hom) continuous_coinduced_rng)
    have hj₀f_dense : Dense (Set.range (fun u : U₀ => Points.map (j₀ ≫ f.left.hom) (schemePoint U₀ u))) := by
      have h1 : Dense (Points.map f.left.hom '' Set.range (fun u : U₀ => Points.map j₀ (schemePoint U₀ u))) :=
        hf_dense.dense_image hf_cont hj₀_dense_sch
      refine h1.mono ?_
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, pointsMap_comp j₀ f.left.hom (schemePoint U₀ u)⟩
    rw [DenseRange, dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨u₀_Y, hu₀_Y⟩ := hOne
    have hO_Z_open : IsOpen ((fun u : U_Y => Points.map j_Z (schemePoint U_Y u)) '' O) :=
      hj_Z_emb.isOpenMap O hO
    obtain ⟨_, ⟨u_Y, hu_Y, hpt_Z⟩, ⟨u₀, hpt_U₀⟩⟩ :=
      hj₀f_dense.inter_open_nonempty _ hO_Z_open ⟨_, u₀_Y, hu₀_Y, rfl⟩
    have hpt_eq : Points.map j_Z (schemePoint U_Y u_Y) =
        Points.map (j₀ ≫ f.left.hom) (schemePoint U₀ u₀) := hpt_Z.trans hpt_U₀.symm
    obtain ⟨L, hL, i₁, i₂, hcomm⟩ :=
      points_mk_eq_iff.1 (by simpa [schemePoint, Points.map_mk] using hpt_eq)
    have hEq : yoneda.map (i₁ ≫ U_Y.fromSpecResidueField u_Y) ≫ j_Z =
        yoneda.map (i₂ ≫ U₀.fromSpecResidueField u₀) ≫ (j₀ ≫ f.left.hom) := by
      apply yonedaEquiv.injective
      have h1 := j_Z.naturality_apply i₁.op (U_Y.fromSpecResidueField u_Y)
      have h2 := (j₀ ≫ f.left.hom).naturality_apply i₂.op (U₀.fromSpecResidueField u₀)
      change Z.left.obj.map i₁.op (j_Z.app (op (Spec (U_Y.residueField u_Y))) (U_Y.fromSpecResidueField u_Y)) =
        Z.left.obj.map i₂.op ((j₀ ≫ f.left.hom).app (op (Spec (U₀.residueField u₀))) (U₀.fromSpecResidueField u₀)) at hcomm
      have h1' : (j_Z.app (op L)) (i₁ ≫ U_Y.fromSpecResidueField u_Y) =
          Z.left.obj.map i₁.op (j_Z.app (op (Spec (U_Y.residueField u_Y))) (U_Y.fromSpecResidueField u_Y)) := by
        simpa [yoneda] using h1
      have h2' : ((j₀ ≫ f.left.hom).app (op L)) (i₂ ≫ U₀.fromSpecResidueField u₀) =
          Z.left.obj.map i₂.op ((j₀ ≫ f.left.hom).app (op (Spec (U₀.residueField u₀))) (U₀.fromSpecResidueField u₀)) := by
        simpa [yoneda] using h2
      change (j_Z.app (op L)) (i₁ ≫ U_Y.fromSpecResidueField u_Y) =
        ((j₀ ≫ f.left.hom).app (op L)) (i₂ ≫ U₀.fromSpecResidueField u₀)
      rw [h1', h2', hcomm]
    let m : L ⟶ V₁ := hj_Z_open.rep.lift' (i₁ ≫ U_Y.fromSpecResidueField u_Y)
      (i₂ ≫ U₀.fromSpecResidueField u₀) hEq
    obtain ⟨l⟩ := hfield hL
    have hm_UY : v₁_to_UY (m l) = u_Y := by
      have hfac := congrArg (fun k : L ⟶ U_Y => k l) (hj_Z_open.rep.lift'_fst _ _ hEq)
      change v₁_to_UY (m l) = (U_Y.fromSpecResidueField u_Y) (i₁ l) at hfac
      rw [hfac, Scheme.fromSpecResidueField_apply]
    exact ⟨u_Y, hu_Y, m l, hm_UY⟩
  have hV₁_ne : Nonempty V₁ := by
    obtain ⟨_, -, ⟨v, rfl⟩⟩ := hv₁_UY_dense.inter_open_nonempty Set.univ isOpen_univ
      ⟨Classical.choice hU_Y_ne, trivial⟩
    exact ⟨v⟩
  have hV₁_irr : IrreducibleSpace V₁ := by
    refine { toNonempty := hV₁_ne, isPreirreducible_univ := ?_ }
    intro s t hs ht hsn htn
    obtain ⟨v₁, -, hv₁s⟩ := hsn; obtain ⟨v₂, -, hv₂t⟩ := htn
    obtain ⟨_, -, ⟨v, hvs, h1⟩, ⟨v', hv't, h2⟩⟩ :=
      hU₀_irr.isPreirreducible_univ _ _ (v₁_to_U₀.isOpenEmbedding.isOpenMap s hs)
        (v₁_to_U₀.isOpenEmbedding.isOpenMap t ht)
        ⟨_, trivial, v₁, hv₁s, rfl⟩ ⟨_, trivial, v₂, hv₂t, rfl⟩
    exact ⟨v, trivial, hvs, (v₁_to_U₀.isOpenEmbedding.injective (h1.trans h2.symm)) ▸ hv't⟩
  -- Step 4: Pick a nonempty affine open `V ⊆ V₁` and take its closure `T_sch := (V ⟶ P_raw).image`.
  obtain ⟨v₀⟩ := hV₁_ne
  obtain ⟨_, ⟨V, hV_aff, rfl⟩, hv₀V, -⟩ :=
    V₁.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v₀) isOpen_univ
  let Va : V₁.affineOpens := ⟨V, hV_aff⟩
  let v_inc : (Va.1 : Scheme.{u}) ⟶ V₁ := Va.1.ι
  have hV_ne : Nonempty (Va.1 : Scheme.{u}) := ⟨⟨v₀, hv₀V⟩⟩
  have hV_aff' : IsAffine (Va.1 : Scheme.{u}) := Va.2
  have hV_irr : IrreducibleSpace (Va.1 : Scheme.{u}) := by
    refine { toNonempty := hV_ne, isPreirreducible_univ := ?_ }
    intro s t hs ht hsn htn
    obtain ⟨v₁, -, hv₁s⟩ := hsn; obtain ⟨v₂, -, hv₂t⟩ := htn
    obtain ⟨_, -, ⟨v, hvs, h1⟩, ⟨v', hv't, h2⟩⟩ :=
      hV₁_irr.isPreirreducible_univ _ _ (v_inc.isOpenEmbedding.isOpenMap s hs)
        (v_inc.isOpenEmbedding.isOpenMap t ht)
        ⟨_, trivial, v₁, hv₁s, rfl⟩ ⟨_, trivial, v₂, hv₂t, rfl⟩
    exact ⟨v, trivial, hvs, (v_inc.isOpenEmbedding.injective (h1.trans h2.symm)) ▸ hv't⟩
  let f_V : (Va.1 : Scheme.{u}) ⟶ P_raw := v_inc ≫ v₁_to_P
  have hf_V_open : IsOpenImmersion f_V := inferInstance
  have hP_qs : QuasiSeparatedSpace P_raw := by
    have : QuasiSeparated (π₁ ≫ xK) := inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated (π₁ ≫ xK)
  have hf_V_qc : QuasiCompact f_V := quasiCompact_of_compactSpace f_V
  let T_sch : Scheme.{u} := f_V.image
  let hT_over : T_sch.Over (Spec (.of K)) := ⟨f_V.imageι ≫ π₁ ≫ xK⟩
  let := hT_over
  have hT_sep : IsSeparated (T_sch ↘ Spec (.of K)) := by
    change IsSeparated (f_V.imageι ≫ π₁ ≫ xK); infer_instance
  have hT_lft : LocallyOfFiniteType (T_sch ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (f_V.imageι ≫ π₁ ≫ xK); infer_instance
  have hT_qc : QuasiCompact (T_sch ↘ Spec (.of K)) := by
    change QuasiCompact (f_V.imageι ≫ π₁ ≫ xK); infer_instance
  have htoImage_dense : DenseRange f_V.toImage := (inferInstance : IsDominant f_V.toImage).denseRange
  have hT_irr : IrreducibleSpace T_sch := by
    refine { toNonempty := ⟨f_V.toImage (Classical.choice hV_ne)⟩, isPreirreducible_univ := ?_ }
    intro s t hs ht hsn htn
    obtain ⟨_, hs_mem, ⟨v₁, rfl⟩⟩ := htoImage_dense.inter_open_nonempty s hs (by simpa using hsn)
    obtain ⟨_, ht_mem, ⟨v₂, rfl⟩⟩ := htoImage_dense.inter_open_nonempty t ht (by simpa using htn)
    obtain ⟨v, -, hvs, hvt⟩ := hV_irr.isPreirreducible_univ _ _
      (hs.preimage f_V.toImage.continuous) (ht.preimage f_V.toImage.continuous)
      ⟨v₁, trivial, hs_mem⟩ ⟨v₂, trivial, ht_mem⟩
    exact ⟨f_V.toImage v, trivial, hvs, hvt⟩
  let T : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
    Over.mk (AlgSpace.ofScheme.map (T_sch ↘ Spec (.of K)))
  have hT : IsDeligneMumford (StackOver.ofAlgSpace T).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace T) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace T) :=
    @schemeStackOver_dm_ft (Spec (.of K)) (Over.mk (T_sch ↘ Spec (.of K))) hT_sep hT_lft hT_qc
  -- Step 5: Projections `p : T ⟶ X` and `q : T ⟶ YAlg`, properness, commutativity, density, birationality.
  let p_mor : T.left ⟶ X.left := ObjectProperty.homMk (yoneda.map (f_V.imageι ≫ π₁) ≫ p₀)
  have hp_w : p_mor ≫ X.hom = T.hom := by
    apply ObjectProperty.hom_ext
    change (yoneda.map (f_V.imageι ≫ π₁) ≫ p₀) ≫ X.hom.hom = yoneda.map (f_V.imageι ≫ π₁ ≫ xK)
    rw [Category.assoc, Category.assoc, yoneda.map_comp, yoneda.map_comp]
    rw [← yoneda.map_comp]
    exact congrArg (yoneda.map (f_V.imageι ≫ π₁) ≫ ·) hp₀_fK
  let p : T ⟶ X := Over.homMk p_mor hp_w
  let q_sch : T_sch ⟶ Y := f_V.imageι ≫ π₂
  let q_mor : T.left ⟶ (Over.mk (AlgSpace.ofScheme.map (Y ↘ Spec (.of K)))).left :=
    ObjectProperty.homMk (yoneda.map q_sch)
  have hq_w : q_mor ≫ (Over.mk (AlgSpace.ofScheme.map (Y ↘ Spec (.of K)))).hom = T.hom := by
    apply ObjectProperty.hom_ext
    change yoneda.map (f_V.imageι ≫ π₂) ≫ yoneda.map yK = yoneda.map (f_V.imageι ≫ π₁ ≫ xK)
    rw [← yoneda.map_comp, Category.assoc, Category.assoc]
    congr 1; congr 1
    dsimp only [π₁, π₂]
    exact congrArg (ι_P ≫ ·) pullback.condition.symm
  let q : T ⟶ Over.mk (AlgSpace.ofScheme.map (Y ↘ Spec (.of K))) := Over.homMk q_mor hq_w
  have hComm : p ≫ f = q ≫ b := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    change (yoneda.map (f_V.imageι ≫ π₁) ≫ p₀) ≫ f.left.hom = yoneda.map (f_V.imageι ≫ π₂) ≫ b_hom
    rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (yoneda.map f_V.imageι ≫ ·) hpb_P.w
  have hp_alg_proper : IsProperAlgSpaceMap (X := T.left) (Y := X.left) p.left.hom :=
    isProperAlgSpaceMap_of_presheaf_isProper_cfmc
      (presheaf_comp_yoneda_cfmc
        (fun _ _ h₁ h₂ => by have := h₁; have := h₂; infer_instance)
        (fun _ h => by have := h; infer_instance)
        (f_V.imageι ≫ π₁) p₀ inferInstance hp₀_proper)
  obtain ⟨pStack, hpStack_eq, hpStack_proper⟩ :=
    properAlgSpaceMap_inducesProperStackMorphism T X hX p hp_alg_proper
  have hq_alg_proper : IsProperAlgSpaceMap (X := T.left)
      (Y := (Over.mk (AlgSpace.ofScheme.map (Y ↘ Spec (.of K)))).left) q.left.hom := by
    apply isProperAlgSpaceMap_of_presheaf_isProper_cfmc
    change MorphismProperty.presheaf @IsProper (yoneda.map q_sch)
    exact MorphismProperty.relative_map_iff.mpr inferInstance
  obtain ⟨qStack, hqStack_eq, hqStack_proper⟩ :=
    properAlgSpaceMap_inducesProperStackMorphism T _ hY q hq_alg_proper
  have hq_dense : DenseRange (Points.map q.left.hom) := by
    change DenseRange (Points.map (yoneda.map q_sch))
    rw [schemePointsDenseRange_iff]
    have hv_inc_dense : DenseRange v_inc := by
      rw [DenseRange, dense_iff_inter_open]
      intro W hW hWne
      obtain ⟨x, -, hxW, hxV⟩ := hV₁_irr.isPreirreducible_univ W (Va.1 : Set V₁) hW Va.1.isOpen
        (by simpa using hWne) ⟨v₀, trivial, hv₀V⟩
      exact ⟨x, hxW, ⟨⟨x, hxV⟩, rfl⟩⟩
    have hcomp_dense : DenseRange (v_inc ≫ v₁_to_UY ≫ i_Y_sch) := by
      have h1 : DenseRange (v_inc ≫ v₁_to_UY) := hv₁_UY_dense.comp hv_inc_dense v₁_to_UY.continuous
      exact hi_Y_sch_dense.comp h1 i_Y_sch.continuous
    have hfac : f_V.toImage ≫ q_sch = v_inc ≫ v₁_to_UY ≫ i_Y_sch := by
      dsimp only [q_sch]
      rw [← Category.assoc, f_V.toImage_imageι]
      dsimp only [f_V]
      rw [Category.assoc, hv₁_π₂]
    refine hcomp_dense.mono ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨f_V.toImage v, by change (f_V.toImage ≫ q_sch) v = _; rw [hfac]⟩
  -- Birational open witness `Va.1` between `T` and `X`.
  let iV : yoneda.obj (Va.1 : Scheme.{u}) ⟶ T.left.obj := yoneda.map f_V.toImage
  let jV : yoneda.obj (Va.1 : Scheme.{u}) ⟶ X.left.obj := yoneda.map (v_inc ≫ v₁_to_U₀) ≫ j₀
  have hiV_open : (@IsOpenImmersion).presheaf iV :=
    MorphismProperty.relative_map_iff.mpr inferInstance
  have hiV_dense : DenseRange (Points.map iV) := (schemePointsDenseRange_iff f_V.toImage).2 htoImage_dense
  have hjV_open : (@IsOpenImmersion).presheaf jV :=
    presheaf_comp_yoneda_cfmc
      (fun _ _ h₁ h₂ => by have := h₁; have := h₂; infer_instance)
      (fun _ h => by have := h; infer_instance)
      (v_inc ≫ v₁_to_U₀) j₀ inferInstance hj₀_open
  have hjV_dense : DenseRange (Points.map jV) := by
    have hjV_emb : Topology.IsOpenEmbedding (fun v : (Va.1 : Scheme.{u}) =>
        Points.map jV (schemePoint (Va.1 : Scheme.{u}) v)) :=
      isOpenEmbedding_pointsMap_open_cfmc jV hjV_open
    have hdense_sch : Dense (Set.range (fun v : (Va.1 : Scheme.{u}) =>
        Points.map jV (schemePoint (Va.1 : Scheme.{u}) v))) := by
      rw [dense_iff_inter_open]
      intro O hO hOne
      simpa using hX_irr_sp.isPreirreducible_univ O _ hO hjV_emb.isOpen_range
        (by simpa using hOne) ⟨_, trivial, Classical.choice hV_ne, rfl⟩
    exact hdense_sch.mono (by rintro _ ⟨v, rfl⟩; exact ⟨schemePoint _ v, rfl⟩)
  have hV_comm : iV ≫ p.left.hom = jV := by
    change yoneda.map f_V.toImage ≫ yoneda.map (f_V.imageι ≫ π₁) ≫ p₀ =
      yoneda.map (v_inc ≫ v₁_to_U₀) ≫ j₀
    rw [← Category.assoc, ← yoneda.map_comp, ← Category.assoc, f_V.toImage_imageι]
    dsimp only [f_V]
    rw [Category.assoc, hv₁_π₁, ← Category.assoc, yoneda.map_comp, Category.assoc, hi₀j₀]
  -- Step 6: Integral closed substack `WT` of `T` (whole if `W.W.objects.prop = ⊤`, reduced induced otherwise).
  have hWT_ex : ∃ WT : IntegralClosedSubstack (StackOver.ofAlgSpace T),
      Function.Surjective WT.W.pointsMap ∧ (W.W.objects.prop = ⊤ → WT.W.objects.prop = ⊤) := by
    by_cases hW_full : W.W.objects.prop = ⊤
    · have hV_red : IsReduced (Va.1 : Scheme.{u}) :=
        isReduced_of_whole_integral_open X W hW_full Va.1 jV hjV_open
      have hT_red : IsReduced T_sch := isReduced_image_cfmc f_V
      have hT_int : IsIntegral T_sch := isIntegral_of_irreducibleSpace_of_isReduced T_sch
      obtain ⟨WT, hWT_top, _⟩ :=
        chowSchemeCover_single_schemeWholeSubstack (B := Spec (.of K)) T_sch hT_sep hT_lft hT_qc
      have hWT_surj : Function.Surjective WT.W.pointsMap := by
        have hmem : ∀ (T' : LocallyDiscrete Scheme.{u}ᵒᵖ)
            (w : (StackOver.ofAlgSpace T).X.toSchPseudofunctor.obj T'),
            WT.W.objects.prop T'
              (((𝟙 (StackOver.ofAlgSpace T).X :
                StackInGroupoids.Hom (StackOver.ofAlgSpace T).X (StackOver.ofAlgSpace T).X).app T').toFunctor.obj w) := by
          intro T' w; rw [hWT_top]; trivial
        intro z
        obtain ⟨a, rfl⟩ := StackPoints.exists_rep z
        obtain ⟨L, hL, x⟩ := a
        let ε := WT.W.lift (𝟙 (StackOver.ofAlgSpace T).X) hmem
        exact ⟨Quot.mk _ ⟨L, hL, (ε.app ⟨op L⟩).toFunctor.obj x⟩,
          (StackPoints.mk_eq_quot_mk ⟨L, hL, x⟩).symm⟩
      exact ⟨WT, hWT_surj, fun _ => hWT_top⟩
    · let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace T).X) :=
        dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace T).X
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace T.left)) :=
        dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace T.left)
      have hsch_cont : Continuous (schemePoint T_sch) := by
        have h1 : Continuous (fun y : T_sch => Points.map (𝟙 (yoneda.obj T_sch)) (schemePoint T_sch y)) :=
          continuous_iff_coinduced_le.mpr
            (le_iSup₂ (f := fun (V : Scheme.{u}) (u : yoneda.obj V ⟶ yoneda.obj T_sch) =>
              TopologicalSpace.coinduced (fun y : V => Points.map u (schemePoint V y)) inferInstance)
              T_sch (𝟙 (yoneda.obj T_sch)))
        simpa [pointsMap_id] using h1
      have hsch_surj : Function.Surjective (schemePoint T_sch) := by
        intro q₀
        obtain ⟨a, rfl⟩ := Points.exists_rep q₀
        obtain ⟨K₀, hK₀, ⟨eL⟩⟩ := a.isSpecOfField
        let : Field K₀ := hK₀.toField
        let ax : a.S ⟶ T_sch := a.x
        let g : Spec (.of K₀) ⟶ T_sch := eL.inv ≫ ax
        have hres := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K₀ T_sch g
        refine ⟨g (IsLocalRing.closedPoint K₀), ?_⟩
        rw [schemePoint]
        refine Points.sound ⟨a.S, a.isSpecOfField,
          eL.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo g)), 𝟙 a.S, ?_⟩
        change (eL.hom ≫ Spec.map _) ≫ T_sch.fromSpecResidueField _ = 𝟙 a.S ≫ ax
        rw [Category.assoc, hres, Category.id_comp, Iso.hom_inv_id_assoc]
      have hT_pts_irr : IrreducibleSpace (Points T.left.obj) :=
        Function.Surjective.irreducibleSpace hsch_cont hsch_surj
      obtain ⟨eT, _⟩ := points_space_agreement_homeomorph T.left
      have hT_stack_irr : IrreducibleSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace T).X) :=
        (Homeomorph.irreducibleSpace_iff eT).mp hT_pts_irr
      obtain ⟨WT, hWT_mem⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible
        (StackOver.ofAlgSpace T) hT Set.univ isClosed_univ hT_stack_irr.isIrreducible_univ
      have hWT_surj : Function.Surjective WT.W.pointsMap := by
        intro z
        obtain ⟨a, rfl⟩ := StackPoints.exists_rep z
        have ha_mem : WT.W.objects.prop ⟨op a.S⟩ a.x := (hWT_mem a).2 trivial
        exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, ha_mem⟩⟩,
          (StackPoints.mk_eq_quot_mk a).symm⟩
      exact ⟨WT, hWT_surj, fun h => absurd h hW_full⟩
  obtain ⟨WT, hWT_surj, hWT_full⟩ := hWT_ex
  have hdim_T : topologicalKrullDim (Va.1 : Scheme.{u}) = WT.dimension :=
    dimension_eq_dense_open_cfmc T WT hWT_surj Va.1 iV hiV_open hiV_dense
  have hdim_X : topologicalKrullDim (Va.1 : Scheme.{u}) = W.dimension :=
    dimension_eq_dense_open_cfmc X W hW_top Va.1 jV hjV_open hjV_dense
  exact ⟨T, hT, WT, p, q, pStack, qStack, hWT_surj, hdim_T.symm.trans hdim_X, hWT_full, hComm,
    hpStack_eq, hqStack_eq, hpStack_proper hT, hqStack_proper hT,
    ⟨Va.1, iV, jV, hV_ne, hiV_open, hiV_dense, hjV_open, hjV_dense, hV_comm⟩, hq_dense⟩

end HodgeAtoms.Stack
