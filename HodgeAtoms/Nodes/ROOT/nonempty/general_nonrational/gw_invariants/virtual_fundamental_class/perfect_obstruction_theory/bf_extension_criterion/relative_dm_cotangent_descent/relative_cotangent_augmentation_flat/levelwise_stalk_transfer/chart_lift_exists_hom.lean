module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
import Mathlib.CategoryTheory.Sites.Point.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_pullback_chart_cover_core
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- Every object of the opposite of the category of elements of `p` admits a morphism
into the image of a chart-lift: shrinking the total-site object (keeping the point
element) so that it lifts to an étale chart of the Deligne-Mumford stack `X`. -/
@[blueprint "relative_cotangent_stalk_chart_lift_exists_hom"]
theorem chartLiftExistsHom (hX : IsDeligneMumford X)
    (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ∀ d : (p.fiber.Elements)ᵒᵖ, ∃ k : ChartLift hS f hf a p,
      Nonempty (d ⟶ (chartLiftFunctor hS f hf a p).obj k) := by
  intro d
  let D := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  let U0 : SimplicialSpaceEtaleSite D := d.unop.obj
  let x0 : p.fiber.obj U0 := d.unop.val
  let L : AlgSpace.{u} := U0.obj.left
  let aug0 : (ofAlgSpace L).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    relativeCechEtaleObjectAugmentation hS f hf a U0
  let gaug : StackInGroupoids.Hom (ofAlgSpace L) X := aug0
  have hL : IsDeligneMumford (ofAlgSpace L) := algebraicSpace_isDeligneMumford L
  obtain ⟨A, pA, hpAEt, hpASurj⟩ := hX.exists_etale_atlas
  let Vatlas : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    atlasOpenChart A pA hpAEt A (𝟙 A) (by infer_instance)
  have hcov : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun _ : PUnit.{u + 2} => Vatlas) :=
    atlas_open_charts_coversTop hX A pA hpAEt hpASurj PUnit.{u + 2}
      (fun _ => A) (fun _ => 𝟙 A) (fun _ => by infer_instance)
      (fun t => ⟨PUnit.unit, t, rfl⟩)
  obtain ⟨Wfam, hWcov, hs⟩ := etaleChartCoverCore gaug hX hL
    (fun _ : PUnit.{u + 2} => Vatlas) hcov
  let W0 : AlgebraicSpaceEtaleObject (ofAlgSpace L).toSchPseudofunctor :=
    Wfam PUnit.unit
  obtain ⟨s0⟩ := hs PUnit.unit
  -- The identity chart of `L` in its own small étale site.
  let topL : AlgebraicSpaceEtaleObject (ofAlgSpace L).toSchPseudofunctor :=
    { V := L
      v := Pseudofunctor.StrongTrans.id _
      isEtale := IsRepresentableWith.of_fiberwiseEquiv (𝟙 (ofAlgSpace L))
        (StackInGroupoids.Hom.isFiberwiseEquiv_id _) _
        (fun T => ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, by
          have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by
            simp
          rw [hid]
          exact inferInstanceAs (AlgebraicGeometry.Etale (𝟙 T))⟩) }
  let R : Presieve U0 := fun {W} g =>
    IsIso g.hom.right ∧ IsEtaleSpaceHom (SimplicialSpaceEtaleSite.source.map g) ∧
    Nonempty (relativeCechEtaleLift hS f hf a W Vatlas)
  have hR : Sieve.generate R ∈ (SimplicialSpaceEtaleSite.topology D @IsEtaleSpaceHom) U0 := by
    rw [SimplicialSpaceEtaleSite.topology_eq]
    apply Precoverage.generate_mem_toGrothendieck
    refine (SimplicialSpaceEtaleSite.precoverage_mem_iff _ _ _ _).mpr
      ⟨fun _ _ h => ⟨h.1, h.2.1⟩, ?_⟩
    intro ξ
    have htop : Sieve.ofObjects Wfam topL ∈
        etaleTopology (ofAlgSpace L).toSchPseudofunctor topL := hWcov topL
    obtain ⟨Z, fZ, hfZmem, y, hy⟩ :=
      etaleTopology_pointSurj_of_mem (ofAlgSpace L) hL htop ξ
    obtain ⟨_, ⟨b⟩⟩ := hfZmem
    -- Restrict the section pair over `W0` along `b : Z ⟶ W0`.
    let sZ := ((sectionPairFunctor gaug hX hL).obj Vatlas).obj.map b.op s0
    let Wsite : SimplicialSpaceEtaleSite D :=
      ⟨⟨Z.V, U0.obj.right, (EtaleSiteHom.φ fZ) ≫ U0.obj.hom⟩,
        isEtaleSpaceHom_comp _ _ (etaleSiteHom_isEtale _ hL fZ)
          (simplicialSpaceEtaleSite_isEtaleSpaceHom_hom U0)⟩
    let g : Wsite ⟶ U0 := ObjectProperty.homMk
      { left := EtaleSiteHom.φ fZ
        right := 𝟙 _
        w := by
          show (EtaleSiteHom.φ fZ) ≫ U0.obj.hom =
            ((EtaleSiteHom.φ fZ) ≫ U0.obj.hom) ≫ D.map (𝟙 U0.obj.right)
          rw [CategoryTheory.Functor.map_id, Category.comp_id] }
    have hstep : (HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ fZ).hom ≫ aug0) ≅
        (Z.v ≫ aug0) :=
      Bicategory.whiskerRightIso
        ((Bicategory.rightUnitor _).symm ≪≫ (EtaleSiteHom.iso fZ).symm) aug0
    let liftZ : relativeCechEtaleLift hS f hf a Wsite Vatlas :=
      ⟨sZ.1, relativeCechEtaleAugmentationNaturality hS f hf a g ≪≫ hstep ≪≫
        sZ.2.symm⟩
    refine ⟨Wsite, g, ⟨inferInstanceAs (IsIso (𝟙 U0.obj.right)),
      etaleSiteHom_isEtale _ hL fZ, ⟨liftZ⟩⟩, y, ?_⟩
    exact hy
  obtain ⟨T, _, ⟨W, t, g, hg, rfl⟩, y, hy⟩ := p.jointly_surjective _ hR x0
  obtain ⟨_, _, ⟨liftW⟩⟩ := hg
  have hp : p.fiber.map g (p.fiber.map t y) = x0 := by
    rw [p.fiber.map_comp] at hy
    exact hy
  let k : ChartLift hS f hf a p := ⟨W, p.fiber.map t y, Vatlas, liftW⟩
  refine ⟨k, ⟨?_⟩⟩
  rw [chartLiftFunctor_obj hS f hf a k]
  exact Quiver.Hom.op (Functor.Elements.homMk g hp)

end HodgeAtoms.Stack
