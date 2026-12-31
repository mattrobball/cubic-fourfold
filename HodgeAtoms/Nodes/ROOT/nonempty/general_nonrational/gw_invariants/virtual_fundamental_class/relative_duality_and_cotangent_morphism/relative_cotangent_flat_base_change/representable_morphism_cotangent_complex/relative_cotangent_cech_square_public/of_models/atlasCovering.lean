module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareAtlasTriangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI

section GenericDiagram

variable {C : Type v} [Category.{w} C] (D : Cᵒᵖ ⥤ AlgSpace.{u})

set_option quotPrecheck false in
local notation "raw" U:arg => ObjectProperty.FullSubcategory.obj U

/-- On the total étale site of any diagram of algebraic spaces, a sieve that reaches
every underlying point of each chart along a morphism invertible on the
indexing object is covering for the total étale topology. -/
theorem simplicialSpaceEtaleSite_sieve_covering_of_points
    (U : SimplicialSpaceEtaleSite D) (R : Sieve U)
    (hR : ∀ x : Points ((SimplicialSpaceEtaleSite.source).obj U).obj,
      ∃ (V : SimplicialSpaceEtaleSite D) (g : V ⟶ U), R g ∧
        IsIso (SimplicialSpaceEtaleSite.hom g).right ∧
        ∃ y : Points ((SimplicialSpaceEtaleSite.source).obj V).obj,
          Points.map ((SimplicialSpaceEtaleSite.source).map g).hom y = x) :
    R ∈ (SimplicialSpaceEtaleSite.topology D) U := by
  -- A chart morphism invertible on the indexing object has an etale source map:
  -- its source map composed with the target structure map equals the source
  -- structure map composed with an isomorphism of algebraic spaces.
  have hisoet : ∀ {A B : AlgSpace.{u}} (i : A ≅ B), IsEtaleSpaceHom i.hom := by
    intro A B i
    refine isEtaleSpaceHom_of_isPullback i.hom fun T t => ?_
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ i.inv.hom,
      yoneda.map (𝟙 T), IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩, ?_⟩
    exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2 inferInstance
  have het : ∀ {V : SimplicialSpaceEtaleSite _}
      (g : V ⟶ U), IsIso (SimplicialSpaceEtaleSite.hom g).right →
      IsEtaleSpaceHom ((SimplicialSpaceEtaleSite.source).map g) := by
    intro V g hg
    have hg' : IsIso (InducedCategory.Hom.hom g).right :=
      (SimplicialSpaceEtaleSite.isIso_hom_right_iff g).1 hg
    have hU : IsEtaleSpaceHom (ObjectProperty.FullSubcategory.obj U).hom :=
      (SimplicialSpaceEtaleSite.obj_eq U) ▸ SimplicialSpaceEtaleSite.property U
    have hV : IsEtaleSpaceHom (ObjectProperty.FullSubcategory.obj V).hom :=
      (SimplicialSpaceEtaleSite.obj_eq V) ▸ SimplicialSpaceEtaleSite.property V
    have hw := (InducedCategory.Hom.hom g).w
    simp only [Functor.id_map] at hw
    haveI := hg'
    have hcomp : IsEtaleSpaceHom ((ObjectProperty.FullSubcategory.obj V).hom ≫
        D.map (InducedCategory.Hom.hom g).right) :=
      isEtaleSpaceHom_comp _ _ hV (by
        simpa using hisoet (asIso (D.map (InducedCategory.Hom.hom g).right)))
    have hcomp2 : IsEtaleSpaceHom ((InducedCategory.Hom.hom g).left ≫
        (ObjectProperty.FullSubcategory.obj U).hom) := by
      rw [hw]
      exact hcomp
    have hsrc : (SimplicialSpaceEtaleSite.source).map g =
        (InducedCategory.Hom.hom g).left := by
      simp [SimplicialSpaceEtaleSite.source]
    rw [hsrc]
    exact isEtaleSpaceHom_of_comp _ _ hU hcomp2
  let R0 : Presieve U := fun V g =>
    R g ∧ IsIso (SimplicialSpaceEtaleSite.hom g).right
  have hR0 : R0 ∈ (SimplicialSpaceEtaleSite.precoverage _) U := by
    rw [SimplicialSpaceEtaleSite.precoverage_mem_iff]
    refine ⟨?_, fun x => ?_⟩
    · intro W f hf
      obtain ⟨-, hfiso⟩ := hf
      exact ⟨(SimplicialSpaceEtaleSite.isIso_hom_right_iff f).1 hfiso, het f hfiso⟩
    · obtain ⟨V, g, hgR, hgiso, y, hy⟩ := hR x
      exact ⟨V, g, ⟨hgR, hgiso⟩, y, hy⟩
  have hgen := (SimplicialSpaceEtaleSite.precoverage _).generate_mem_toGrothendieck hR0
  show R ∈ (SimplicialSpaceEtaleSite.topology D) U
  rw [SimplicialSpaceEtaleSite.topology_eq]
  refine GrothendieckTopology.superset_covering _ ?_ hgen
  rw [Sieve.generate_le_iff]
  intro V g hg
  exact hg.1

/-- On the total étale site of any diagram of algebraic spaces, the sieve generated by
one arrow `γ` is covering when `γ` is invertible on the indexing object and
its source map is the first projection of a pullback of an étale scheme
atlas along a map out of the source presheaf of the target chart. -/
theorem simplicialSpaceEtaleSite_atlas_sieve_covering (W W₁ : SimplicialSpaceEtaleSite D) (γ : W₁ ⟶ W)
    (hγiso : IsIso γ.hom.right)
    {C : SchemePresheaf.{u}} {A : Scheme.{u}}
    {b : ((SimplicialSpaceEtaleSite.source).obj W).obj ⟶ C}
    {aat : yoneda.obj A ⟶ C} (ha : EtaleAtlas aat)
    (hpb : ∃ π₂ : ((SimplicialSpaceEtaleSite.source).obj W₁).obj ⟶ yoneda.obj A,
      IsPullback ((SimplicialSpaceEtaleSite.source).map γ).hom π₂ b aat) :
    Sieve.ofArrows (fun _ : Unit => W₁) (fun _ => γ) ∈ (SimplicialSpaceEtaleSite.topology D) W := by
  refine simplicialSpaceEtaleSite_sieve_covering_of_points D W _ ?_
  intro x
  obtain ⟨y₀, hy₀⟩ := etaleAtlas_points_surjective aat ha (Points.map b x)
  obtain ⟨π₂, hπ₂⟩ := hpb
  obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback hπ₂ x (schemePoint A y₀) hy₀.symm
  refine ⟨W₁, γ, ?_, ?_, z, hz⟩
  · exact (Sieve.mem_ofArrows_iff (fun _ : Unit => W₁) (fun _ : Unit => γ) γ).2
      ⟨Unit.unit, 𝟙 W₁, (Category.id_comp γ).symm⟩
  · exact (SimplicialSpaceEtaleSite.isIso_hom_right_iff γ).2 hγiso

end GenericDiagram

end HodgeAtoms.Stack
