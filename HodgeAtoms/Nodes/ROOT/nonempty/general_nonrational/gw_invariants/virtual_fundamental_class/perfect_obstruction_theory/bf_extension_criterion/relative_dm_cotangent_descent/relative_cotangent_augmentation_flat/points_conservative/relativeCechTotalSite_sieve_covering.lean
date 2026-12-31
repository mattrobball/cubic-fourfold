module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
public import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Map
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

/-- On the strictified relative Čech diagram, a sieve that reaches every underlying point of
each chart along a morphism invertible on the indexing object is covering for the total small
étale topology. -/
@[blueprint "relativeCechTotalSite_sieve_covering"]
theorem relativeCechTotalSite_sieve_covering
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let J := SimplicialSpaceEtaleSite.topology D
    ∀ (U : SimplicialSpaceEtaleSite D) (R : Sieve U),
      (∀ x : Points ((SimplicialSpaceEtaleSite.source).obj U).obj,
        ∃ (V : SimplicialSpaceEtaleSite D) (g : V ⟶ U), R g ∧
          IsIso (SimplicialSpaceEtaleSite.hom g).right ∧
          ∃ y : Points ((SimplicialSpaceEtaleSite.source).obj V).obj,
            Points.map ((SimplicialSpaceEtaleSite.source).map g).hom y = x) →
      R ∈ J U := by
  intro D J U R hR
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

end HodgeAtoms.Stack
