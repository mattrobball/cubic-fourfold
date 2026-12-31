module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import Mathlib.CategoryTheory.Sites.Point.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- Every chart-lift has an affine refinement: a morphism in the chart-lift category from it
to an affine chart-lift. -/
@[blueprint "relative_cotangent_stalk_chart_lift_affine_refinement"]
theorem chartLiftAffineRefinement (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ∀ k : ChartLift hS f hf a p, ∃ k' : ChartLift hS f hf a p,
      IsAffineChartLift hS f hf a k' ∧ Nonempty (k ⟶ k') := by
  intro k
  let D := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  let R : Presieve k.U := fun {W} g =>
    IsIso g.hom.right ∧ IsEtaleSpaceHom (SimplicialSpaceEtaleSite.source.map g) ∧
    (∃ A : AlgebraicGeometry.Scheme.{u}, AlgebraicGeometry.IsAffine A ∧
      Nonempty (SimplicialSpaceEtaleSite.source.obj W ≅ AlgSpace.ofScheme.obj A)) ∧
    ∃ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (i : V ⟶ k.V)
      (l : SimplicialSpaceEtaleSite.source.obj W ⟶ V.V),
      IsAffineEtaleObject V ∧
      SimplicialSpaceEtaleSite.source.map g ≫ k.lift.liftedMap = l ≫ i.φ
  have hR : Sieve.generate R ∈ (SimplicialSpaceEtaleSite.topology D @IsEtaleSpaceHom) k.U := by
    rw [SimplicialSpaceEtaleSite.topology_eq]
    apply Precoverage.generate_mem_toGrothendieck
    refine (SimplicialSpaceEtaleSite.precoverage_mem_iff _ _ _ _).mpr
      ⟨fun _ _ h => ⟨h.1, h.2.1⟩, ?_⟩
    intro x
    -- Work pointwise in the precoverage. The atlas need not be affine.
    have affinePoint (F : AlgSpace.{u}) (z : Points F.obj) :
        ∃ (A : Scheme.{u}) (_ : IsAffine A) (e : AlgSpace.ofScheme.obj A ⟶ F),
          IsEtaleSpaceHom e ∧ ∃ y : Points (AlgSpace.ofScheme.obj A).obj,
            Points.map e.hom y = z := by
      obtain ⟨P, b, hb⟩ := F.property.exists_etaleAtlas
      obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift hb z
      let e : AlgSpace.ofScheme.obj (P.affineCover.X i) ⟶ F :=
        ObjectProperty.homMk (yoneda.map (P.affineCover.f i) ≫ b)
      refine ⟨_, inferInstanceAs (IsAffine (P.affineCover.X i)), e, ?_, y, hy⟩
      have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
        ⟨fun _ _ hu hv => by
          have := hu
          have := hv
          infer_instance⟩
      have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
        MorphismProperty.relative_isStableUnderComposition (P := @Etale.{u}) (F := yoneda)
      have he : MorphismProperty.presheaf @Etale (yoneda.map (P.affineCover.f i) ≫ b) :=
        MorphismProperty.comp_mem _ _ _
          (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance) hb.etale
      exact (isEtaleSpaceHom_iff e).mpr (isRepresentableEtale_of_presheaf _ he)
    -- Cover the chart of X first. Pull its affine piece back along the lift,
    -- take an étale scheme refinement, and then refine its source to an affine.
    obtain ⟨B, hB, v, hv, y, hy⟩ := affinePoint k.V.V (Points.map k.lift.liftedMap.hom x)
    let V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj B
        v := (HodgeAtoms.Stack.ofPresheafHom v.hom).vcomp k.V.v
        isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).mp hv) k.V.isEtale }
    let i : V ⟶ k.V := (⟨v, Iso.refl _⟩ : EtaleSiteHom V k.V)
    obtain ⟨T, d, b, hb, hd, hs⟩ := exists_scheme_refinement_of_etale k.lift.liftedMap v hv
    obtain ⟨z, hz⟩ := hs x y hy.symm
    obtain ⟨A, hA, e, he, w, hw⟩ := affinePoint (AlgSpace.ofScheme.obj T) z
    have hed := isEtaleSpaceHom_comp e d he hd
    let W : SimplicialSpaceEtaleSite D :=
      ⟨⟨AlgSpace.ofScheme.obj A, k.U.obj.right, (e ≫ d) ≫ k.U.obj.hom⟩,
        isEtaleSpaceHom_comp _ _ hed (simplicialSpaceEtaleSite_isEtaleSpaceHom_hom k.U)⟩
    let g : W ⟶ k.U := ObjectProperty.homMk
      { left := e ≫ d
        right := 𝟙 _
        w := by
          rw [Functor.id_map, D.map_id, Category.comp_id] }
    refine ⟨W, g, ⟨inferInstanceAs (IsIso (𝟙 k.U.obj.right)), hed,
      ⟨A, hA, ⟨Iso.refl _⟩⟩, V, i, e ≫ b,
      (isAffineEtaleObject_iff V).mpr ⟨B, hB, ⟨Iso.refl _⟩⟩, ?_⟩, w, ?_⟩
    · exact (Category.assoc e d k.lift.liftedMap).trans
        ((congrArg (e ≫ ·) hb).trans (Category.assoc e b v).symm)
    · exact (pointsMap_comp e.hom d.hom w).trans ((congrArg (Points.map d.hom) hw).trans hz)
  obtain ⟨T, _, ⟨W, t, g, hg, rfl⟩, y, hy⟩ := p.jointly_surjective _ hR k.x
  obtain ⟨_, _, hW, V, i, l, hV, sq⟩ := hg
  have hp : p.fiber.map g (p.fiber.map t y) = k.x := by
    rw [p.fiber.map_comp] at hy
    exact hy
  let baseIso := relativeCechEtaleAugmentationNaturality hS f hf a g ≪≫
    Bicategory.whiskerLeftIso
      (HodgeAtoms.Stack.ofPresheafHom (SimplicialSpaceEtaleSite.source.map g).hom)
      k.lift.comparison ≪≫ (Bicategory.associator _ _ _).symm
  let transport := Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom l.hom) i.iso ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso
      (show (HodgeAtoms.Stack.ofPresheafHom l.hom ≫
            HodgeAtoms.Stack.ofPresheafHom i.φ.hom) ≅
          (HodgeAtoms.Stack.ofPresheafHom (SimplicialSpaceEtaleSite.source.map g).hom ≫
            HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom) from
        CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
          (show l.hom ≫ i.φ.hom = (SimplicialSpaceEtaleSite.source.map g).hom ≫
            k.lift.liftedMap.hom from
            congrArg (fun φ : SimplicialSpaceEtaleSite.source.obj W ⟶ k.V.V => φ.hom) sq.symm))
      (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  let k' : ChartLift hS f hf a p :=
    ⟨W, p.fiber.map t y, V, ⟨l, baseIso ≪≫ transport.symm⟩⟩
  refine ⟨k', (isAffineChartLift_iff hS f hf a k').mpr ⟨hV, hW⟩, ?_⟩
  let c : chartLiftCommaObj hS f hf a p k' ⟶ chartLiftCommaObj hS f hf a p k :=
    { left := ⟨g, hp⟩, right := i, w := sq }
  refine ⟨(⟨⟨c.op⟩, ?_⟩ : chartLiftHom hS f hf a k k')⟩
  exact (Iso.trans_assoc baseIso transport.symm transport).trans
    ((congrArg (Iso.trans baseIso) (Iso.symm_self_id transport)).trans (Iso.trans_refl baseIso))

end HodgeAtoms.Stack
