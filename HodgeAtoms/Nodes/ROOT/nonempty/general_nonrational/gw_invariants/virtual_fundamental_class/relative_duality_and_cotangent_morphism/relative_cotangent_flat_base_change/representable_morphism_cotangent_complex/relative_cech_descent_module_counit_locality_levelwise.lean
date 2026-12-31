module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u


local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf (CechDiagram X hS f hf a)

/-- Locality of levelwise degree-zero descent along the smooth Čech augmentation, composite
counit form: for every index `n`, every étale object `V` of the `n`-th level algebraic space, and
every module sheaf `N` on the total site (no quasi-coherence assumed), if the section map of
the composite geometric/scalar-extension counit at the corresponding total-site object is an
isomorphism at every affine étale object `W` of that level equipped with a morphism `W ⟶ V` in
the small étale site of the level, then it is an isomorphism at `V`. -/
@[blueprint "relative_cech_descent_module_counit_locality_levelwise"]
theorem relativeCechDescentModuleCounitLocalityLevelwise
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) :
    ∀ (n : SemiSimplexCategoryᵒᵖ)
      (V : AlgebraicSpaceEtaleObject
        (ofAlgSpace ((CechDiagram X hS f hf a).obj n)).toSchPseudofunctor),
      (∀ (W : AlgebraicSpaceEtaleObject
          (ofAlgSpace ((CechDiagram X hS f hf a).obj n)).toSchPseudofunctor)
        (_hW : IsAffineEtaleObject W) (_k : W ⟶ V),
        IsIso (((modulePullbackCompAdjunction (SmallRing X)
          (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).counit.app N).val.app
            (op ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj W)))) →
      IsIso (((modulePullbackCompAdjunction (SmallRing X)
        (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).counit.app N).val.app
          (op ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj V))) := by
  intro n V h
  have locality {B : SchPseudofunctor.{u}} {P Q : (AlgebraicSpaceEtaleObject B)ᵒᵖ ⥤ Type (u + 1)}
      (φ : P ⟶ Q) (hP : Presheaf.IsSheaf (etaleTopology B) P)
      (hQ : Presheaf.IsSheaf (etaleTopology B) Q) (T : AlgebraicSpaceEtaleObject B)
      (e : ∀ W, IsAffineEtaleObject W → (W ⟶ T) → Function.Bijective (φ.app (op W))) :
      Function.Bijective (φ.app (op T)) := by
    let R (U : AlgebraicSpaceEtaleObject B) : Presieve U := fun {W} _ ↦ IsAffineEtaleObject W
    have hp (U : AlgebraicSpaceEtaleObject B) : Presieve.IsSheafFor P (R U) :=
      (Presieve.isSheafFor_iff_generate _).mpr
        ((isSheaf_iff_isSheaf_of_type _ _).mp hP _ (affineEtale_coversByProperty B U))
    -- This also gives injectivity on nonaffine overlaps of affine arrows to T.
    have inj (U : AlgebraicSpaceEtaleObject B) (k : U ⟶ T) :
        Function.Injective (φ.app (op U)) := by
      intro x x' hxx
      apply (hp U).isSeparatedFor.ext
      intro W i hi
      apply (e W hi (i ≫ k)).1
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxx]
    refine ⟨inj T (𝟙 T), fun y ↦ ?_⟩
    choose x hx using fun (W : AlgebraicSpaceEtaleObject B) (i : W ⟶ T) (hi : R T i) ↦
      (e W hi i).2 (Q.map i.op y)
    let t : Presieve.FamilyOfElements P (R T) := fun {W} i hi ↦ x W i hi
    have ht : t.Compatible := by
      intro U W Z g k i j hi hj comm
      apply inj Z (g ≫ i)
      dsimp only [t]
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hx U i hi, hx W j hj,
        ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, comm]
    obtain ⟨z, hz, _⟩ := hp T t ht
    refine ⟨z, ?_⟩
    have hq : Presieve.IsSheafFor Q (R T) :=
      (Presieve.isSheafFor_iff_generate _).mpr
        ((isSheaf_iff_isSheaf_of_type _ _).mp hQ _ (affineEtale_coversByProperty B T))
    apply hq.isSeparatedFor.ext
    intro W i hi
    rw [← NatTrans.naturality_apply, hz i hi]
    exact hx W i hi
  let D := CechDiagram X hS f hf a
  let I := SimplicialSpaceEtaleSite.degreeInclusion D n
  let c := (modulePullbackCompAdjunction (SmallRing X)
    (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).counit.app N
  let F := SheafOfModules.toSheaf.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)) ⋙
    sheafCompose (SimplicialSpaceEtaleSite.topology D) (forget AddCommGrpCat.{u + 1})
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine locality (Functor.whiskerLeft I.op (F.map c).hom)
    (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n _)
    (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n _) V ?_
  intro W hW k
  have := h W hW k
  exact ConcreteCategory.bijective_of_isIso (c.val.app (op (I.obj W)))

end HodgeAtoms.Stack
