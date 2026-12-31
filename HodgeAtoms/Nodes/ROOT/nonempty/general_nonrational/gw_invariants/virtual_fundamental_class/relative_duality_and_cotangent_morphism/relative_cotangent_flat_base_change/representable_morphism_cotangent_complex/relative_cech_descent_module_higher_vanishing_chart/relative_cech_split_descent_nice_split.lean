module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.relative_cech_augmentation_direct_image_vanishing
import StacksFrontier.CategoryTheory.Sites.Cohomology.ObjectSections.DerivedSectionsVanishing

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))

/-- The split case with the full factorization and kernel-pair data supplied by
`relativeCechSplitLifts`: every lift of `W` factors through the chosen degree-zero lift `p`,
the two degree-one restrictions of `p` agree, and `d₀, d₁` is the kernel pair of `p`.  These
are exactly the data that make the Čech complex of lifts contractible. -/
@[blueprint "relative_cech_split_descent_nice_split"]
theorem relativeCechSplitDescentNiceSplit
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (q : ℤ) (hq : 0 < q)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U E : SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram
        (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
        (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)))
    (p : relativeCechEtaleLift hS f hf a U W) (d₀ d₁ : E ⟶ U)
    (σ : W.V ⟶ U.obj.left)
    (hU : U.obj.right.unop.len = 0) (hE : E.obj.right.unop.len = 1)
    (hfac : ∀ (C : SimplicialSpaceEtaleSite
        (strictifyRepresentedDiagram
          (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
          (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)))
      (l : (relativeCechEtalePullbackRepresentable hS f hf a W).obj (op C)),
      ∃ k : C ⟶ U, (relativeCechEtalePullbackRepresentable hS f hf a W).map k.op p = l)
    (hedge : (relativeCechEtalePullbackRepresentable hS f hf a W).map d₀.op p =
      (relativeCechEtalePullbackRepresentable hS f hf a W).map d₁.op p)
    (hpb : IsPullback d₀.hom.left d₁.hom.left p.liftedMap p.liftedMap)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    letI := _root_.Child1 ε
    Limits.IsZero
      (((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage ε).obj
          ((DerivedCategory.singleFunctor
            (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) 0).obj
            ((modulePullback (SmallRing X) (TotalRing X hS f hf a) ε).obj M)))).val.obj
          (op W)) := by
  exact (SheafOfModules.evaluation (ringCatSheaf (SmallRing X)) (op W)).map_isZero
    (relativeCechAugmentation_directImage_homology_isZero hS f hf a hX M q hq)

end HodgeAtoms.Stack