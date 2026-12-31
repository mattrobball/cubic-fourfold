module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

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

/-- Split cohomological descent along the smooth Čech augmentation: over an étale chart
`W` of `X` carrying a degree-zero lift `p` from a total chart `U` together with a section
`σ` of its underlying map, the sections over `W` of every positive-degree cohomology sheaf
of the unbounded total direct image of the pullback `ε^* M` (placed in degree zero) of any
module sheaf `M` on the small étale site of `X` vanish.  The section gives an extra
degeneracy of the augmented semisimplicial nerve over `W`, which contracts each augmented
row of the descent spectral sequence. -/
@[blueprint "relative_cech_split_descent_higher_vanishing"]
theorem relativeCechSplitDescentHigherVanishing
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (q : ℤ) (hq : 0 < q)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram
        (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
        (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)))
    (p : relativeCechEtaleLift hS f hf a U W) (hU : U.obj.right.unop.len = 0)
    (σ : W.V ⟶ U.obj.left) (hσ : σ ≫ p.liftedMap = 𝟙 W.V) :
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
  intro ε
  letI := _root_.Child1 ε
  let H : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)) :=
    (HomologicalComplexUpToQuasiIso.homologyFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) (ComplexShape.up ℤ) q).obj
      ((unboundedTotalDirectImage ε).obj
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) 0).obj
          ((modulePullback (SmallRing X) (TotalRing X hS f hf a) ε).obj M)))
  change Limits.IsZero (H.val.obj (op W))
  -- Cover `W` by the nicely split charts supplied by `relativeCechSplitLifts`.
  obtain ⟨T, hT, hTsplit⟩ := relativeCechSplitLifts hS f hf a hX W
  have hP : Presheaf.IsSheaf (etaleTopology (StackInGroupoids.toSchPseudofunctor X))
      (H.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u + 1}) H.isSheaf
  have hp : Presieve.IsSheafFor (H.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) T.arrows :=
    (isSheaf_iff_isSheaf_of_type _ _).mp hP _ hT
  have hsub : Subsingleton ↥(H.val.obj (op W)) := by
    refine ⟨fun x y => ?_⟩
    apply hp.isSeparatedFor.ext
    intro W' j hj
    obtain ⟨U, E, p, d₀, d₁, σ, hU, hE, hfac, hedge, hpb, hσ⟩ := hTsplit j hj
    have hW' : Limits.IsZero (H.val.obj (op W')) :=
      relativeCechSplitDescentNiceSplit hS f hf a hX M q hq W' U E p d₀ d₁ σ
        hU hE hfac hedge hpb hσ
    haveI : Subsingleton ((H.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}).obj (op W')) :=
      ModuleCat.subsingleton_of_isZero hW'
    exact Subsingleton.elim _ _
  exact ModuleCat.isZero_of_subsingleton _

end HodgeAtoms.Stack
