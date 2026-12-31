module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_higher_vanishing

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

/-- Chartwise positive-degree descent along the smooth Čech augmentation: for a
quasi-coherent module `N` on the total small étale site and every positive degree
`q`, the sections of the `q`-th cohomology sheaf of the unbounded total direct
image of `N` placed in degree zero vanish at every étale chart of `X`.  Over a
single chart this is cohomological descent for the fppf hypercover obtained by
base change (Stacks Project Tags 0DHD and 0DHE), with the augmented Čech complex
exact in positive degrees after the faithfully flat base change given by the
nerve itself. -/
@[blueprint "relative_cech_descent_module_higher_vanishing_chart"]
theorem relativeCechDescentModuleHigherVanishingChart
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N)
    (q : ℤ) (hq : 0 < q) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    letI := _root_.Child1 ε
    ∀ V : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X),
      Limits.IsZero
        (((HomologicalComplexUpToQuasiIso.homologyFunctor
            (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) (ComplexShape.up ℤ) q).obj
          ((unboundedTotalDirectImage ε).obj
            ((DerivedCategory.singleFunctor
              (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) 0).obj N))).val.obj
            (op V)) := by
  intro ε
  letI := _root_.Child1 ε
  intro V
  -- (a) Reduce to the pullback `ε^* (ε_* N)`: the module counit is an isomorphism at `N`.
  let adj := modulePullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a) ε
  have : IsIso (adj.counit.app N) := relativeCechDescentModuleCounitIso hS f hf a hX N hN
  let N₀ := (moduleDirectImage ε).obj N
  let H := DerivedCategory.singleFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) 0 ⋙
    unboundedTotalDirectImage ε ⋙
    HomologicalComplexUpToQuasiIso.homologyFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) (ComplexShape.up ℤ) q
  let M := H.obj ((modulePullback (SmallRing X) (TotalRing X hS f hf a) ε).obj N₀)
  let e : M ≅ H.obj N := H.mapIso (asIso (adj.counit.app N))
  -- (b) Separatedness over the covering sieve of split charts (the separatedness block of
  -- run muse-1216-xlpx, commit 8ca8b2c64b2, with the sieve of `relativeCechSplitLifts`).
  obtain ⟨T, hT, hTsplit⟩ := relativeCechSplitLifts hS f hf a hX V
  have hP : Presheaf.IsSheaf (etaleTopology (StackInGroupoids.toSchPseudofunctor X))
      (M.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u + 1}) M.isSheaf
  have hp : Presieve.IsSheafFor (M.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) T.arrows :=
    (isSheaf_iff_isSheaf_of_type _ _).mp hP _ hT
  have : Subsingleton ↥(M.val.obj (op V)) := by
    refine ⟨fun x y => ?_⟩
    apply hp.isSeparatedFor.ext
    intro W j hj
    -- (c) Split descent at each chart of the sieve.
    obtain ⟨U, E, p, d₀, d₁, σ, hU, -, -, -, -, hσ⟩ := hTsplit j hj
    have hW : Limits.IsZero (M.val.obj (op W)) :=
      relativeCechSplitDescentHigherVanishing hS f hf a hX N₀ q hq W U p hU σ hσ
    have : Subsingleton ((M.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}).obj (op W)) :=
      ModuleCat.subsingleton_of_isZero hW
    exact Subsingleton.elim _ _
  have hM : Limits.IsZero (M.val.obj (op V)) := ModuleCat.isZero_of_subsingleton _
  exact hM.of_iso ((SheafOfModules.evaluation _ (op V)).mapIso e).symm

end HodgeAtoms.Stack
