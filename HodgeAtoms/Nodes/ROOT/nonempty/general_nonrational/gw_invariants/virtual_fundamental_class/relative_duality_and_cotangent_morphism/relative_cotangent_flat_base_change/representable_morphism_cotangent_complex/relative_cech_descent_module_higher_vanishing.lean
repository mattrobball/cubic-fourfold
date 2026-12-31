module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart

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

/-- Higher-descent vanishing along the smooth Čech augmentation, target side: for a
quasi-coherent module `N` on the total small étale site, the unbounded total direct image
of `N` placed in degree zero has cohomology only in degree zero.

Route (see the node file): work over affine étale charts of `X`, where the base-changed
full Čech nerve is an fppf hypercover by algebraic spaces; Stacks Project Tags 0DHD and
0DHE give ordinary and cohomological descent there, and Olsson, *Sheaves on Artin
Stacks*, Proposition 4.4 and Theorem 2.3 pass from the full nerve to the semisimplicial
nerve used here. Local free presentations on the total site give cartesian modules with
quasi-coherent levels, so quasi-coherence of `N` suffices; Laszlo–Olsson Assumption 2.2.1
(which assumes an equivalence with quasi-inverse `Rε_*`) is not used. -/
@[blueprint "relative_cech_descent_module_higher_vanishing"]
theorem relativeCechDescentModuleHigherVanishing
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N)
    (q : ℤ) (hq : q ≠ 0) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    letI := _root_.Child1 ε
    Limits.IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage ε).obj
          ((DerivedCategory.singleFunctor
            (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) 0).obj N))) := by
  intro ε
  letI := _root_.Child1 ε
  by_cases hneg : q < 0
  · exact relativeCechDescentModuleHigherVanishingNegative ε N q hneg
  · have hpos : 0 < q := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hq)
    rw [Limits.IsZero.iff_id_eq_zero]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro ⟨V⟩
    have hV := relativeCechDescentModuleHigherVanishingChart hS f hf a hX N hN q hpos V
    exact hV.eq_of_src _ _

end HodgeAtoms.Stack
