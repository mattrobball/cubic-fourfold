module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso.higher_vanishing
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.group_projection_representable
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.direct_image_bound_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_direct_image_preserves_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.derived_direct_image_bound_from_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.etale_site_affine_basis_acyclic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_direct_image_postnikov_convergence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_direct_image_preserves_countable_products

/-!
# The derived direct image along the split torus projection preserves upper bounds

The projection `T ×_S Y ⟶ Y` of a split torus is affine, so its derived direct image does not raise
the upper bound of the cohomology of a complex with quasi-coherent cohomology, bounded or not.
-/

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] _root_.Child1

/-- Let `f : X ⟶ Y` be a quasi-compact separated morphism of Deligne-Mumford stacks, representable
by schemes, whose derived direct image has no positive cohomology on quasi-coherent modules in
degree zero. Then its derived direct image preserves upper bounds of quasi-coherent cohomology. -/
@[blueprint "dm_derived_direct_image_upper_bound_of_acyclic"]
theorem isLE_directImage_of_single_isZero {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hf : IsRepresentableWith (fun _ _ q => IsQuasiCompactHom q ∧ IsSeparatedHom q) f)
    (hfs : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) f)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    (h : ∀ N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)),
      N.IsQuasicoherent → ∀ i : ℤ, 0 < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hY hX)).obj
          ((DerivedCategory.singleFunctor _ 0).obj N))))
    (E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) (n : ℤ)
    (hq : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj E).IsQuasicoherent)
    (hE : E.IsLE n) :
    ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hY hX)).obj E).IsLE n := by
  refine isLE_unboundedTotalDirectImage_of_standard (inducedEtaleRingedToposMorphism f hY hX)
    (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ?_ E n hq hE
  intro n E hq hvan i hi
  exact derivedDirectImageUpperBound_of_singleBound (inducedEtaleRingedToposMorphism f hY hX) 0
    (fun N hN i hi => isZero_directImage_single_standard _ N i (h N hN i hi))
    (fun E hE => dmStackPostnikovConvergence hX E hE)
    (fun Z => (unboundedTotalDirectImage_preservesLimits.{u + 1, 0, 0, _, _}
      (jR := HasDerivedCategory.standard _) (jS := HasDerivedCategory.standard _)
      (inducedEtaleRingedToposMorphism f hY hX)).preservesLimitsOfShape.preservesLimit)
    (fun E hE => dmDirectImage_homology_isQuasicoherent_standard f hX hY hf hfs E hE)
    (etaleSiteAffineBasisAcyclic hY) n E hq hvan i (by omega)

/-- Let `T` be the split torus of rank `r` over `S`, `Y` a Deligne–Mumford stack over `S` and
`p : T ×_S Y ⟶ Y` the projection. The derived direct image along `p` preserves upper bounds of
quasi-coherent cohomology. -/
theorem splitTorus_directImage_isLE {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
      (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)))]
    (E : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
      (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor))))
    (n : ℤ) (hq : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj E).IsQuasicoherent)
    (hE : E.IsLE n) :
    ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism
      (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Y)
        hY hP)).obj E).IsLE n :=
  isLE_directImage_of_single_isZero _ hP hY
    (groupSchemeActionProjection_quasiCompact_separated
      (splitTorusOver S (ULift.{u} (Fin r))).X Y)
    (groupSchemeActionProjection_representable_by_schemes
      (splitTorusOver S (ULift.{u} (Fin r))).X Y)
    (fun N hN i hi => splitTorus_directImage_homology_isZero r Y hY hP N hN i hi) E n hq hE

end HodgeAtoms
