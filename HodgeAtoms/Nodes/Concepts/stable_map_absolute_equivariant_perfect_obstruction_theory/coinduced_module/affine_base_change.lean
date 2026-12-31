module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.square_mate
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_evaluation_mate
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_flat_base_change_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartImageExistence.apex_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq

/-!
# Flat base change of quasi-coherent modules along affine morphisms of stacks
-/

public section

open CategoryTheory Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Φ(" f ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism f hX hY
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Mod(" X ")" => DifferentialStackModules X
local notation "qc(" X ")" => SheafOfModules.isQuasicoherent
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
  {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
  (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hY : IsDeligneMumford Y)
  (hT : IsDeligneMumford T)

/-- The derived base-change map of a 2-Cartesian square of stacks is the mate of the comparison of
the total pullbacks around the square of small étale topoi. -/
theorem nodalCartesianDerivedComparison_eq_totalPullbackSquareIso_mate
    (sq : TwoCartesianSquareAt f g k q) (A : DerivedCategory.{u + 1} Mod(X)) :
    nodalCartesianDerivedComparison sq hX hS hY hT A =
      (mateEquiv (derivedPullbackDirectImageAdjunction _ _ Φ(f, hS, hX)).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ Φ(q, hT, hY)).derivedAdj
        (totalPullbackSquareIso Φ(f, hS, hX) Φ(k, hX, hY) Φ(g, hS, hT) Φ(q, hT, hY)
          (etaleRingedToposCompositionIso g q hS hT hY)
          (etaleRingedToposCompositionIso f k hS hX hY)
          (etaleRingedToposTwoCellIso hS hY (cartesianSquareCell sq))).hom).app A := by
  rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq,
    dmDerivedPullbackCompIso_eq, dmDerivedPullbackCompIso_eq, dmEtaleDerivedTwoMorphism_eq,
    totalPullbackSquareIso_eq]
  rfl

/-- A quasi-coherent module has no higher direct images along a morphism represented by affine
schemes. -/
theorem affine_directImage_single_isZero_of_ne (hf : IsRepresentableWith affineOverTest.{u} f)
    (N : Mod(X)) (hN : N.IsQuasicoherent) (j : ℤ) (hj : j ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor Mod(S) j).obj
      ((unboundedTotalDirectImage Φ(f, hS, hX)).obj
        ((DerivedCategory.singleFunctor Mod(X) 0).obj N))) := by
  rcases lt_or_gt_of_ne hj with hj | hj
  · have : ((unboundedTotalDirectImage Φ(f, hS, hX)).obj
        ((DerivedCategory.singleFunctor Mod(X) 0).obj N)).IsGE 0 :=
      isGE_unboundedTotalDirectImage_obj _ _ 0
    exact DerivedCategory.isZero_of_isGE _ 0 j hj
  · exact affine_directImage_single_isZero f hS hX hf N hN j hj

/-- A quasi-coherent module placed in degree zero has quasi-coherent cohomology. -/
theorem homology_single_isQuasicoherent_stack (N : Mod(X)) (hN : N.IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor Mod(X) i).obj
      ((DerivedCategory.singleFunctor Mod(X) 0).obj N)).IsQuasicoherent := by
  by_cases h : i = 0
  · subst h
    exact qc(X).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso Mod(X) 0).app N).symm hN
  · have hz : IsZero ((DerivedCategory.homologyFunctor Mod(X) i).obj
        ((DerivedCategory.singleFunctor Mod(X) 0).obj N)) :=
      IsZero.of_iso
        (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 N i h)
        ((DerivedCategory.homologyFunctor Mod(X) i).mapIso
            ((DerivedCategory.singleFunctorIsoCompQ Mod(X) 0).app N) ≪≫
          (DerivedCategory.homologyFunctorFactors Mod(X) i).app _)
    exact isQuasicoherent_of_zero_object (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) _
          hz

/-- The derived base-change map along a flat morphism is invertible for a morphism represented by
affine schemes and a quasi-coherent module. -/
theorem affine_nodalCartesianDerivedComparison_isIso (sq : TwoCartesianSquareAt f g k q)
    (hf : IsRepresentableWith affineOverTest.{u} f)
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (N : Mod(X)) (hN : N.IsQuasicoherent) :
    IsIso (nodalCartesianDerivedComparison sq hX hS hY hT
      ((DerivedCategory.singleFunctor Mod(X) 0).obj N)) := by
  have hP : IsDeligneMumford (twoFibreProductStack f g) :=
    dmStackFibreProduct_isDeligneMumford f g hX hS hT
  exact (nodalCartesianDerivedComparison_isIso_iff_twoFibreProduct sq hX hS hY hT hP _).mpr
    (dmFlatBaseChangeGeneral f g hX hS hT hP (affineRepresentable_qcSeparated f hf)
      (affineRepresentable_scheme f hf) hg _ (homology_single_isQuasicoherent_stack N hN))

/-- Pullback along a flat morphism of stacks is computed termwise. -/
theorem flat_pullbackCochainComparison_isIso
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (K : CochainComplex Mod(S) ℤ) :
    IsIso ((ringedToposPullbackCochainComparison _ _ Φ(g, hS, hT)).app K) := by
  have := (representableFlat_modulePullback_exact g hS hT hg).1
  have := (representableFlat_modulePullback_exact g hS hT hg).2
  have := exactPullbackCochainComparison_isIso _ _ Φ(g, hS, hT)
  infer_instance

/-- Flat base change for modules: the base-change map of a strictly commuting 2-Cartesian square is
invertible at a quasi-coherent module when one side is represented by affine schemes and the other
is flat. -/
theorem affine_modulePullbackSquareMate_isIso (comm : q.vcomp g = k.vcomp f)
    (sq : TwoCartesianSquareAt f g k q) (hsq : cartesianSquareCell sq = eqc comm.symm)
    (hf : IsRepresentableWith affineOverTest.{u} f) (hq : IsRepresentableWith affineOverTest.{u} q)
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (hk : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) k)
    (N : Mod(X)) (hN : N.IsQuasicoherent) (hN' : ((modulePullback _ _ Φ(k, hX, hY)).obj N).IsQuasicoherent) :
    IsIso ((modulePullbackSquareMate Φ(f, hS, hX) Φ(k, hX, hY) Φ(g, hS, hT) Φ(q, hT, hY)
        (etaleRingedToposCompositionIso g q hS hT hY) (etaleRingedToposCompositionIso f k hS hX hY)
        (etaleRingedToposTwoCellIso hS hY (eqc comm.symm))).app N) := by
  have := (modulePullback_moduleDirectImage_additive k hX hY).1
  have := (modulePullback_moduleDirectImage_additive g hS hT).1
  refine isIso_modulePullbackSquareMate_of_derived_of_comparisons Φ(f, hS, hX) Φ(k, hX, hY)
    Φ(g, hS, hT) Φ(q, hT, hY) _ _ _ N
    (affine_directImage_single_isZero_of_ne hX hS hf N hN)
    (affine_directImage_single_isZero_of_ne hY hT hq _ hN')
    (flat_pullbackCochainComparison_isIso hX hY hk _)
    (flat_pullbackCochainComparison_isIso hS hT hg _) ?_
  have h := affine_nodalCartesianDerivedComparison_isIso hX hS hY hT sq hf hg N hN
  rw [nodalCartesianDerivedComparison_eq_totalPullbackSquareIso_mate, hsq] at h
  exact h

unseal dmModulePullback in
/-- Flat base change for modules in adjoint form: maps to the pullback of the direct image of a
quasi-coherent module `N` along a flat map correspond to maps to the pullback of `N`. -/
theorem affine_dmModulePullbackSquare_counit_bijective (comm : q.vcomp g = k.vcomp f)
    (hsq : IsStrictTwoCartesian q k g f comm)
    (hf : IsRepresentableWith affineOverTest.{u} f) (hq : IsRepresentableWith affineOverTest.{u} q)
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (hk : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) k)
    (N : Mod(X)) (hN : N.IsQuasicoherent)
    (E : Mod(T)) :
    Function.Bijective fun x : E ⟶ (dmModulePullback g hS hT).obj
        ((Sheaf.moduleDirectImage Φ(f, hS, hX)).obj N) =>
      (dmModulePullback q hT hY).map x ≫
        (dmModulePullbackSquare hY hT hX hS q g k f comm).hom.app
          ((Sheaf.moduleDirectImage Φ(f, hS, hX)).obj N) ≫
        (dmModulePullback k hX hY).map ((dmModulePullbackAdj f hS hX).counit.app N) := by
  obtain ⟨sq, hsq⟩ := isStrictTwoCartesian_iff.mp hsq
  exact bijective_dmModulePullbackSquare_counit f g k q hX hS hY hT comm N E
    (affine_modulePullbackSquareMate_isIso hX hS hY hT comm sq hsq hf hq hg hk N hN
      (dmModulePullback_isQuasicoherent k hX hY N hN))

end HodgeAtoms
