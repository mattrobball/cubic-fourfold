module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.module_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Flat base change for a morphism represented by affine schemes over a base scheme,
along a flat morphism of schemes, on complexes with quasi-coherent homology. -/
@[blueprint "dm_affine_scheme_base_change"]
theorem dmAffineSchemeBaseChange
    {X : StackInGroupoids.{u}} {S Z : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S))
    (z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford (schemeStack S))
    (hZ : IsDeligneMumford (schemeStack Z))
    (hP : IsDeligneMumford (twoFibreProductStack f z))
    (hf : IsRepresentableWith (fun {F _} v =>
      ∃ (V : Scheme.{u}) (i : yoneda.obj V ≅ F),
        IsAffineHom (yoneda.preimage (i.hom ≫ v))) f)
    (hz : Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj Z) (Y := yoneda.obj S) z)))
    (A : DerivedCategory (SheafOfModules.{u + 1} (O(X))))
    (hA : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(X))) i).obj A).IsQuasicoherent) :
    IsIso ((dmDerivedBaseChangeComparison f z hX hS hZ hP).app A) := by
  have hzflat := representableFlat_of_flat_preimage z hz
  have hpflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f z :
        StackInGroupoids.Hom (twoFibreProductStack f z) X) :=
    twoFiberProductFst_isRepresentableWith_gen f z X.isGroupoid (schemeStack Z).isGroupoid hzflat
  have hq := affineRepresentable_snd f z hf
  rw [dmDerivedBaseChangeComparison_eq]
  obtain ⟨-, -, -, -, -, -, -, hcomp⟩ :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  rw [dmDerivedBaseChangeComparisonOfCell_eq, hcomp, hcomp,
    dmDerivedPullbackCompIso_eq, dmDerivedPullbackCompIso_eq,
    dmEtaleDerivedTwoMorphism_eq, ← CategoryTheory.Sheaf.totalPullbackSquareIso_eq]
  refine isIso_derivedSquareMate_of_affine f z _ _ hX hS hZ hP _ _ _ hf hq hpflat hzflat
    (fun M hM => ?_) A hA
  rw [← etaleSquareMate_eq]
  exact isIso_etaleSquareMate_app_of_affine_flat f z hX hS hZ hP _ _ rfl rfl hf _ M hM

end HodgeAtoms.Stack
