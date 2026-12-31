module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0) (SheafOfModules.unit (Oet[X]))
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

theorem dmDerivedPullbackIdentityIso_isMonoidal (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    letI : (K[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX]).Braided :=
      pullback_symmetric_monoidal _ _ E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX]
    @NatTrans.IsMonoidal _ _ _ _ _ _
      (K[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX]) (𝟭 (DerivedCategory (Mod[X])))
      (dmDerivedPullbackIdentityIso X hX).hom inferInstance inferInstance := by
  letI i1 : (K[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX]).Braided :=
    pullback_symmetric_monoidal _ _ E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX]
  haveI hAdd : ∀ a : Sheaf.RingedToposMorphism (Ring[X]) (Ring[X]),
      (Sheaf.modulePullback (Ring[X]) (Ring[X]) a).Additive := fun a =>
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[X]) a).choose
  haveI hDer : ∀ a : Sheaf.RingedToposMorphism (Ring[X]) (Ring[X]),
      Functor.HasLeftDerivedFunctor
        ((Sheaf.modulePullback (Ring[X]) (Ring[X]) a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) := fun a =>
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[X]) a).choose_spec.2
  let M := ringedToposTotalLeftPullback.{u + 1} (Ring[X]) (Ring[X])
    E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX]
  let N := ringedToposTotalLeftPullback.{u + 1} (Ring[X]) (Ring[X]) (RingedToposMorphism.id (Ring[X]))
  letI iM : M.Braided := pullback_symmetric_monoidal (Ring[X]) (Ring[X]) _
  letI iN : N.Braided := pullback_symmetric_monoidal (Ring[X]) (Ring[X]) _
  let t₁ : M ⟶ N := (totalPullbackTwoMorphismComparison (etaleRingedToposIdentityIso X hX)).hom
  let t₂ : N ⟶ 𝟭 (DerivedCategory (Mod[X])) := (totalPullbackIdentityComparison (Ring[X])).hom
  have hh : (dmDerivedPullbackIdentityIso X hX).hom = t₁ ≫ t₂ :=
    congrArg Iso.hom (dmDerivedPullbackIdentityIso_eq hX)
  haveI ht₁ : NatTrans.IsMonoidal t₁ :=
    totalPullbackTwoMorphismComparison_monoidal_naturality (etaleRingedToposIdentityIso X hX)
  haveI ht₂ : NatTrans.IsMonoidal t₂ := totalPullbackIdentityComparison_monoidal_naturality (Ring[X])
  rw [hh]
  exact NatTrans.IsMonoidal.comp t₁ t₂
end HodgeAtoms
