module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.identity_single

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_single_assoc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.iterated_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans



open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency true

attribute [local instance] _root_.Child1

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


attribute [local irreducible] HodgeAtoms.Stack.inducedEtaleRingedToposMorphism HodgeAtoms.Stack.inducedEtaleGeometricMorphism
universe u


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] HasDerivedCategory.standard

/-- Pulling a derived difference along the identity square changes only its ideal coefficient. -/
theorem traceKernel_identity_restriction {T T' : Scheme.{u}} {i : T ⟶ T'} (hi : Thickening i)
    (K : DerivedCategory (DifferentialStackModules (schemeStack T))) (n : ℤ)
    (x : K ⟶ (DerivedCategory.singleFunctor _ n).obj (comparisonIdeal i)) :
  let hT := SDM T
  let idCell : Cell(schemeStack T, schemeStack T;
      Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor,
      schemeStackMap (𝟙 T)) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapId
      (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj T))).symm ≪≫
      eqToIso (congrArg algebraicSpaceStackMap (CategoryTheory.Functor.map_id AlgSpace.ofScheme T).symm)
  (dmDerivedPullbackIdentityIso (schemeStack T) hT).inv.app K ≫
    (dmEtaleDerivedTwoMorphism (X := schemeStack T) (Y := schemeStack T) hT hT idCell).hom.app K ≫
      squareZeroEtaleHomRestriction hi hi (IsPushout.id_vert i).w.symm (Iso.refl _) n x =
    x ≫ (DerivedCategory.singleFunctor _ n).map (squareZeroIdealChangeMap hi hi (Category.comp_id i)) := by
  intro hT idCell
  let c := squareZeroEtaleCoefficientMap hi hi (IsPushout.id_vert i).w.symm
  let e := dmDerivedPullbackIdentityIso (schemeStack T) hT
  let a := dmEtaleDerivedTwoMorphism (X := schemeStack T) (Y := schemeStack T) hT hT idCell
  let D := DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack T)) n
  let β := ringedToposSinglePullbackComparison
    (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 T)) hT hT) n (comparisonIdeal i)
  rw [squareZeroEtaleHomRestriction_eq, Iso.refl_inv, Category.id_comp]
  change e.inv.app K ≫ a.hom.app K ≫ (dmStackDerivedPullback (X := schemeStack T) (X' := schemeStack T) (schemeStackMap (𝟙 T)) hT hT).map x ≫
    β ≫ D.map c = _
  rw [← a.hom.naturality_assoc, ← e.inv.naturality_assoc, Functor.id_map]
  have hc : squareZeroIdealChangeMap hi hi (Category.comp_id i) =
      (dmModulePullbackIdIso (X := schemeStack T) hT (comparisonIdeal i)).hom ≫
      (dmModulePullbackTwoIso (X₁ := schemeStack T) (X₂ := schemeStack T) hT hT idCell (comparisonIdeal i)).hom ≫ c := by
    unfold squareZeroIdealChangeMap
    rfl
  rw [hc]
  apply congrArg (fun y => x ≫ y)
  exact traceKernel_identity_single (X := schemeStack T) hT _ idCell (comparisonIdeal i) (comparisonIdeal i) c n

end HodgeAtoms.Stack
