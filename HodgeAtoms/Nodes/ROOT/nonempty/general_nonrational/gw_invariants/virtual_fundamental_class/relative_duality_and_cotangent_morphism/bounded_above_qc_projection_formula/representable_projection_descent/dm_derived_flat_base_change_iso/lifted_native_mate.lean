module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.pullback.api
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.mate_iso_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.flat.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.qc_qs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_iso
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.TorIndependentBaseChangeIsIso
import StacksFrontier.AlgebraicGeometry.Perfect.TorIndependence

import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.mate_of_map

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] _root_.Child1
attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
set_option backward.isDefEq.respectTransparency false

theorem liftedNativeMate_isIso
    {X S Y T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (p : Y ⟶ X) (q : Y ⟶ T)
    [QuasiCompact f] [QuasiSeparated f] [AlgebraicGeometry.Flat g]
    (sq : IsPullback p q f g) (K : DerivedCategory X.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent) :
    IsIso ((mateEquiv (Stacks.Duality.derivedAdjunction f)
        (Stacks.Duality.derivedAdjunction q)
        ((Stacks.Duality.derivedPullbackCompIso q g).hom ≫
          (Stacks.Duality.derivedPullbackCompIso p f ≪≫
            eqToIso (congrArg (fun m => Stacks.Duality.derivedPullback m) sq.w)).inv)).app K) :=
  isIso_mate_of_baseChangeMap (Stacks.Duality.derivedAdjunction f) (Stacks.Duality.derivedAdjunction q)
    (Stacks.Duality.derivedPullbackCompIso q g)
    (Stacks.Duality.derivedPullbackCompIso p f ≪≫
      eqToIso (congrArg (fun m => Stacks.Duality.derivedPullback m) sq.w)) K
    (Stacks.Duality.isIso_quasiCoherentDerivedBaseChange sq
      (Stacks.AlgebraicGeometry.torIndependent_of_flat_right _ _) ⟨K, hK⟩)

end HodgeAtoms.SchemeEtaleZariski
