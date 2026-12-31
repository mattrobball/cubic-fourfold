module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.chosen_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.section_map_comparison.etale_zariski_pullback_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.section_map_comparison.section_eq_to_iso_transport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.pullback_mate


public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The map chosen by the flat comparison satisfies its section condition
independently of the preservation witnesses. -/
theorem FlatSchemeDegreeZeroMapCondition.chosen {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)

    : ∃ e : (Scheme.Modules.pullback r).obj A ⟶ B,
      e = ((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose ∧
      FlatSchemeDegreeZeroMapCondition r K L A B a b μ e := by
  refine ⟨((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose, rfl, ?_⟩
  intro hl hc C k h θ adj rZ ηTypes εXTypes εYTypes TX TY commute m
  have hm : m = @degreeZeroMate X Y r _ _ _ K L μ hl hc := by
    dsimp only [m, adj, θ, h, k, C]
    unfold degreeZeroMate leftPullbackMate leftPullbackHomologyIso
    with_reducible congr 4
    delta HodgeAtoms.dmStackDerivedPullback
    with_reducible rfl
  intro U x
  refine (@chosen_sections X Y r _ _ _ K L A B a b μ hl hc U x).trans ?_
  refine congrArg (b.inv.app (op ((Opens.map r.base).obj U))) ?_
  refine (congrArg (fun m' => mateSection r m' U (a.hom.app (op U) (ULift.up x))) hm.symm).trans ?_
  generalize m = mNew
  unfold mateSection
  refine Eq.symm ?_
  refine (eq_of_heq (map_eqToIso_inv_heq _ rZ.geometric.R _ _ _)).trans ?_
  refine congrArg _ ?_
  refine (eq_of_heq (map_eqToIso_hom_heq _ (ε X).geometric.R _ _ _)).trans ?_
  refine congrArg _ ?_
  exact eq_of_heq (sectionEqToIsoTransport _ _ _ _)

end HodgeAtoms.Stack
