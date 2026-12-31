module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.square_of_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.chosen_sections_eq

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" X:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "DM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

attribute [local irreducible] HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A square of flat maps of schemes: if the degree-zero maps along three sides are the chosen ones
for derived maps `μq`, `μr`, `μr'`, the map along the fourth side satisfies the section equation of
`μf`, and the square of derived maps commutes, then the square of module maps commutes. All objects
are variables, so that nothing about cotangent complexes is unfolded here. -/
@[blueprint "cotangent_smooth_exact_flat_zero_square"]
theorem square_of_flatDegreeZeroMaps {P P' W W' : Scheme.{u}} (q : P' ⟶ P) (r' : W' ⟶ P') (r : W ⟶ P) (f : W' ⟶ W)
    [hq : Flat q] [hr' : Flat r'] [hr : Flat r] [Flat f] (hfr : r' ≫ q = f ≫ r)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))) (A : P.Modules)
    (a : (uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf P ((H₀).obj K))
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))]
    (K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))) (A' : P'.Modules)
    (a' : (uliftModulePresheaf.{u + 1} P'.ringCatSheaf.obj A'.val) ≅
      schemeEtaleZariskiModulePresheaf P' ((H₀).obj K'))
    [locW : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W)))]
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W)))) (B : W.Modules)
    (b : (uliftModulePresheaf.{u + 1} W.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf W ((H₀).obj L))
    [locW' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W')))]
    (L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W')))) (B' : W'.Modules)
    (b' : (uliftModulePresheaf.{u + 1} W'.ringCatSheaf.obj B'.val) ≅
      schemeEtaleZariskiModulePresheaf W' ((H₀).obj L'))
    (μq : (dmStackDerivedPullback (schemeStackMap q) (DM P) (DM P')).obj K ⟶ K')
    (μr' : (dmStackDerivedPullback (schemeStackMap r') (DM P') (DM W')).obj K' ⟶ L')
    (μr : (dmStackDerivedPullback (schemeStackMap r) (DM P) (DM W)).obj K ⟶ L)
    (μf : (dmStackDerivedPullback (schemeStackMap f) (DM W) (DM W')).obj L ⟶ L')
    (eq : (Scheme.Modules.pullback q).obj A ⟶ A') (er' : (Scheme.Modules.pullback r').obj A' ⟶ B')
    (er : (Scheme.Modules.pullback r).obj A ⟶ B) (ef : (Scheme.Modules.pullback f).obj B ⟶ B')
    (h₁ : @IsFlatDegreeZeroMap P P' q hq locP locP' K K' A A' a a' μq eq)
    (h₂ : @IsFlatDegreeZeroMap P W r hr locP locW K L A B a b μr er)
    (h₃ : @IsFlatDegreeZeroMap P' W' r' hr' locP' locW' K' L' A' B' a' b' μr' er')
    (hf : ∀ [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing W) (SmallRing W')
        (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')))]
      [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing W) (SmallRing W')
        (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')))]
      (U : W.Opens) (x : B.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ ef).app U x) =
        b'.inv.app (op ((Opens.map f.base).obj U))
          (mateSection f (degreeZeroMate f L L' μf) U (b.hom.app (op U) (ULift.up x))))
    (hμ : (dmEtaleDerivedTwoMorphism (X := schemeStack P) (Y := schemeStack W') (DM P) (DM W')
          (eqToIso (schemeStackMap_comp_eq r' q))).hom.app K ≫
        (dmDerivedPullbackCompIso (schemeStackMap q) (schemeStackMap r') (DM P) (DM P') (DM W')).hom.app K ≫
        (dmStackDerivedPullback (schemeStackMap r') (DM P') (DM W')).map μq ≫ μr' =
      (dmEtaleDerivedTwoMorphism (X := schemeStack P) (Y := schemeStack W') (DM P) (DM W')
          (eqToIso ((congrArg schemeStackMap hfr).trans (schemeStackMap_comp_eq f r)))).hom.app K ≫
        (dmDerivedPullbackCompIso (schemeStackMap r) (schemeStackMap f) (DM P) (DM W) (DM W')).hom.app K ≫
        (dmStackDerivedPullback (schemeStackMap f) (DM W) (DM W')).map μr ≫ μf) :
    (Scheme.Modules.pullbackComp r' q).inv.app A ≫ (Scheme.Modules.pullback r').map eq ≫ er' =
      (Scheme.Modules.pullbackCongr hfr).hom.app A ≫ (Scheme.Modules.pullbackComp f r).inv.app A ≫
        (Scheme.Modules.pullback f).map er ≫ ef := by
  obtain ⟨_, _⟩ := flat_schemeModulePullback_exact q
  obtain ⟨_, _⟩ := flat_schemeModulePullback_exact r'
  obtain ⟨_, _⟩ := flat_schemeModulePullback_exact r
  obtain ⟨_, _⟩ := flat_schemeModulePullback_exact f
  exact square_of_sections q r' r f hfr K A a K' A' a' L B b L' B' b' μq μr' μr μf eq er' er ef
    (sections_of_eq_chosen q K K' A A' a a' μq eq h₁.eq)
    (sections_of_eq_chosen r' K' L' A' B' a' b' μr' er' h₃.eq)
    (sections_of_eq_chosen r K L A B a b μr er h₂.eq) hf hμ

end HodgeAtoms.Stack
