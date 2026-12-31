module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.chosen_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TopologicalSpace TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "DM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The cotangent map of a flat `f` satisfies the short section equation of `μ` as soon as the
chosen comparison map has the evaluation property on every `d c` with value `d (f♯ c)`. -/
private theorem cotangentMap_sections_of_evaluation {R : CommRingCat.{u}}
    {W W' : Scheme.{u}} (f : W' ⟶ W) [Flat f] [W.Over (Spec R)] [W'.Over (Spec R)]
    [f.IsOver (Spec R)]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W')))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W'))))
    (a : (uliftModulePresheaf.{u + 1} W.ringCatSheaf.obj (W.relativeDifferentials R).val) ≅
      schemeEtaleZariskiModulePresheaf W ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} W'.ringCatSheaf.obj (W'.relativeDifferentials R).val) ≅
      schemeEtaleZariskiModulePresheaf W' ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap f) (DM W) (DM W')).obj K ⟶ L)
    (H : ∀ (V : W.Opens) (c : Γ(W, V)), ∃ hyp : Prop,
      FlatSchemeDegreeZeroEvaluation f K L (W.relativeDifferentials R)
        (W'.relativeDifferentials R) a b μ V ((W.universalDerivation R).d (X := op V) c) hyp
        ((W'.universalDerivation R).d (X := op ((Opens.map f.base).obj V)) (f.app V c)) ∧ hyp)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing W) (SmallRing W')
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing W) (SmallRing W')
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')))] :
    ∀ (U : W.Opens) (x : (W.relativeDifferentials R).val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          (cotangentMap R f)).app U x) =
        b.inv.app (op ((Opens.map f.base).obj U))
          (mateSection f (degreeZeroMate f K L μ) U (a.hom.app (op U) (ULift.up x))) := by
  have hm : (((flatSchemeDegreeZeroComparison f K L (W.relativeDifferentials R)
      (W'.relativeDifferentials R) a b).choose_spec.choose_spec μ).exists.choose) =
      cotangentMap R f := by
    apply pullback_relativeDifferentials_hom_ext
    intro V c
    rw [cotangentMap_app_pullbackSections_d R f V c]
    obtain ⟨hyp, hE, hy⟩ := H V c
    exact flatSchemeDegreeZeroComparison_app_of_evaluation f K L (W.relativeDifferentials R)
      (W'.relativeDifferentials R) a b μ V _ _ _ hE hy
  intro U x
  rw [← hm]
  exact chosen_sections f K L (W.relativeDifferentials R) (W'.relativeDifferentials R) a b μ U x

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For schemes over an affine base `T ≅ Spec R` and a flat `f : W' → W` over `T`, the
ordinary cotangent map of `f` satisfies the short section equation of any derived map which
is the cotangent base change map, for the ordinary degree-zero models. -/
theorem cotangentMap_sections_of_baseChange {R : CommRingCat.{u}} {T W W' : Scheme.{u}}
    (eT : T ≅ Spec R) (s : W ⟶ T) (f : W' ⟶ W) [Flat f]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W')))]
    {ηZ : RingedToposMorphism (SmallRing T) (SmallRing T)}
    {δ : RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism (schemeStackMap s) (DM T) (DM W)).comp
        (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')))
      (ηZ.comp (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ s)) (DM T) (DM W')))}
    (μ : (dmStackDerivedPullback (schemeStackMap f) (DM W) (DM W')).obj
        (dmEtaleCotangentComplex (schemeStackMap s) (DM W) (DM T)) ⟶
      dmEtaleCotangentComplex (schemeStackMap (f ≫ s)) (DM W') (DM T))
    (hμ : μ = ringedToposCotangentBaseChange
      (inducedEtaleRingedToposMorphism (schemeStackMap s) (DM T) (DM W))
      (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ s)) (DM T) (DM W'))
      ηZ (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')) δ)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing W) (SmallRing W')
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing W) (SmallRing W')
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')))] :
    letI : W.Over (Spec R) := ⟨s ≫ eT.hom⟩
    letI : W'.Over (Spec R) := ⟨(f ≫ s) ≫ eT.hom⟩
    letI : f.IsOver (Spec R) := ⟨(Category.assoc f s eT.hom).symm⟩
    ∀ (U : W.Opens) (x : (W.relativeDifferentials R).val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          (cotangentMap R f)).app U x) =
        (ordinarySchemeDegreeZeroModel eT (f ≫ s)).exists.choose.inv.app
          (op ((Opens.map f.base).obj U))
          (mateSection f (degreeZeroMate f
            (dmEtaleCotangentComplex (schemeStackMap s) (DM W) (DM T))
            (dmEtaleCotangentComplex (schemeStackMap (f ≫ s)) (DM W') (DM T)) μ) U
            ((ordinarySchemeDegreeZeroModel eT s).exists.choose.hom.app (op U)
              (ULift.up x))) := by
  let : W.Over (Spec R) := ⟨s ≫ eT.hom⟩
  let : W'.Over (Spec R) := ⟨(f ≫ s) ≫ eT.hom⟩
  let : f.IsOver (Spec R) := ⟨(Category.assoc f s eT.hom).symm⟩
  have hμ' : (dmStackDerivedPullback (schemeStackMap f) (DM W) (DM W')).map
        (𝟙 (dmEtaleCotangentComplex (schemeStackMap s) (DM W) (DM T))) ≫ μ =
      ringedToposCotangentBaseChange
        (inducedEtaleRingedToposMorphism (schemeStackMap s) (DM T) (DM W))
        (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ s)) (DM T) (DM W'))
        ηZ (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')) δ := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact hμ
  exact cotangentMap_sections_of_evaluation f
    (dmEtaleCotangentComplex (schemeStackMap s) (DM W) (DM T))
    (dmEtaleCotangentComplex (schemeStackMap (f ≫ s)) (DM W') (DM T))
    (ordinarySchemeDegreeZeroModel eT s).exists.choose
    (ordinarySchemeDegreeZeroModel eT (f ≫ s)).exists.choose μ
    (fun V c => ⟨_, flatSchemeDegreeZeroEvaluation_of_baseChange eT s (DM W) (DM T)
      (dmEtaleCotangentComplex (schemeStackMap s) (DM W) (DM T))
      (W.relativeDifferentials R) (ordinarySchemeDegreeZeroModel eT s).exists.choose (𝟙 _) V c
      ((W.universalDerivation R).d (X := op V) c)
      eT f (f ≫ s) (DM W') (DM T) μ ⟨ηZ, δ, hμ'⟩, by
      rw [CategoryTheory.Functor.map_id]
      exact ((schemeEtaleZariskiModulePresheafMap (𝟙 _)).choose_spec V _).symm⟩)

end HodgeAtoms.Stack
