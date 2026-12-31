module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Basic
import StacksFrontier.CategoryTheory.Abelian.RightDerivedOfEquivalence
import StacksFrontier.AlgebraicGeometry.Modules.AffineSections
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0

/-- A finite locally free module on the small étale site of a scheme has a finite
locally free native Zariski model whose étale pullback of its native lift is the
module. -/
theorem exists_nativeModel_of_etaleFiniteLocallyFree {Z : Scheme.{0}}
    (W : ModEt[schemeStack Z])
    (hW : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Z]) W) :
    ∃ N : Z.Modules, Scheme.Modules.isFiniteLocallyFree Z N ∧
      Nonempty ((Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} Z).1
          (RingEt[schemeStack Z]) (etaleZariskiRingedToposMorphism Z)).obj
            ((nativeZariskiModuleLift Z).obj N) ≅ W) := by
  obtain ⟨N, hNfin, ⟨e⟩⟩ := etaleFiniteLocallyFree_zariskiDirectImageIso Z W hW
  have hWqc : SheafOfModules.isQuasicoherent (Oet[schemeStack Z]) W := by
    haveI : W.IsLocallyFree := hW.1
    infer_instance
  have hcounit : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism Z)).counit.app W) :=
    (etaleZariskiQcEquivalenceData Z).2.1 W hWqc
  exact ⟨N, hNfin, ⟨(Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} Z).1
        (RingEt[schemeStack Z]) (etaleZariskiRingedToposMorphism Z)).mapIso e ≪≫
    asIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism Z)).counit.app W)⟩⟩

/-- Two finite locally free native modules on a scheme with isomorphic étale
realizations are isomorphic: the unit of the étale–Zariski adjunction at their
native lifts is invertible, and the native lift is fully faithful. -/
theorem nativeIso_of_etaleRealizationIso {X : Scheme.{0}} {M N : X.Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree X M)
    (hN : Scheme.Modules.isFiniteLocallyFree X N)
    (e : (Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} X).1
        (RingEt[schemeStack X]) (etaleZariskiRingedToposMorphism X)).obj
          ((nativeZariskiModuleLift X).obj M) ≅
      (Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} X).1
        (RingEt[schemeStack X]) (etaleZariskiRingedToposMorphism X)).obj
          ((nativeZariskiModuleLift X).obj N)) :
    Nonempty (M ≅ N) := by
  have hMqc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} X).1)
      ((nativeZariskiModuleLift X).obj M) := by
    haveI : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} X).1)
        ((nativeZariskiModuleLift X).obj M) :=
      nativeZariskiModuleLift_isFiniteLocallyFree M hM
    haveI : ((nativeZariskiModuleLift X).obj M).IsLocallyFree := by
      exact (nativeZariskiModuleLift_isFiniteLocallyFree M hM).1
    infer_instance
  have hNqc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} X).1)
      ((nativeZariskiModuleLift X).obj N) := by
    haveI : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} X).1)
        ((nativeZariskiModuleLift X).obj N) :=
      nativeZariskiModuleLift_isFiniteLocallyFree N hN
    haveI : ((nativeZariskiModuleLift X).obj N).IsLocallyFree := by
      exact (nativeZariskiModuleLift_isFiniteLocallyFree N hN).1
    infer_instance
  have hunitM : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism X)).unit.app
        ((nativeZariskiModuleLift X).obj M)) :=
    (etaleZariskiQcEquivalenceData X).1 _ hMqc
  have hunitN : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism X)).unit.app
        ((nativeZariskiModuleLift X).obj N)) :=
    (etaleZariskiQcEquivalenceData X).1 _ hNqc
  have hlift : (nativeZariskiModuleLift X).obj M ≅ (nativeZariskiModuleLift X).obj N :=
    asIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X)).unit.app
          ((nativeZariskiModuleLift X).obj M)) ≪≫
      (Sheaf.moduleDirectImage
        (etaleZariskiRingedToposMorphism X)).mapIso e ≪≫
      (asIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X)).unit.app
          ((nativeZariskiModuleLift X).obj N))).symm
  haveI : (nativeZariskiModuleLift X).Full :=
    (nativeZariskiModuleLift_full_and_faithful X).1
  haveI : (nativeZariskiModuleLift X).Faithful :=
    (nativeZariskiModuleLift_full_and_faithful X).2
  exact ⟨(CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    (nativeZariskiModuleLift X)).preimageIso hlift⟩

/-- Pullback of a finite locally free native module along a scheme morphism is
finite locally free. -/
theorem isFiniteLocallyFree_schemePullback {X Y : Scheme.{0}} (f : X ⟶ Y)
    {M : Y.Modules} (hM : Scheme.Modules.isFiniteLocallyFree Y M) :
    Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback f).obj M) := by
  haveI : M.IsLocallyFree := hM.1
  haveI : M.IsFinitePresentation := hM.2
  exact ⟨Scheme.Modules.isLocallyFree_pullback f M,
    Scheme.Modules.isFinitePresentation_pullback f M⟩

/-- A module over a field whose extension of scalars to a field extension is a
subsingleton is a subsingleton. -/
theorem subsingleton_of_subsingleton_tensorProduct_field_ext
    {K L M : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup M] [Module K M]
    (h : Subsingleton (TensorProduct K L M)) : Subsingleton M := by
  refine ⟨fun x y => ?_⟩
  have hinj : Function.Injective
      ((LinearMap.rTensor M (Algebra.linearMap K L)) ∘
        (TensorProduct.lid K M).symm) :=
    (Module.Flat.rTensor_preserves_injective_linearMap (M := M)
      (Algebra.linearMap K L) (FaithfulSMul.algebraMap_injective K L)).comp
        (TensorProduct.lid K M).symm.injective
  exact hinj (Subsingleton.elim _ _)

/-- Vanishing of a cohomology group transports along pullback by a scheme
isomorphism. -/
theorem subsingleton_cohomology_pullback_schemeIso {X Y : Scheme.{0}} (σ : X ≅ Y)
    (M : Y.Modules) (n : ℕ)
    (h : Subsingleton (Scheme.Modules.Cohomology M n)) :
    Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback σ.hom).obj M) n) := by
  haveI : (Scheme.Modules.pushforward σ.hom).IsEquivalence :=
    CategoryTheory.Functor.IsEquivalence.mk' (Scheme.Modules.pullback σ.hom)
      (show 𝟭 X.Modules ≅ Scheme.Modules.pushforward σ.hom ⋙
          Scheme.Modules.pullback σ.hom from
        ((CategoryTheory.Functor.isoWhiskerRight
            (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackIsoPushforward σ).symm
            (Scheme.Modules.pullback σ.hom)) ≪≫
          ((Scheme.Modules.pullbackComp σ.hom σ.inv) ≪≫
            (Scheme.Modules.pullbackCongr σ.hom_inv_id) ≪≫
            (Scheme.Modules.pullbackId X))).symm)
      (show Scheme.Modules.pullback σ.hom ⋙ Scheme.Modules.pushforward σ.hom ≅
          𝟭 Y.Modules from
        (CategoryTheory.Functor.isoWhiskerLeft (Scheme.Modules.pullback σ.hom)
            (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackIsoPushforward σ).symm) ≪≫
          ((Scheme.Modules.pullbackComp σ.inv σ.hom) ≪≫
            (Scheme.Modules.pullbackCongr σ.inv_hom_id) ≪≫
            (Scheme.Modules.pullbackId Y)))
  haveI := (Scheme.Modules.pushforward σ.hom).additive_of_preserves_binary_products
  have hvan : ∀ q : ℕ, Limits.IsZero
      ((σ.hom.higherDirectImage (q + 1)).obj
        ((Scheme.Modules.pullback σ.hom).obj M)) :=
    fun q => Stacks.CategoryTheory.Functor.isZero_rightDerived_of_isEquivalence _ _ q
  have hiff := σ.hom.subsingleton_cohomology_pushforward_iff_of_isZeroHigherDirectImage
    ((Scheme.Modules.pullback σ.hom).obj M) hvan n
  have hpush : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pushforward σ.hom).obj
        ((Scheme.Modules.pullback σ.hom).obj M)) n) :=
    ((Scheme.Modules.cohomologyFunctor Y n).mapIso
      (Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardObjIsoOfPullbackIso σ
        (Iso.refl _))).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr h
  exact hiff.mp hpush

/-- The two pullback composites around the change-of-topology square of a scheme
morphism agree, with the Deligne–Mumford witnesses for scheme stacks. -/
noncomputable def etaleZariskiCompIso {Z D : Scheme.{0}} (w : D ⟶ Z) :
    Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} Z).1
        (zariskiLiftedCommRingSheaf.{0, 1} D).1
        (zariskiLiftedRingedToposMorphism.{0, 1} w) ⋙
      Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} D).1
        (RingEt[schemeStack D]) (etaleZariskiRingedToposMorphism D) ≅
    Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} Z).1
        (RingEt[schemeStack Z]) (etaleZariskiRingedToposMorphism Z) ⋙
      Sheaf.modulePullback (RingEt[schemeStack Z]) (RingEt[schemeStack D])
        (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap w)
          (schemeStack_isDeligneMumford Z) (schemeStack_isDeligneMumford D)) := by
  have hZ : schemeStack_isDeligneMumford Z =
      algebraicSpace_isDeligneMumford (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Z) :=
    Subsingleton.elim _ _
  have hD : schemeStack_isDeligneMumford D =
      algebraicSpace_isDeligneMumford (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj D) :=
    Subsingleton.elim _ _
  rw [hZ, hD]
  exact HodgeAtoms.SchemeEtaleZariski.schemeCurveIndexPullbackSquare w
    (Classical.choose (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiRingedSquare w))

/-- The étale realization of the native pullback of a native model along a scheme
morphism is the pullback of the stack module along the composite stack morphism. -/
theorem etaleRealization_pullback_rel {C : StackOver ℂₛ} (hC : IsDeligneMumford C.X)
    {Z D : Scheme.{0}} (F : ModEt[C.X])
    (ι : StackInGroupoids.Hom (schemeStack Z) C.X) {E : Z.Modules}
    (hE : Nonempty ((Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} Z).1
        (RingEt[schemeStack Z]) (etaleZariskiRingedToposMorphism Z)).obj
          ((nativeZariskiModuleLift Z).obj E) ≅
      (Sheaf.modulePullback (RingEt[C.X]) (RingEt[schemeStack Z])
        (inducedEtaleRingedToposMorphism ι hC
          (schemeStack_isDeligneMumford Z))).obj F))
    (w : D ⟶ Z) :
    Nonempty ((Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} D).1
        (RingEt[schemeStack D]) (etaleZariskiRingedToposMorphism D)).obj
          ((nativeZariskiModuleLift D).obj
            ((Scheme.Modules.pullback w).obj E)) ≅
      (Sheaf.modulePullback (RingEt[C.X]) (RingEt[schemeStack D])
        (inducedEtaleRingedToposMorphism
          ((HodgeAtoms.schemeStackMap w).vcomp ι) hC
          (schemeStack_isDeligneMumford D))).obj F) := by
  obtain ⟨eE⟩ := hE
  refine ⟨(Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} D).1
      (RingEt[schemeStack D]) (etaleZariskiRingedToposMorphism D)).mapIso
      (asIso ((nativeZariskiLift_pullback w).app E)).symm ≪≫
    (etaleZariskiCompIso w).app _ ≪≫
    (Sheaf.modulePullback (RingEt[schemeStack Z]) (RingEt[schemeStack D])
      (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap w)
        (schemeStack_isDeligneMumford Z) (schemeStack_isDeligneMumford D))).mapIso eE ≪≫
    ((HodgeAtoms.etaleModuleCompIso ι (HodgeAtoms.schemeStackMap w) hC
      (schemeStack_isDeligneMumford Z) (schemeStack_isDeligneMumford D)).symm.app F)⟩

end HodgeAtoms.Stack
