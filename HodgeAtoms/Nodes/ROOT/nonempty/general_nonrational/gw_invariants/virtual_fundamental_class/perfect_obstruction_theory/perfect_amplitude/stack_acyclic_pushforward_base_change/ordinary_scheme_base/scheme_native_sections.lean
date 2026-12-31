module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.lift_sections.api

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "idChart[" Z "]" =>
  ((schemeEtaleComparisonFunctor Z).obj (Scheme.Etale.mk (𝟙 Z))).object
set_option quotPrecheck false in
local notation "Gz[" Z "]" =>
  zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z idChart[Z].v idChart[Z].isEtale

set_option backward.isDefEq.respectTransparency false in
/-- If the lift of a finite locally free module `E` on a scheme `Z` to the small étale site is the
module `L`, then the sections of `E` over each open of `Z` are the sections of `L` over the
corresponding étale chart, compatibly with scalars and restriction. -/
theorem exists_schemeNativeSections {Z : Scheme.{0}} (E : Z.Modules)
    (hE : Scheme.Modules.isFiniteLocallyFree Z E) (L : ModEt[schemeStack Z])
    (e : (Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} Z).1 (RingEt[schemeStack Z])
          (etaleZariskiRingedToposMorphism Z)).obj ((nativeZariskiModuleLift Z).obj E) ≅ L) :
    ∃ τ : ∀ O : Z.Opens, Γ(E, O) ≃+ L.val.obj (op ((Gz[Z]).obj O)),
      (∀ (O : Z.Opens) (r : Γ(Z, O)) (x : Γ(E, O)),
        τ O (r • x) =
          chartRingSection (schemeStack Z) ((Gz[Z]).obj O)
            ((representedGlobalSectionsEvaluation O.toScheme).symm
              (Z.restrictFunctorΓ.inv.app (op O) r)) • τ O x) ∧
      (∀ {O' O : Z.Opens} (h : O' ≤ O) (x : Γ(E, O)),
        τ O' (E.val.map (homOfLE h).op x) = L.val.map ((Gz[Z]).map (homOfLE h)).op (τ O x)) := by
  let M0 := (nativeZariskiModuleLift Z).obj E
  obtain ⟨σ0, hσ0s, hσ0r⟩ := exists_nativeZariskiModuleLift_sections Z E
  let adj := Sheaf.modulePullbackDirectImageAdjunction
    (zariskiLiftedCommRingSheaf.{0, 1} Z).1 (RingEt[schemeStack Z])
    (etaleZariskiRingedToposMorphism Z)
  have : IsIso (adj.unit.app M0) :=
    (etaleZariskiQcEquivalenceData Z).1 M0 (nativeZariskiModuleLift_isQuasicoherent E hE)
  let f : M0 ⟶ (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism Z)).obj L :=
    adj.unit.app M0 ≫ (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism Z)).map e.hom
  have hf : ∀ U, Function.Bijective (f.val.app U) := fun U =>
    ConcreteCategory.bijective_of_isIso
      (((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map f).app U)
  let τ0 : ∀ O : Z.Opens, Γ(E, O) → L.val.obj (op ((Gz[Z]).obj O)) := fun O x =>
    f.val.app (op (AsSmall.up.obj O)) (σ0 O x)
  have hadd : ∀ O x y, τ0 O (x + y) = τ0 O x + τ0 O y := fun O x y => by
    change f.val.app (op (AsSmall.up.obj O)) (σ0 O (x + y)) = _
    rw [map_add]
    refine ((f.val.app (op (AsSmall.up.obj O))).hom.map_add (σ0 O x) (σ0 O y)).trans ?_
    exact etaleZariskiDirectImage_add Z L (op (AsSmall.up.obj O)) (τ0 O x) (τ0 O y)
  have hτ : ∀ O, Function.Bijective (τ0 O) := fun O =>
    (hf (op (AsSmall.up.obj O))).comp (σ0 O).bijective
  refine ⟨fun O => AddEquiv.ofBijective (AddMonoidHom.mk' (τ0 O) (hadd O)) (hτ O), ?_, ?_⟩
  · intro O r x
    change f.val.app (op (AsSmall.up.obj O)) (σ0 O (r • x)) = _
    rw [hσ0s]
    refine ((f.val.app (op (AsSmall.up.obj O))).hom.map_smul _ (σ0 O x)).trans ?_
    rw [chartRingSection_eq]
    exact etaleZariskiDirectImage_smul Z L (op (AsSmall.up.obj O)) (ULift.up r) (τ0 O x)
  · intro O' O h x
    change f.val.app (op (AsSmall.up.obj O')) (σ0 O' (E.val.map (homOfLE h).op x)) = _
    rw [hσ0r]
    refine (PresheafOfModules.naturality_apply f.val (AsSmall.up.map (homOfLE h)).op
      (σ0 O x)).trans ?_
    exact etaleZariskiDirectImage_map Z L (AsSmall.up.map (homOfLE h)).op (τ0 O x)

end HodgeAtoms.Stack
