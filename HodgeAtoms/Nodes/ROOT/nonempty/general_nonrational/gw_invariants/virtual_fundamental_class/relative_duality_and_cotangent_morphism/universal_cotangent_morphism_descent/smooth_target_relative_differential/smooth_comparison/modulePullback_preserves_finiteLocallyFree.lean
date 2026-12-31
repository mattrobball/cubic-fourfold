module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullbackPreservesFiniteLocalGenerators

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- Module pullback along a morphism of ringed topoi keeps finite local freeness,
in the universes used here. -/
@[blueprint "module_pullback_preserves_finite_locally_free"]
theorem modulePullback_preserves_isFiniteLocallyFree
    {C Dd : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} Dd]
    {J : GrothendieckTopology C} {Ktop : GrothendieckTopology Dd}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf Ktop CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R S) {M : SheafOfModules.{u + 1} (ringCatSheaf R)}
    [J.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [Ktop.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [HasWeakSheafify Ktop AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [Ktop.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify J (Type (u + 1))] [HasSheafify Ktop (Type (u + 1))]
    [HasSheafify J AddCommGrpCat.{u + 1}] [HasSheafify Ktop AddCommGrpCat.{u + 1}]
    [∀ Xc : C, HasWeakSheafify (J.over Xc) AddCommGrpCat.{u + 1}]
    [∀ Xc : C, (J.over Xc).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [∀ Yc : Dd, HasWeakSheafify (Ktop.over Yc) AddCommGrpCat.{u + 1}]
    [∀ Yc : Dd, (Ktop.over Yc).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [∀ Xc : C, HasSheafify (J.over Xc) AddCommGrpCat.{u + 1}]
    [∀ Yc : Dd, HasSheafify (Ktop.over Yc) AddCommGrpCat.{u + 1}]
    [Limits.HasPullbacks C]
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf S)
      ((modulePullback R S φ).obj M) := by
  obtain ⟨q, hqLF, hqFin⟩ :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType M).1 hM
  obtain ⟨q', hq'LF, hq'fin⟩ := modulePullbackPreservesFiniteLocalGenerators R S φ q hqLF
    (fun i => by haveI := hqFin.isFiniteType i; infer_instance)
  haveI : q'.IsLocallyFreeData := hq'LF
  haveI : q'.IsFiniteType := ⟨fun i => ⟨hq'fin i⟩⟩
  exact ⟨q'.isLocallyFree, q'.isFinitePresentation⟩

end HodgeAtoms.Stack
