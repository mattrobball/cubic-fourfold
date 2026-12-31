module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cap_iso
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart.scheme_class
import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.normal_scheme_stack_first_chern_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible

/-! # The first Chern operation on the stack of a scheme -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Move a class on the stack of a scheme, given by a first Chern cap, along an equality of degrees. -/
private theorem lTensor_reindex_cyclesChernCap {K : Type u} [Field K] (Z : Scheme.{u})
    [IsLocallyNoetherian Z] [Z.Over (Spec (.of K))] [LocallyOfFiniteType (Z ↘ Spec (.of K))]
    (N : Z.Modules) [SheafOfModules.isInvertible Z N] {a b : ℤ} (h : a = b)
    (β : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z (a + 1))
    (β' : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z (b + 1)) (hβ : β.1 = β'.1)
    (x : rationalChowGroup (schemeStack Z) a)
    (hx : LinearMap.lTensor ℚ
      (exists_addEquiv_chowGroup_schemeStack K Z a).choose.toAddMonoidHom.toIntLinearMap x =
        (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.cyclesChernCap K N β) :
    LinearMap.lTensor ℚ
      (exists_addEquiv_chowGroup_schemeStack K Z b).choose.toAddMonoidHom.toIntLinearMap
        (rationalChowReindex h x) = (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.cyclesChernCap K N β' := by
  subst h
  obtain rfl := Subtype.ext hβ
  exact hx

/-- On the stack of a scheme `Z` the first Chern operation of a rank-one module `B` is the cap product
with the first Chern class of the invertible module `B` gives on `Z`. -/
theorem firstChernChowOperation_schemeStack {K : Type u} [Field K] (Z : Over (Spec (.of K)))
    [IsLocallyNoetherian Z.left] [hZft : LocallyOfFiniteType Z.hom]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B : StackFiniteLocallyFreeModule
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (hB : ∀ (x : (StackOver.ofAlgSpace
        (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = 1)
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.ofAlgSpace
      (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale B)]
    (N : Z.left.Modules) [hN : SheafOfModules.isInvertible Z.left N]
    (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ N) (n : ℤ) :
    letI : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
    ∀ (β : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left (n + 1))
      (x : rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X (n + 1))
      (_ : LinearMap.lTensor ℚ
        (exists_addEquiv_chowGroup_schemeStack K Z.left (n + 1)).choose.toAddMonoidHom.toIntLinearMap
          x = (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass β),
      LinearMap.lTensor ℚ
        (exists_addEquiv_chowGroup_schemeStack K Z.left n).choose.toAddMonoidHom.toIntLinearMap
          (rationalChowReindex (by omega : n + 1 - 1 = n)
            (firstChernChowOperation (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ
              (stackFiniteLocallyFree_toEtale B) (n + 1) x)) =
        (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.cyclesChernCap K N β := by
  letI : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  letI : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
  intro β x hx
  let X := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))
  let γ := (exists_addEquiv_cyclesOfDimension_schemeStack Z.left (n + 1)).choose.symm β
  let α := (rationalCycleBasisComparison X hZ (n + 1)).choose.symm ((1 : ℚ) ⊗ₜ[ℤ] γ)
  have hxα : x = (rationalChowQuotientComparison X hZ (n + 1)).exists.choose
      (Submodule.Quotient.mk α) := by
    apply ((exists_addEquiv_chowGroup_schemeStack K Z.left (n + 1)).choose.toIntLinearEquiv.lTensor
      ℚ).injective
    exact hx.trans (schemeStack_chowClass_mk Z (n + 1) hZ β).symm
  have hdeg : n + 1 - 1 + 1 = n + 1 := by omega
  let β₀ : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left (n + 1 - 1 + 1) :=
    ⟨β.1, by rw [hdeg]; exact β.2⟩
  have hγ : ∀ y : Z.left, (β₀ : AlgebraicGeometry.AlgebraicCycle Z.left ℤ) y =
      γ.1
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) y) := fun y => by
    refine Eq.trans ?_ ((exists_addEquiv_cyclesOfDimension_schemeStack Z.left (n + 1)).choose_spec γ y)
    exact congrArg (fun c : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left (n + 1) =>
      (c : AlgebraicGeometry.AlgebraicCycle Z.left ℤ) y) (AddEquiv.apply_symm_apply _ β).symm
  have hF := stackFiniteLocallyFree_toEtale_hasRank hZ.1 B 1 hB
  have key := normalSchemeStack_firstChernComparison_testModule Z hZ
    (stackFiniteLocallyFree_toEtale B) hF (n + 1) β₀ γ hγ α (LinearEquiv.apply_symm_apply _ _)
  let pt : X.X.toSchPseudofunctor.CoGrothendieck := ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩
  have hpt : projectiveBundlePoint pt =
      Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor := by
    apply strongTrans_eq_of_pt
    intro _ _
    rfl
  let mZ := projectiveBundleTestModule hZ.1 (stackFiniteLocallyFree_toEtale B) hF
    (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor)
  let e₀ : mZ.obj ≅ N :=
    (ObjectProperty.ι _).mapIso
      (eqToIso (congrArg (projectiveBundleTestModule hZ.1 (stackFiniteLocallyFree_toEtale B) hF)
        hpt.symm) ≪≫ stackProjectiveBundle_testModuleIsoPullbackCompatible X hZ.1 B hB pt) ≪≫ e
  have hm : SheafOfModules.isInvertible Z.left mZ.obj :=
    (SheafOfModules.isInvertible Z.left).prop_of_iso e₀.symm hN
  refine lTensor_reindex_cyclesChernCap Z.left N _ β₀ β rfl _ ?_
  rw [hxα, firstChernChowOperation_mk]
  refine Eq.trans ?_ (key.trans (congrArg (fun c => (1 : ℚ) ⊗ₜ[ℤ] c)
    (HodgeAtoms.Chow.cyclesChernCap_congr K mZ.obj N e₀ β₀)))
  exact (congrFun (LinearMap.baseChange_eq_lTensor (A := ℚ) _) _).symm

end HodgeAtoms.Stack
