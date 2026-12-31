module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_recovery

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le

public noncomputable section

namespace HodgeAtoms
open HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

set_option backward.isDefEq.respectTransparency false

/-- The smooth differential written with the stack-map cell of the universal family. -/
abbrev bigJFixed_target_differential
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    {U C : StackInGroupoids.{0}} (hU : IsDeligneMumford U) (hC : IsAlgebraicStack C)
    (ρ : StackInGroupoids.Hom U C) (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (a' : SmoothAtlas C.toSchPseudofunctor) (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (F.vcomp (schemeStackMap y)) (ρ.vcomp h)) :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
    (DerivedCategory.singleFunctor (Modules U) 0).obj
      (dmModulePullbackObj (SDM Y) hU F Ω) ⟶
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a').cotangentObject hU hC :=
  (smoothTargetRelativeDifferential y (SDM Y) (SDM S) aS hU hC ρ hρ a' h F e).val


private theorem bigJFixed_transport_kernel
    {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {A N : D} {E R K : C} (c : L.obj K ⟶ N) [IsIso c] (d : A ⟶ N)
    (e : R ≅ E) {φ : E ⟶ K} {ψ : R ⟶ K} (he : e.hom ≫ φ = ψ)
    (k : A ⟶ L.obj E) (hk : k ≫ L.map φ = d ≫ inv c) :
    ∃ u : A ⟶ L.obj R, IsIso c ∧ u ≫ L.map ψ ≫ c = d := by
  refine ⟨k ≫ L.map e.inv, inferInstance, ?_⟩
  rw [← he, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, hk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

set_option cleanup.letToHave false in
/-- Recover the universal differential through the supplied relative resolution. -/
theorem bigJFixed_relative_kernel
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (T : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)) :
    let π : StackInGroupoids.Hom (twoFibreProductStack p q) (stableMapDMRealization Y n β).X :=
      TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : StackInGroupoids.Hom (twoFibreProductStack p q) C := TauCeti.Stack.twoFiberProduct.snd p q
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) T.hM T.hB T.a
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) T.hU T.hC T.a'
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap Y.structureMap) (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1
    let A := (DerivedCategory.singleFunctor (Modules (twoFibreProductStack p q)) 0).obj
      (dmModulePullbackObj (SDM Y.scheme) T.hU T.F Ω)
    let L := dmStackDerivedPullback π T.hM T.hU
    let c := (RelativeDmCotangentDescent T.hM T.hU T.hB T.hC p ρ π q
      (twoFibreProductComm p q) I I').val
    let d := bigJFixed_target_differential Y.structureMap
      T.aS T.hU T.hC (TauCeti.Stack.twoFiberProduct.snd p q) T.hρ T.a' T.h T.F T.eF
    ∃ (e : T.pot.presentation = I) (k : A ⟶ L.obj (DerivedCategory.Q.obj T.pot.resolution)),
      IsIso c ∧ k ≫ L.map (T.pot.morphism ≫
        eqToHom (congrArg (fun P => P.cotangentObject T.hM T.hB) e)) ≫ c = d := by
  intro π ρ I I' Ω A L c d
  obtain ⟨hFull, _, _, _, _, data⟩ := T.valid
  have data := (stableMapObstructionComplexWith_iff Y.structureMap p q π ρ
    (twoFibreProductComm p q) T.hM T.hU T.hB T.hC T.hρ T.h T.F T.eF T.system T.hc
    (fun condition => condition T.a T.a' T.aS) _).mp data
  obtain ⟨hDesc, _, _, hbc, hproj, hPres, eE, heE⟩ := data
  have : IsIso c := hbc
  let D := (T.system.descent π T.hU T.hM T.hc).data
  have hΩ := etaleNodalTargetDifferentials_isFiniteLocallyFree Y.structureMap (SDM Y.scheme) (SDM (Spec (.of ℂ)))
  have hTY := (smoothTargetTangentSingleAndFiniteLocallyFree Y.structureMap
    (SDM Y.scheme) (SDM (Spec (.of ℂ)))).2
  let pairY := (traceKernel_single_pairing (X := schemeStack Y.scheme) ((sheafDifferentialPair (inducedEtaleRingedToposMorphism
    (schemeStackMap Y.structureMap) (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1) hΩ hTY).choose
  have hdual := ((cotangentMorphismDescentOnSquare_iff Y.structureMap p q π ρ
    (twoFibreProductComm p q) T.hM T.hU T.hB T.hC (SDM Y.scheme) (SDM (Spec (.of ℂ))) T.hρ T.h T.F T.eF T.system T.hc).mp hDesc).1
  have hk := stableMapTraceKernel_recovery (pairY := pairY) Y n β p q T.hM T.hU (SDM Y.scheme)
    (SDM (Spec (.of ℂ))) T.h T.F hFull T.hc _ hΩ hTY T.system
    ((DerivedCategory.singleFunctor (Modules (twoFibreProductStack p q)) (-1)).obj D.line)
    (@NodalTraceData.trace _ _ π T.hU T.hM T.tr D) hdual
    (I'.cotangentObject T.hU T.hC) (I.cotangentObject T.hM T.hB)
    d c
    (relativeDmCotangent_isLE I T.hM T.hB) (relativeDmCotangent_cohomology_isQuasicoherent I T.hM T.hB) hproj
  obtain ⟨k, _, hk', _⟩ := hk
  exact ⟨hPres, bigJFixed_transport_kernel L c d eE heE k hk'⟩

end HodgeAtoms
