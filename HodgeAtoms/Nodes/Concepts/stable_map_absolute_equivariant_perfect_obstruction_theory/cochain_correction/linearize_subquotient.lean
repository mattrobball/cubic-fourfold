module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.unit_laws
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.face_maps
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.exact
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.unit_law.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.dense_subsite_qc
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := G) toBase))

/-- Any kernel of an equivariant morphism of linearized modules inherits a linearization
for which the kernel inclusion is equivariant. -/
theorem exists_linearization_of_isKernel
    {M N K : DifferentialStackModules X}
    (linM : DmStackModuleLinearization S G hX a hG hT M)
    (linN : DmStackModuleLinearization S G hX a hG hT N)
    (φ : M ⟶ N)
    (hφ : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map φ ≫
        linN.lin.hom =
      linM.lin.hom ≫ (dmModulePullback a.smul hX hG).map φ)
    (ι : K ⟶ M) (w : ι ≫ φ = 0) (hK : IsLimit (KernelFork.ofι ι w)) :
    ∃ linK : DmStackModuleLinearization S G hX a hG hT K,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map ι ≫
        linM.lin.hom =
      linK.lin.hom ≫ (dmModulePullback a.smul hX hG).map ι := by
  let Pmod := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
  let Amod := dmModulePullback a.smul hX hG
  haveI : PreservesFiniteLimits Pmod := (actionPullback_exact hX a hG hT).1.1
  haveI : PreservesFiniteLimits Amod := (actionPullback_exact hX a hG hT).2.1.1
  haveI : Pmod.Additive :=
    dmModulePullback_additive (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
  haveI : Amod.Additive := dmModulePullback_additive a.smul hX hG
  haveI : Mono ι := mono_of_isLimit_fork hK
  haveI : Mono (Pmod.map ι) := inferInstance
  haveI : Mono (Amod.map ι) := inferInstance
  have hKP : IsLimit (KernelFork.ofι (Pmod.map ι) (by rw [← Functor.map_comp, w, Functor.map_zero])) :=
    KernelFork.mapIsLimit _ hK Pmod
  have hKA : IsLimit (KernelFork.ofι (Amod.map ι) (by rw [← Functor.map_comp, w, Functor.map_zero])) :=
    KernelFork.mapIsLimit _ hK Amod
  have hhom_w : (Pmod.map ι ≫ linM.lin.hom) ≫ Amod.map φ = 0 := by
    rw [Category.assoc, ← hφ, ← Functor.map_comp_assoc, w, Functor.map_zero, zero_comp]
  have hinv_w : (Amod.map ι ≫ linM.lin.inv) ≫ Pmod.map φ = 0 := by
    have hφinv : Amod.map φ ≫ linN.lin.inv = linM.lin.inv ≫ Pmod.map φ := by
      rw [Iso.comp_inv_eq, Category.assoc, hφ, Iso.inv_hom_id_assoc]
    rw [Category.assoc, ← hφinv, ← Functor.map_comp_assoc, w, Functor.map_zero, zero_comp]
  let f : Pmod.obj K ⟶ Amod.obj K := (KernelFork.IsLimit.lift' hKA (Pmod.map ι ≫ linM.lin.hom) hhom_w).1
  let g : Amod.obj K ⟶ Pmod.obj K := (KernelFork.IsLimit.lift' hKP (Amod.map ι ≫ linM.lin.inv) hinv_w).1
  have hf : f ≫ Amod.map ι = Pmod.map ι ≫ linM.lin.hom := (KernelFork.IsLimit.lift' hKA _ hhom_w).2
  have hg : g ≫ Pmod.map ι = Amod.map ι ≫ linM.lin.inv := (KernelFork.IsLimit.lift' hKP _ hinv_w).2
  let e : Pmod.obj K ≅ Amod.obj K :=
    { hom := f
      inv := g
      hom_inv_id := by
        rw [← cancel_mono (Pmod.map ι), Category.assoc, hg, reassoc_of% hf,
          Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono (Amod.map ι), Category.assoc, hf, reassoc_of% hg,
          Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  refine ⟨⟨e, twoTermUnitLaw_of_mono hX a hG ι linM.lin linM.unit e hf.symm,
    twoTermCocycleLaw_of_mono hX a hG hT ι linM.lin linM.cocycle e hf.symm⟩, hf.symm⟩

/-- Any cokernel of an equivariant morphism of linearized modules inherits a linearization
for which the cokernel projection is equivariant. -/
theorem exists_linearization_of_isCokernel
    {M N Q : DifferentialStackModules X}
    (linM : DmStackModuleLinearization S G hX a hG hT M)
    (linN : DmStackModuleLinearization S G hX a hG hT N)
    (φ : M ⟶ N)
    (hφ : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map φ ≫
        linN.lin.hom =
      linM.lin.hom ≫ (dmModulePullback a.smul hX hG).map φ)
    (π : N ⟶ Q) (w : φ ≫ π = 0) (hQ : IsColimit (CokernelCofork.ofπ π w)) :
    ∃ linQ : DmStackModuleLinearization S G hX a hG hT Q,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map π ≫
        linQ.lin.hom =
      linN.lin.hom ≫ (dmModulePullback a.smul hX hG).map π := by
  let Pmod := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
  let Amod := dmModulePullback a.smul hX hG
  haveI : PreservesFiniteColimits Pmod := (actionPullback_exact hX a hG hT).1.2
  haveI : PreservesFiniteColimits Amod := (actionPullback_exact hX a hG hT).2.1.2
  haveI : Pmod.Additive :=
    dmModulePullback_additive (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
  haveI : Amod.Additive := dmModulePullback_additive a.smul hX hG
  haveI : Epi π := epi_of_isColimit_cofork hQ
  haveI : Epi (Pmod.map π) := inferInstance
  haveI : Epi (Amod.map π) := inferInstance
  have hQP : IsColimit (CokernelCofork.ofπ (Pmod.map π) (by rw [← Functor.map_comp, w, Functor.map_zero])) :=
    CokernelCofork.mapIsColimit _ hQ Pmod
  have hQA : IsColimit (CokernelCofork.ofπ (Amod.map π) (by rw [← Functor.map_comp, w, Functor.map_zero])) :=
    CokernelCofork.mapIsColimit _ hQ Amod
  have hhom_w : Pmod.map φ ≫ (linN.lin.hom ≫ Amod.map π) = 0 := by
    rw [reassoc_of% hφ, ← Functor.map_comp, w, Functor.map_zero, comp_zero]
  have hinv_w : Amod.map φ ≫ (linN.lin.inv ≫ Pmod.map π) = 0 := by
    have hφinv : Amod.map φ ≫ linN.lin.inv = linM.lin.inv ≫ Pmod.map φ := by
      rw [Iso.comp_inv_eq, Category.assoc, hφ, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hφinv, ← Functor.map_comp, w, Functor.map_zero, comp_zero]
  let f : Pmod.obj Q ⟶ Amod.obj Q := (CokernelCofork.IsColimit.desc' hQP (linN.lin.hom ≫ Amod.map π) hhom_w).1
  let g : Amod.obj Q ⟶ Pmod.obj Q := (CokernelCofork.IsColimit.desc' hQA (linN.lin.inv ≫ Pmod.map π) hinv_w).1
  have hf : Pmod.map π ≫ f = linN.lin.hom ≫ Amod.map π := (CokernelCofork.IsColimit.desc' hQP _ hhom_w).2
  have hg : Amod.map π ≫ g = linN.lin.inv ≫ Pmod.map π := (CokernelCofork.IsColimit.desc' hQA _ hinv_w).2
  let e : Pmod.obj Q ≅ Amod.obj Q :=
    { hom := f
      inv := g
      hom_inv_id := by
        rw [← cancel_epi (Pmod.map π), reassoc_of% hf, hg, Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (Amod.map π), reassoc_of% hg, hf, Iso.inv_hom_id_assoc, Category.comp_id] }
  refine ⟨⟨e, twoTermUnitLaw_of_epi hX a hG π linN.lin linN.unit e hf,
    twoTermCocycleLaw_of_epi hX a hG hT π linN.lin linN.cocycle e hf⟩, hf⟩

/-- Any zero sheaf of modules carries a linearization. -/
theorem exists_linearization_of_isZero
    {Z : DifferentialStackModules X} (hZ : IsZero Z) :
    Nonempty (DmStackModuleLinearization S G hX a hG hT Z) := by
  let Pmod := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
  let Amod := dmModulePullback a.smul hX hG
  haveI : PreservesFiniteLimits Pmod := (actionPullback_exact hX a hG hT).1.1
  haveI : PreservesFiniteLimits Amod := (actionPullback_exact hX a hG hT).2.1.1
  haveI : Pmod.Additive :=
    dmModulePullback_additive (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
  haveI : Amod.Additive := dmModulePullback_additive a.smul hX hG
  have hZP : IsZero (Pmod.obj Z) := Pmod.map_isZero hZ
  have hZA : IsZero (Amod.obj Z) := Amod.map_isZero hZ
  let e : Pmod.obj Z ≅ Amod.obj Z := IsZero.iso hZP hZA
  exact ⟨⟨e, twoTermUnitLaw_of_isZero S G hX a hG hZ e,
    twoTermCocycleLaw_of_isZero S G hX a hG hT hZ e⟩⟩

/-- Transport a linearization along an isomorphism of sheaves of modules. -/
theorem exists_linearization_of_iso
    {M N : DifferentialStackModules X}
    (linM : DmStackModuleLinearization S G hX a hG hT M) (e : M ≅ N) :
    ∃ linN : DmStackModuleLinearization S G hX a hG hT N,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map e.hom ≫
        linN.lin.hom =
      linM.lin.hom ≫ (dmModulePullback a.smul hX hG).map e.hom := by
  let Pmod := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
  let Amod := dmModulePullback a.smul hX hG
  let linN : Pmod.obj N ≅ Amod.obj N := (Pmod.mapIso e).symm ≪≫ linM.lin ≪≫ Amod.mapIso e
  have hcomm : Pmod.map e.hom ≫ linN.hom = linM.lin.hom ≫ Amod.map e.hom := by
    simp [linN]
  exact ⟨⟨linN, twoTermUnitLaw_of_epi hX a hG e.hom linM.lin linM.unit linN hcomm,
    twoTermCocycleLaw_of_epi hX a hG hT e.hom linM.lin linM.cocycle linN hcomm⟩, hcomm⟩

include hX in
/-- A kernel of a morphism between quasi-coherent sheaves of modules on a DM stack is quasi-coherent. -/
theorem isQuasicoherent_of_isKernel
    {M N K : DifferentialStackModules X}
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M)
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) N)
    (φ : M ⟶ N) (ι : K ⟶ M) (w : ι ≫ φ = 0) (hK : IsLimit (KernelFork.ofι ι w)) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) K := by
  haveI := (Stack.qcoherentModules_weakSerre X hX).1
  let e := (Stack.structureSheafComparison X).symm
  let F := SheafOfModules.restrictScalars e.hom
  haveI : F.IsEquivalence := Stacks.SheafOfModules.RestrictScalars.isEquivalence e.hom
  haveI : F.PreservesZeroMorphisms := ⟨by intro A B; ext; rfl⟩
  apply isQuasicoherent_of_restrictScalars_iso e K
  exact (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)).prop_of_isLimit_kernelFork
    (KernelFork.mapIsLimit _ hK F)
    (Stack.isQuasicoherent_restrictScalars_of_iso e hM)
    (Stack.isQuasicoherent_restrictScalars_of_iso e hN)

include hX in
/-- A cokernel of a morphism between quasi-coherent sheaves of modules on a DM stack is quasi-coherent. -/
theorem isQuasicoherent_of_isCokernel
    {M N Q : DifferentialStackModules X}
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M)
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) N)
    (φ : M ⟶ N) (π : N ⟶ Q) (w : φ ≫ π = 0) (hQ : IsColimit (CokernelCofork.ofπ π w)) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Q := by
  haveI := (Stack.qcoherentModules_weakSerre X hX).2.1
  let e := (Stack.structureSheafComparison X).symm
  let F := SheafOfModules.restrictScalars e.hom
  haveI : F.IsEquivalence := Stacks.SheafOfModules.RestrictScalars.isEquivalence e.hom
  haveI : F.PreservesZeroMorphisms := ⟨by intro A B; ext; rfl⟩
  apply isQuasicoherent_of_restrictScalars_iso e Q
  exact (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)).prop_of_isColimit_cokernelCofork
    (CokernelCofork.mapIsColimit _ hQ F)
    (Stack.isQuasicoherent_restrictScalars_of_iso e hM)
    (Stack.isQuasicoherent_restrictScalars_of_iso e hN)

include hX in
/-- Any zero sheaf of modules on a DM stack is quasi-coherent (given any quasi-coherent object). -/
theorem isQuasicoherent_of_isZero
    {M Z : DifferentialStackModules X}
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M)
    (hZ : IsZero Z) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z := by
  refine isQuasicoherent_of_isKernel hX hM hM (𝟙 M) (0 : Z ⟶ M) (by simp) ?_
  exact KernelFork.IsLimit.ofι _ _ (fun {W} f hf => by
    have : f = 0 := by simpa using hf
    exact 0) (fun {W} f hf => by simpa using hf.symm) (fun {W} f hf m _ => hZ.eq_of_tgt _ _)

include hX in
/-- Quasi-coherence transfers along an isomorphism of sheaves of modules on a DM stack. -/
theorem isQuasicoherent_of_iso
    {M N : DifferentialStackModules X}
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M)
    (e : M ≅ N) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) N := by
  refine isQuasicoherent_of_isKernel hX hM hM (0 : M ⟶ M) e.inv (by simp) ?_
  exact KernelFork.IsLimit.ofι _ _ (fun {W} f _ => f ≫ e.hom) (fun {W} f _ => by simp)
    (fun {W} f _ m hm => by
      have hm' : m ≫ e.inv = f := hm
      rw [← hm', Category.assoc, Iso.inv_hom_id, Category.comp_id])

include hX in
/-- Homology of a cochain complex of quasi-coherent sheaves of modules on a DM stack is quasi-coherent. -/
theorem isQuasicoherent_homology
    (J : CochainComplex (DifferentialStackModules X) ℤ)
    (hJ : ∀ n : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (J.X n))
    (n : ℤ) :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (J.homology n) := by
  have hcyc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (J.cycles n) :=
    isQuasicoherent_of_isKernel hX (hJ n) (hJ (n + 1)) (J.d n (n + 1)) (J.iCycles n)
      (J.iCycles_d n (n + 1)) (J.cyclesIsKernel n (n + 1) (by simp))
  exact isQuasicoherent_of_isCokernel hX (hJ (n - 1)) hcyc (J.toCycles (n - 1) n)
    (J.homologyπ n) (J.toCycles_comp_homologyπ (n - 1) n)
    (J.homologyIsCokernel (n - 1) n (by simp))
end HodgeAtoms
