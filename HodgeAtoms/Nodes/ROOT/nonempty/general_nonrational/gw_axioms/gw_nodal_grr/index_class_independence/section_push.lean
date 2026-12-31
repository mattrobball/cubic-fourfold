module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Bicategory.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

universe u

/-- From the node gluing data `a : ν ∘ π ≅ π'`, `b : σ' ∘ π' ≅ id` and `θ : σ' ∘ ν ≅ σ`,
the 2-morphism `σ ∘ π` is isomorphic to the identity: whisker `θ⁻¹` on the right by `π`,
reassociate `(σ' ∘ ν) ∘ π ≅ σ' ∘ (ν ∘ π)`, whisker `a` on the left by `σ'`, then apply `b`. -/
def sectionCellOfGluing {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    {C' : StackOver ℂₛ} (π' : StackOver.Hom C' M)
    (ν : StackInGroupoids.Hom C'.X C.X)
    (σ : StackInGroupoids.Hom M.X C.X)
    (σ' : StackInGroupoids.Hom M.X C'.X)
    (a : Cell(C'.X, M.X; ν.vcomp π.left, π'.left))
    (b : Cell(M.X, M.X; σ'.vcomp π'.left, Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor))
    (θ : Cell(M.X, C.X; σ'.vcomp ν, σ)) :
    Cell(M.X, M.X; σ.vcomp π.left, Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) := by
  let πl : C.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := π.left
  let π'l : C'.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := π'.left
  let nl : C'.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor := ν
  let sl : M.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor := σ
  let s'l : M.X.toSchPseudofunctor ⟶ C'.X.toSchPseudofunctor := σ'
  have e1 : Cell(M.X, M.X; σ.vcomp π.left, (σ'.vcomp ν).vcomp π.left) :=
    (Bicategory.whiskerRightIso θ πl).symm
  have e2 : Cell(M.X, M.X; (σ'.vcomp ν).vcomp π.left, σ'.vcomp (ν.vcomp π.left)) :=
    eqToIso (strongTrans_vcomp_assoc s'l nl πl)
  have e3 : Cell(M.X, M.X; σ'.vcomp (ν.vcomp π.left), σ'.vcomp π'.left) :=
    Bicategory.whiskerLeftIso s'l a
  exact e1.trans (e2.trans (e3.trans b))

/-- Under the node gluing data `a : ν ∘ π ≅ π'` with `ν` finite, the pushforward functors
along the étale sites satisfy `ν_* ∘ π ≅ (π')_*`: compose the direct-image comparison for
the composite `π ≫ ν` with the 2-isomorphism `a`, via the composition and two-morphism
direct-image comparison isomorphisms. -/
theorem nonempty_push_comp_push_eq_push {C M C' : StackOver ℂₛ}
    (π : StackOver.Hom C M) (π' : StackOver.Hom C' M)
    (ν : StackInGroupoids.Hom C'.X C.X)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) (hC' : IsDeligneMumford C'.X)
    (a : Cell(C'.X, M.X; ν.vcomp π.left, π'.left)) :
    Nonempty ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism ν hC hC') ⋙
        Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)) ≅
      Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π'.left hM hC')) :=
  ⟨(moduleDirectImageCompIso (inducedEtaleRingedToposMorphism π.left hM hC)
      (inducedEtaleRingedToposMorphism ν hC hC')).trans
    ((moduleDirectImageTwoIso (etaleRingedToposCompositionIso π.left ν hM hC hC')).trans
      ((moduleDirectImageTwoIso (etaleRingedToposTwoCellIso hM hC' a)).symm))⟩

/-- In the node gluing situation, the pushforward functors along the étale sites satisfy
`σ_* ∘ π ≅ 𝟭`: compose the direct-image comparison for the composite `π ≫ σ` with the
2-isomorphism `σ ∘ π ≅ id` from `sectionCellOfGluing`, then use the identity comparison. -/
theorem nonempty_push_comp_eq_id {C M : StackOver ℂₛ}
    (π : StackOver.Hom C M) (σ : StackInGroupoids.Hom M.X C.X)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (cell : Cell(M.X, M.X; σ.vcomp π.left, Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor)) :
    Nonempty ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism σ hC hM) ⋙
        Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)) ≅
      𝟭 (ModEt[M.X])) :=
  ⟨(moduleDirectImageCompIso (inducedEtaleRingedToposMorphism π.left hM hC)
      (inducedEtaleRingedToposMorphism σ hC hM)).trans
    ((moduleDirectImageTwoIso (etaleRingedToposCompositionIso π.left σ hM hC hM)).trans
      ((moduleDirectImageTwoIso (etaleRingedToposTwoCellIso hM hM cell)).symm.trans
        ((moduleDirectImageTwoIso (etaleRingedToposIdentityIso M.X hM)).symm.trans
          (moduleDirectImageIdIso (structureSheafCommRing M.X.toSchPseudofunctor)))))⟩

end HodgeAtoms.Stack
