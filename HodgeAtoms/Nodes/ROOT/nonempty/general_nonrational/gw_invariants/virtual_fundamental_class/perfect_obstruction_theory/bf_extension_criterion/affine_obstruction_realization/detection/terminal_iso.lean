module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etale_affine_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)

/-- On an affine scheme an isomorphism on the identity chart lifts to a unique
isomorphism of quasi-coherent modules, and evaluation detects equations out
of the source. -/
theorem affineObstruction_terminal_iso {U : Scheme.{u}} [IsAffine U]
    {M N : SheafOfModules.{u + 1} (O(U))}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) :
    let F := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison (schemeStack U)).inv ⋙
      SheafOfModules.evaluation (structureSheaf (schemeStack U).toSchPseudofunctor) (op (I(U)))
    (∀ Z, Function.Injective (F.map : (M ⟶ Z) → _)) ∧
      ∀ i : F.obj M ≅ F.obj N, ∃! e : M ≅ N, F.map e.hom = i.hom := by
  intro F
  let c := (structureSheafComparison (schemeStack U)).symm
  let G := SheafOfModules.restrictScalars.{u + 1} c.hom
  have : G.IsEquivalence := (sheafRestrictEquiv.{u + 1} c).isEquivalence_functor
  have bij : ∀ X Y : SheafOfModules.{u + 1} (O(U)), X.IsQuasicoherent → Function.Bijective (F.map : (X ⟶ Y) → _) := by
    intro X Y h
    have hb : Function.Bijective (G.map : (X ⟶ Y) → _) :=
      ⟨G.map_injective, fun f => ⟨G.preimage f, G.map_preimage f⟩⟩
    exact (HodgeAtoms.affineEtaleTerminal_evaluation_bijective U inferInstance
      (G.obj X) (G.obj Y) (isQuasicoherent_restrictScalars_of_iso c h)).comp hb
  refine ⟨fun Z => (bij M Z hM).1, fun i => ?_⟩
  obtain ⟨f, hf⟩ := (bij M N hM).2 i.hom
  obtain ⟨g, hg⟩ := (bij N M hN).2 i.inv
  have hfg : f ≫ g = 𝟙 M := (bij M M hM).1 (by rw [F.map_comp, hf, hg, i.hom_inv_id, F.map_id])
  have hgf : g ≫ f = 𝟙 N := (bij N N hN).1 (by rw [F.map_comp, hg, hf, i.inv_hom_id, F.map_id])
  exact ⟨⟨f, g, hfg, hgf⟩, hf, fun e he => Iso.ext ((bij M N hM).1 (he.trans hf.symm))⟩

end HodgeAtoms.Stack
