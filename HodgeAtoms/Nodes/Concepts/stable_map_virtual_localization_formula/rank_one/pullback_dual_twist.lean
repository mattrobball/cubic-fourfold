module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.projection_natural
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_sum_dual
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.dual_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.dual_tensor_carrier

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

variable {k : Type} [Field k]
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Act" X:max => trivialCoherentAction (yonedaGrp.obj G) (X).val
local notation "lineOf" χ:max => torusCharacterLine
  (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm
  (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) χ)

/-- Dualization reverses the character and pullback restricts the coefficient bundle. -/
theorem pullback_dual_weight_twist
    (F L : FppfSliceStack (Spec (CommRingCat.of k)))
    (hD : IsDeligneMumford (OnBase L).X) (hS : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase L))
    (f : (Act F).action ⟶ (Act L).action)
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F (Act F) (𝟙 _) d)
    {u : _} (hu : IsTorsorQuotientCoconeEvaluation (𝟙 G) L L (Act L) (𝟙 _) u)
    (B : StackFiniteLocallyFreeModule (OnBase L).X) (χ : Fin 1 →₀ ℤ) :
    let j := (stackActionQuotientMap G F L (Act F) (Act L) f).left
    let b := (coherentActionUnderlyingMap G F (Act F) L (Act L) f).left
    let p := (trivialActionQuotientProjection G L u hu).left
    let a := (trivialActionQuotientProjection G F d hd).left
    let q := (stackActionQuotientForget G L (Act L)).left
    let v := (stackActionQuotientForget G F (Act F)).left
    Nonempty ((stackFiniteLocallyFree_pullback j (stackFiniteLocallyFree_dual
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p B)
        (stackFiniteLocallyFree_pullback q (lineOf χ))))).carrier ≅
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback a
        (stackFiniteLocallyFree_pullback b (stackFiniteLocallyFree_dual B)))
        (stackFiniteLocallyFree_pullback v (lineOf (-χ)))).carrier) := by
  intro j b p a q v
  refine (stackActionQuotient_unit_isTwoCartesian G L (Act L)).elim fun _ ht => ?_
  refine ht.elim fun t ht => ?_
  have hχ : -(Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1)) χ) =
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1)) (-χ) := by
    have h := Finsupp.embDomain_add (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1)) (-χ) χ
    rw [neg_add_cancel, Finsupp.embDomain_zero] at h
    exact (eq_neg_of_add_eq_zero_left h.symm).symm
  have ed := torusCharacterLine_dual_carrierIso k t ht.2
    (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1)) χ)
  rw [hχ] at ed
  let e₁ := stackFiniteLocallyFree_pullbackCarrierIso j
    (stackFiniteLocallyFree_dual_tensor_pullback_carrierIso p q B (lineOf χ)).some
  let e₂ := (stackFiniteLocallyFree_pullback_tensor_carrierIso j
    (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual B))
    (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_dual (lineOf χ)))).some
  let e₃ := (stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso j q v
    (stackActionQuotientMap_forget_iso G F L (Act F) (Act L) f).some
    (stackFiniteLocallyFree_dual (lineOf χ))).some
  exact ⟨e₁ ≪≫ e₂ ≪≫ (stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso
    (trivialActionQuotientProjection_pullback_natural F L hD hS f hd hu
      (stackFiniteLocallyFree_dual B))
    ⟨e₃ ≪≫ stackFiniteLocallyFree_pullbackCarrierIso v ed.some⟩).some⟩

end HodgeAtoms
