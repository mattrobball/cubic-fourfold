module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_characters
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_twist
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack TauCeti.AlgebraicGeometry
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "PB" => stackFiniteLocallyFree_pullback

/-- Two commuting projection squares transport a comparison of lines
on the common cover to the corresponding quotient. -/
theorem bigJFixed_cap_line_square {D Q U V X Y : StackInGroupoids.{0}}
    (r : StackInGroupoids.Hom U D)
    (g : StackInGroupoids.Hom D X) (inc : StackInGroupoids.Hom D Q)
    (p : StackInGroupoids.Hom U V) (πQ : StackInGroupoids.Hom V Q)
    (f : StackInGroupoids.Hom U Y) (π : StackInGroupoids.Hom Y X)
    (sq : @Iso _ Pseudofunctor.StrongTrans.homCategory (r.vcomp inc) (p.vcomp πQ))
    (sf : @Iso _ Pseudofunctor.StrongTrans.homCategory (r.vcomp g) (f.vcomp π))
    (B : StackFiniteLocallyFreeModule Q) (M : StackFiniteLocallyFreeModule Y)
    (E : StackFiniteLocallyFreeModule X)
    (v : M.carrier ≅ (PB π E).carrier)
    (w : (PB g E).carrier ≅ (PB inc B).carrier) :
    Nonempty ((PB f M).carrier ≅ (PB p (PB πQ B)).carrier) := by
  have lift {A C : StackInGroupoids.{0}} (j : StackInGroupoids.Hom A C)
      {L N : StackFiniteLocallyFreeModule C} (v : L.carrier ≅ N.carrier) :
      (PB j L).carrier ≅ (PB j N).carrier := by
    apply (SheafOfModules.forget _).preimageIso
    change (PB j L).carrier.val ≅ (PB j N).carrier.val
    rw [stackFiniteLocallyFree_pullback_carrier_val, stackFiniteLocallyFree_pullback_carrier_val]
    exact (PresheafOfModules.pushforward₀ _ _).mapIso ((SheafOfModules.forget _).mapIso v)
  exact ⟨lift f v ≪≫ (pullback_two_carrier_iso r g f π sf E).some.symm ≪≫
    lift r w ≪≫ (pullback_two_carrier_iso r inc p πQ sq B).some⟩
end HodgeAtoms
