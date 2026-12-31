module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_transport

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_weight

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- On a nonzero weight, transport the central summand through the
isomorphism of sections, transpose it via the actual obstruction pairing
and identify it with the prescribed absolute summand. -/
theorem bigJFixed_nocut_hit {M : StackInGroupoids.{0}} {X Y V A B U : D[M]}
    (σ : SheafOfModules.unit (ringCatSheaf Ret[M]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[M]))
    (u : V ⟶ V) (x : A ⟶ A) (d : B ⟶ B)
    (θ : V ≅ complexDual A) (hu : u ≫ θ.hom = θ.hom ≫ complexDualMap x)
    (i : A ≅ B) (hi : x ≫ i.hom = i.hom ≫ d)
    (P : Retract U B) (hp : bigJFixed_spectral_retract (d - derivedUnitAction (Z := M) σ B) P)
    (L : Retract Y V) (hl : bigJFixed_spectral_retract (u - derivedUnitAction (Z := M) σ V) L)
    (f : X ⟶ Y) (hf : IsIso f) :
    Nonempty (X ≅ complexDual U) := by
  have h := bigJFixed_spectral_transport P i _ hp
  have eq : i.hom ≫ (d - derivedUnitAction (Z := M) σ B) ≫ i.inv =
      x - derivedUnitAction (Z := M) σ A := by
    rw [← Category.assoc,Preadditive.comp_sub,← hi,← derivedUnitAction_naturality i.hom,
      Preadditive.sub_comp,Category.assoc,Category.assoc,i.hom_inv_id,Category.comp_id,Category.comp_id]
  rw [eq] at h
  obtain ⟨R,_,_,hr⟩ := bigJFixed_spectral_pair σ x u θ hu _ h
  obtain ⟨j,_⟩ := bigJFixed_spectral_iso hl hr (Iso.refl _) (by simp)
  exact ⟨asIso f ≪≫ j⟩

end HodgeAtoms.Stack
