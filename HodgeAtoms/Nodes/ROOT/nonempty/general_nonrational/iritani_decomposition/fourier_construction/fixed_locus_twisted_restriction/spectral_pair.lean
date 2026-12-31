module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_dual
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_unit

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- If the two actions are transpose under a given pairing, the image
of a weight projector on the other side is its dual, at the same scalar. -/
theorem bigJFixed_spectral_pair {M : StackInGroupoids.{0}} {X A B : D[M]}
    (σ : SheafOfModules.unit (ringCatSheaf Ret[M]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[M]))
    (d : A ⟶ A) (u : B ⟶ B) (θ : B ≅ complexDual A)
    (hu : u ≫ θ.hom = θ.hom ≫ complexDualMap d)
    (P : Retract X A) (h : bigJFixed_spectral_retract (d - derivedUnitAction (Z := M) σ A) P) :
    ∃ R : Retract (complexDual X) B,
      R.i = complexDualMap P.r ≫ θ.inv ∧ R.r = θ.hom ≫ complexDualMap P.i ∧
      bigJFixed_spectral_retract (u - derivedUnitAction (Z := M) σ B) R := by
  obtain ⟨Q,hi,hr,hQ⟩ := bigJFixed_spectral_dual _ _ P h
  have hσ : complexDualMap (derivedUnitAction (Z := M) σ A) =
      derivedUnitAction (Z := M) σ (complexDual A) := by
    let _ := derivedSheafMonoidalClosedData Ret[M]
    rw [derivedUnitAction_def,derivedUnitAction_def]
    exact bigJFixed_dual_unit _ A (𝟙_ D[M])
  rw [hσ] at hQ
  have hR := bigJFixed_spectral_transport Q θ _ hQ
  have ht := derivedUnitAction_naturality (Z := M) (σ := σ) θ.hom
  rw [Preadditive.sub_comp,Preadditive.comp_sub,← Category.assoc,← hu,Category.assoc,
    Iso.hom_inv_id,Category.comp_id,← Category.assoc,← ht,Category.assoc,
    Iso.hom_inv_id,Category.comp_id] at hR
  exact ⟨Q.trans θ.symm.retract,congrArg (· ≫ θ.inv) hi,congrArg (θ.hom ≫ ·) hr,hR⟩

end HodgeAtoms.Stack
