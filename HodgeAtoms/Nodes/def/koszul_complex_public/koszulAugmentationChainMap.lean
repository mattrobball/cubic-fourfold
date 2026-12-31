module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.KoszulComplex.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationDifferential
public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation.api


@[expose] public section

universe u v

open CategoryTheory

namespace HodgeAtoms

variable (A : Type u) [CommRing A]
variable (E : Type v) [AddCommGroup E] [Module A E]

-- Retired nodes (ledger RETIRE, user "No delete. Retire.", Nov 11 2026): kept unused; users use the Tau Ceti declarations.









/-- The quotient augmentation as a chain map to the complex concentrated in degree zero. -/
@[blueprint "def.koszul_complex.contract_left_degree.data_leaf1"]
noncomputable def koszulAugmentationChainMap (φ : Module.Dual A E) :
    TauCeti.koszulComplex φ ⟶
      (ChainComplex.single₀ (ModuleCat A)).obj
        (ModuleCat.of A (ULift (A ⧸ Ideal.span (Set.range φ)))) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom {
      toFun := fun x => ULift.up (koszulDegreeZeroAugmentation A E
        (Ideal.span (Set.range φ)) x)
      map_add' := by intro x y; apply ULift.ext; simp
      map_smul' := by intro a x; apply ULift.ext; simp }, by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply ULift.ext
      change koszulDegreeZeroAugmentation A E (Ideal.span (Set.range φ))
        (TauCeti.koszulDifferential φ 0 (x : ExteriorAlgebra.exteriorPower A 1 E)) = 0
      simp only [koszulDegreeZeroAugmentation_def, LinearMap.comp_apply, Submodule.subtype_apply,
        AlgHom.toLinearMap_apply]
      exact (congrArg (fun z => (Ideal.Quotient.mkₐ A (Ideal.span (Set.range φ)))
        (ExteriorAlgebra.algebraMapInv z)) (TauCeti.coe_koszulDifferential_apply φ 0 x)).trans
        (koszulAugmentationDifferential A E φ x)⟩




end HodgeAtoms
