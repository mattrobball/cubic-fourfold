module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor flatCochainLocalization

/-- Shifting a quasi-coherent object of the derived category of a Deligne–Mumford stack by one
degree preserves quasi-coherence. -/
theorem isDmSmallQcoh_shift {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (hK : IsDmSmallQcoh hX K) :
    IsDmSmallQcoh hX (K⟦(1 : ℤ)⟧) := by
  rw [isDmSmallQcoh_iff] at hK ⊢
  intro i
  have hiso :
      (DerivedCategory.homologyFunctor (DifferentialStackModules X) i).obj (K⟦(1 : ℤ)⟧) ≅
        (DerivedCategory.homologyFunctor (DifferentialStackModules X) (i + 1)).obj K :=
    ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).shiftIso
      1 i (i + 1) (by omega)).app K
  exact (SheafOfModules.isQuasicoherent
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso hiso.symm (hK (i + 1))

end HodgeAtoms
