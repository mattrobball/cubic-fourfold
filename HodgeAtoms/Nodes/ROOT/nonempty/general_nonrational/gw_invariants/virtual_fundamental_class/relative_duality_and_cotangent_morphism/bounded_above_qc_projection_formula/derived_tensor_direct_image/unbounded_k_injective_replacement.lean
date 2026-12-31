module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.SmallObject.Basic
public import TauCeti.Algebra.Homology.ModelCategory.Injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.cell_monoQuasiIso_le_quasiIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.sheafMod_monoQuasiIso_smallObject
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe u

open CategoryTheory MorphismProperty ZeroObject

set_option linter.style.haveILetI false

/-- Unbounded complexes of sheaves of modules on a small ringed site admit K-injective
replacements. This is established by applying the small object argument to the class of
monomorphisms that are also quasi-isomorphisms in the category of unbounded complexes of
sheaves of modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement"]
theorem unbounded_k_injective_replacement
    (C : Type u) [SmallCategory C] (J : GrothendieckTopology C)
    (R : Sheaf J RingCat.{u})
    (K : CochainComplex (SheafOfModules R) ℤ) :
    ∃ (I : CochainComplex (SheafOfModules R) ℤ)
      (i : K ⟶ I), QuasiIso i ∧ CochainComplex.IsKInjective I := by
  classical
  obtain ⟨W, hW, hrlp, hSOA⟩ := sheafMod_monoQuasiIso_smallObject C J R
  haveI : HasSmallObjectArgument.{u} W := hSOA
  let fac := (functorialFactorizationData W.rlp.llp W.rlp).factorizationData (0 : K ⟶ 0)
  have hqi : QuasiIso fac.i := by
    have hcell := cell_monoQuasiIso_le_quasiIso W hW
    have hllp :
        (transfiniteCompositions.{u} (coproducts.{u} W).pushouts).retracts fac.i := by
      rw [← llp_rlp_of_hasSmallObjectArgument (I := W)]
      exact fac.hi
    exact hcell fac.i hllp
  have hp : (monomorphisms _ ⊓ HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).rlp fac.p := by
    rw [← hrlp]
    exact fac.hp
  have hZ : Limits.IsZero (0 : CochainComplex (SheafOfModules R) ℤ) := Limits.isZero_zero _
  have hkin :=
    (CochainComplex.rlp_monomorphisms_inf_quasiIso_iff_of_isZero fac.p hZ).mp hp
  exact ⟨fac.Z, fac.i, hqi, hkin.2⟩
