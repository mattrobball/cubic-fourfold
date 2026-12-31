module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_spec_tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_units_tilde
import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasicoherent
import StacksFrontier.LinearAlgebra.TensorProduct.BaseChangeCancellation

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits

/-- A presentation by two generators becomes free of rank two over the
locus where every coefficient of every relation vanishes. -/
theorem expansionSheaf_pullback_twoGenerator {R B : CommRingCat.{u}} (φ : R ⟶ B)
    (I J : (Spec R).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (P : Submodule R (Fin 2 → R))
    (c : Nonempty (((Fin 2 → R) ⧸ P) ≃ₗ[R] expansionModule R
      ((I.sections ⊤).comap (Scheme.ΓSpecIso R).inv.hom)
      ((J.sections ⊤).comap (Scheme.ΓSpecIso R).inv.hom)))
    (h : ∀ v ∈ P, ∀ i, φ.hom (v i) = 0) :
    Nonempty ((Scheme.Modules.pullback (Spec.map φ)).obj (expansionSheaf (Spec R) I J) ≅
      Scheme.Modules.unit (Spec B) ⊞ Scheme.Modules.unit (Spec B)) := by
  let M := ModuleCat.of R ((Fin 2 → R) ⧸ P)
  letI : Algebra R B := φ.hom.toAlgebra
  obtain ⟨c⟩ := c
  obtain ⟨e⟩ := expansionSheaf_specTilde I J c
  obtain ⟨d⟩ := twoGenerator_baseChange_of_relations_zero (B := B) P h
  obtain ⟨t⟩ := twoUnits_specTilde B
  let a : (ModuleCat.extendScalars φ.hom).obj M ≅ ModuleCat.of B (B × B) :=
    Stacks.TensorProductPushout.extendScalarsObjIso' φ.hom rfl M ≪≫ d.toModuleIso
  exact ⟨(Scheme.Modules.pullback (Spec.map φ)).mapIso e.symm ≪≫
    (Stacks.Descent.extendScalarsCompTildeIso φ).symm.app M ≪≫
    (tilde.functor B).mapIso a ≪≫ t⟩

end HodgeAtoms.Stack
