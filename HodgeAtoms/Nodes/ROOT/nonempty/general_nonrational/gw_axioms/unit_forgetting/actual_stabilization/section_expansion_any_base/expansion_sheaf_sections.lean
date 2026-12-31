module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.Modules.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.ideal_dual_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.ideal_dual_sections_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.biprod_lift_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.affine_cokernel_sections

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On an affine scheme the expansion module computes the global sections of
the expansion sheaf. The two coordinates of a pair of sections and its class
in the quotient are compatible with the biproduct and cokernel maps. -/
theorem expansionSheafSections_affine {X : Scheme.{u}} [IsAffine X]
    (I J : X.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation] :
    let M := (ihom I.sheaf).obj (𝟙_ X.Modules)
    let N := (ihom J.sheaf).obj (𝟙_ X.Modules)
    let q := cokernel.π (C := X.Modules) (expansionSheafMap X I J) ≫
      eqToHom (expansionSheaf_def X I J).symm
    ∃ (a : Γ(M, ⊤) ≃ₗ[Γ(X, ⊤)] (I.sections ⊤ →ₗ[Γ(X, ⊤)] Γ(X, ⊤)))
      (b : Γ(N, ⊤) ≃ₗ[Γ(X, ⊤)] (J.sections ⊤ →ₗ[Γ(X, ⊤)] Γ(X, ⊤)))
      (c : expansionModule Γ(X, ⊤) (I.sections ⊤) (J.sections ⊤) ≃ₗ[Γ(X, ⊤)]
        Γ(expansionSheaf X I J, ⊤)),
      a ((idealDualSection I).app ⊤ (1 : Γ(X, ⊤))) = (I.sections ⊤).subtype ∧
      b ((idealDualSection J).app ⊤ (1 : Γ(X, ⊤))) = (J.sections ⊤).subtype ∧
      ∀ (A : X.Modules) (f : A ⟶ M) (g : A ⟶ N) (s : Γ(A, ⊤)),
        c (Submodule.Quotient.mk (a (f.app ⊤ s), b (g.app ⊤ s))) =
          q.app ⊤ ((biprod.lift f g).app ⊤ s) := by
  intro M N q
  obtain ⟨a, ha⟩ := idealDualSections_affine I
  obtain ⟨b, hb⟩ := idealDualSections_affine J
  have hi : a ((idealDualSection I).app ⊤ (1 : Γ(X, ⊤))) = (I.sections ⊤).subtype := by
    refine (congrArg a (Scheme.Modules.unitHomEquivTop_apply M (idealDualSection I)).symm).trans ?_
    ext x
    exact (ha _ x).trans (idealDualSection_value I x)
  have hj : b ((idealDualSection J).app ⊤ (1 : Γ(X, ⊤))) = (J.sections ⊤).subtype := by
    refine (congrArg b (Scheme.Modules.unitHomEquivTop_apply N (idealDualSection J)).symm).trans ?_
    ext x
    exact (hb _ x).trans (idealDualSection_value J x)
  obtain ⟨d, hd⟩ := biprodLiftSections ⊤ M N
  let e := d.trans (a.prodCongr b)
  have hrel : e ((expansionSheafMap X I J).app ⊤ (1 : Γ(X, ⊤))) =
      ((I.sections ⊤).subtype, (J.sections ⊤).subtype) := by
    rw [expansionSheafMap_def]
    exact (congrArg (a.prodCongr b)
      (hd _ (idealDualSection I) (idealDualSection J) (1 : Γ(X, ⊤)))).trans
        (Prod.ext hi hj)
  obtain ⟨c, hc⟩ := affineCokernelSections (expansionSheafMap X I J) e
  let E := (Scheme.Modules.sectionsFunctor (X := X) ⊤).mapIso
    (eqToIso (expansionSheaf_def X I J).symm)
  let t := Submodule.quotEquivOfEq _ _
    (congrArg (fun z => Submodule.span Γ(X, ⊤) {z}) hrel.symm)
  refine ⟨a, b, (t.trans c).trans E.toLinearEquiv, hi, hj, ?_⟩
  intro A f g s
  have he : e ((biprod.lift f g).app ⊤ s) = (a (f.app ⊤ s), b (g.app ⊤ s)) := by
    rw [LinearEquiv.trans_apply, hd]
    rfl
  rw [← he]
  exact congrArg E.toLinearEquiv (hc ((biprod.lift f g).app ⊤ s))

end HodgeAtoms.Stack
