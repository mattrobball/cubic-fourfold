module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.same_quotient
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.FreePresentation

public section
universe u
open CategoryTheory Limits AlgebraicGeometry
open Stacks.ProjectiveSpaceModuli Stacks.AmpleProjectiveImmersion

namespace HodgeAtoms.Stack

/-- The free module with basis `I` on `X`. -/
local notation3 "fr[" X ", " I "]" => SheafOfModules.free (R := Scheme.ringCatSheaf X) I

/-- A line bundle with `m + 1` generating sections is a quotient of the free module of rank
`m + 1`. If two pullbacks of this quotient agree, the pullbacks of the line bundle with its
sections are isomorphic. -/
theorem exists_quotient_of_generatingTuple {H : Scheme.{u}} {m : ℕ} (t : GeneratingTuple H m) :
    ∃ π : fr[H, ULift.{u} (Fin (m + 1))] ⟶ t.bundle, Epi π ∧
      ∀ ⦃T : Scheme.{u}⦄ (a b : T ⟶ H), SameQuotient a b π →
        Isomorphic (pullbackTuple a t) (pullbackTuple b t) := by
  let s : ULift.{u} (Fin (m + 1)) → Γ(t.bundle, ⊤) := fun i => t.coord i.down
  let π : fr[H, ULift.{u} (Fin (m + 1))] ⟶ t.bundle := t.bundle.freeHomEquiv.symm
    fun i => (Stacks.NonvanishingSpelling.sectionsEquiv H t.bundle).symm (s i)
  have hπ : ∀ i, Stacks.NonvanishingSpelling.sectionsEquiv H t.bundle
      (t.bundle.freeHomEquiv π i) = s i := fun i =>
    (congrArg _ (congrFun (t.bundle.freeHomEquiv.apply_symm_apply _) i)).trans
      ((Stacks.NonvanishingSpelling.sectionsEquiv H t.bundle).apply_symm_apply _)
  refine ⟨π, Stacks.ProjectiveFromSections.epi_freeHomEquiv_symm_of_generatesStalks s
    ((Stacks.ProjectiveFromSections.generatesStalks_ulift_iff _).mpr t.generates), ?_⟩
  intro T a b h
  obtain ⟨θ, hθ⟩ := (sameQuotient_iff a b π).mp h
  refine ⟨θ, fun i => ?_⟩
  have ha := (Stacks.ProjectiveFromSections.freeHomEquiv_pullbackFreeIso_inv a t.bundle (m + 1) π
    ⟨i⟩).trans (congrArg _ (hπ ⟨i⟩))
  have hb := (Stacks.ProjectiveFromSections.freeHomEquiv_pullbackFreeIso_inv b t.bundle (m + 1) π
    ⟨i⟩).trans (congrArg _ (hπ ⟨i⟩))
  refine Eq.trans ?_ hb
  refine (congrArg (Scheme.Modules.Hom.app θ.hom ⊤) ha.symm).trans ?_
  refine (Stacks.ProjectiveFromSections.sectionsEquiv_sectionsMap θ.hom _).symm.trans ?_
  refine congrArg _ ((SheafOfModules.freeHomEquiv_comp_apply _ _ _).symm.trans ?_)
  exact congrFun (congrArg (SheafOfModules.freeHomEquiv _)
    ((Category.assoc _ _ _).trans hθ)) ⟨i⟩

/-- For a map `c` to projective space, the pullback of `𝒪(1)` is a quotient of the free module on
the coordinates. If two pullbacks of this quotient agree, the composites with `c` are equal. -/
theorem exists_quotient_of_projectivePoint {H : Scheme.{u}} {m : ℕ}
    (c : H ⟶ Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} m) :
    ∃ π : fr[H, ULift.{u} (Fin (m + 1))] ⟶
        (Scheme.Modules.pullback c).obj (twistingSheafAtUniverse.{u} m), Epi π ∧
      ∀ ⦃T : Scheme.{u}⦄ (a b : T ⟶ H), SameQuotient a b π → a ≫ c = b ≫ c := by
  obtain ⟨π, hπ, h⟩ := exists_quotient_of_generatingTuple (tautological c)
  refine ⟨π, hπ, fun T a b hs => pointsOfHom_injective ?_⟩
  refine (pointsOfHom_comp a c).trans (Eq.trans ?_ (pointsOfHom_comp b c).symm)
  exact (pullbackPoints_mk a (tautological c)).trans
    ((Quotient.sound (h a b hs)).trans (pullbackPoints_mk b (tautological c)).symm)

end HodgeAtoms.Stack
