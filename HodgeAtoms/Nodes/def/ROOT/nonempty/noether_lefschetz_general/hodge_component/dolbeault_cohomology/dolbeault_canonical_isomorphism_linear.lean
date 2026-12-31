module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.scalar_sheaf_endomorphism

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_canonical_isomorphism_linear.resolution_scalar_action
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_canonical_isomorphism_linear.resolution_naturality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_canonical_isomorphism_linear.homology_scalar_action

public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The canonical Dolbeault isomorphism is complex-linear: for every `c : ℂ`, it carries the map
induced on `H^q(Y, Ω^p)` by multiplication by the constant function `c` on the sheaf `Ω^p` of
holomorphic `p`-forms to multiplication by `c` on Dolbeault cohomology. -/
@[blueprint "dolbeault_canonical_isomorphism_linear"]
theorem dolbeaultCohomology_canonicalIsomorphism_linear
    (n p q : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [(Sheaf.Γ (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).Additive]
    (c : ℂ) :
    let Ω := holomorphicFormSheaf n p Y
    let F := (SheafOfModules.toSheaf _).obj Ω
    let R := (sheafCompose (Opens.grothendieckTopology (TopCat.of Y)) (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)
    let iTop : ∀ U : (Opens (TopCat.of Y))ᵒᵖ, op (⊤ : Opens (TopCat.of Y)) ⟶ U :=
      fun U => (homOfLE le_top : unop U ⟶ (⊤ : Opens (TopCat.of Y))).op
    let scalar : F ⟶ F :=
      scalarSheafEndomorphism (TopCat.of Y) R (op (⊤ : Opens (TopCat.of Y))) iTop
        (algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj (op (⊤ : Opens Y)))) Ω c
    let e : ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).rightDerived
        q).obj F ≃+ TauCeti.dolbeaultCohomology (Fin n → ℂ) Y ℂ p q :=
      dolbeaultCohomology_canonicalIsomorphism n p q Y
    ∀ x, e ((((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).rightDerived
        q).map scalar).hom x) = c • e x := by
  intro Ω F R iTop scalar e x
  obtain ⟨b, hb⟩ := dolbeaultResolution_scalar_action n p Y c
  have hResolution := dolbeaultResolution_naturality n p q Y c scalar (by
    intro U x
    have hEq : scalar = scalarSheafEndomorphism (TopCat.of Y) R (op (⊤ : Opens (TopCat.of Y))) iTop
        (algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj (op (⊤ : Opens Y)))) Ω c := rfl
    rw [hEq]
    have hr : (R.obj.map (iTop U)).hom
        ((algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj (op (⊤ : Opens Y)))) c)
        = algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj U) c := by
      show ((((sheafCompose (Opens.grothendieckTopology (TopCat.of Y)) (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.map (iTop U)).hom
          ((algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj (op (⊤ : Opens Y)))) c)
          = algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj U) c)
      apply TauCeti.holomorphicStructureSheaf.ext
      intro z
      simp [CategoryTheory.sheafCompose_obj_obj, TauCeti.holomorphicStructureSheaf.map_apply,
        TauCeti.holomorphicStructureSheaf.algebraMap_apply]
    simp [scalarSheafEndomorphism, hr]
    rfl) b hb
  have hTerminal := dolbeaultHomology_scalar_action q _ c b hb
  simpa only [AddEquiv.apply_symm_apply,
      ← CategoryTheory.Iso.addCommGroupIsoToAddEquiv_apply] using
    (congrArg _ (hResolution x)).trans (hTerminal _)

end HodgeAtoms
