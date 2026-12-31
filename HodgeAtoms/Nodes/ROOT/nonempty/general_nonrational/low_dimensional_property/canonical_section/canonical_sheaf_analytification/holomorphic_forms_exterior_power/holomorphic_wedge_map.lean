module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Mathlib.Analysis.NormedSpace.WedgeCovectors

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.is_iso
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating_public.holomorphicDeterminantWedgeSection_apply_det

@[expose] public section

open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite Bundle

namespace HodgeAtoms

private theorem adjunctionUnitLift {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (P : C) (F : D) (g : P ⟶ R.obj F) :
    a.unit.app P ≫ R.map ((a.homEquiv P F).symm g) = g :=
  (a.homEquiv_unit P F _).symm.trans ((a.homEquiv P F).apply_symm_apply g)

private theorem holomorphicSheafificationLiftApp
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (P : (PresheafOfModulesOfCommRing.exteriorPower
        (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj (holomorphicFormSheaf n 1 Y).val ⟶ (holomorphicFormSheaf n p Y).val)
    (V : Opens Y) (x : ((PresheafOfModulesOfCommRing.exteriorPower
        (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj (holomorphicFormSheaf n 1 Y).val).obj (op V)) :
    ((SheafOfModules.exteriorPowerIso p (holomorphicFormSheaf n 1 Y)).hom ≫
      (PresheafOfModules.sheafificationHomEquiv (F := holomorphicFormSheaf n p Y)
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj)).symm P).val.app (op V)
      ((SheafOfModules.exteriorPowerIso p (holomorphicFormSheaf n 1 Y)).inv.val.app (op V)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower
        (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj (holomorphicFormSheaf n 1 Y).val)).app (op V) x)) = P.app (op V) x := by
  have h := adjunctionUnitLift (PresheafOfModules.sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj))
    ((PresheafOfModulesOfCommRing.exteriorPower
        (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj (holomorphicFormSheaf n 1 Y).val) (holomorphicFormSheaf n p Y) P
  have heq : (PresheafOfModules.sheafificationAdjunction
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj)).homEquiv
      ((PresheafOfModulesOfCommRing.exteriorPower
        (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj (holomorphicFormSheaf n 1 Y).val)
      (holomorphicFormSheaf n p Y) =
      PresheafOfModules.sheafificationHomEquiv
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj) := by
    apply Equiv.ext
    intro f
    rfl
  rw [heq] at h
  have he := ConcreteCategory.congr_hom (congrArg (fun f => f.app (op V)) h) x
  change (((SheafOfModules.exteriorPowerIso p (holomorphicFormSheaf n 1 Y)).inv ≫
    (SheafOfModules.exteriorPowerIso p (holomorphicFormSheaf n 1 Y)).hom ≫
    (PresheafOfModules.sheafificationHomEquiv (F := holomorphicFormSheaf n p Y)
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj)).symm P).val.app (op V))
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower
          (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj
            (holomorphicFormSheaf n 1 Y).val)).app (op V) x) = P.app (op V) x
  rw [Iso.inv_hom_id_assoc]
  exact he

variable (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.holomorphic_wedge_map"]
noncomputable def holomorphicWedgeMap :
    Σ' S : (∀ (V : Opens Y),
      (Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op V)) →
        (holomorphicFormSheaf n p Y).val.obj (op V)),
    { φ : (SheafOfModules.exteriorPower (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y) p).obj
        (holomorphicFormSheaf n 1 Y) ⟶ holomorphicFormSheaf n p Y //
      IsIso φ ∧ (∀ (V : Opens Y)
    (α : Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op V)),
    (φ).val.app (op V)
      ((SheafOfModules.exteriorPowerIso p (holomorphicFormSheaf n 1 Y)).inv.val.app (op V)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower
              (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj
                (holomorphicFormSheaf n 1 Y).val)).app (op V)
                  (ModuleCat.exteriorPower.mk
                    (M := PresheafOfModulesOfCommRing.obj
                      (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj)
                      (holomorphicFormSheaf n 1 Y).val (op V)) α))) =
      S V α) } :=
  let holomorphicWedgeSection := holomorphicDeterminantWedgeSection

  let holomorphicWedgeAlternating := holomorphicDeterminantWedgeAlternating

  let holomorphicWedgePresheafMap (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] :
      (PresheafOfModulesOfCommRing.exteriorPower
        (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj
          (holomorphicFormSheaf n 1 Y).val ⟶ (holomorphicFormSheaf n p Y).val := {
    app V := eqToHom (PresheafOfModulesOfCommRing.exteriorPower_obj_obj
        (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p
          (holomorphicFormSheaf n 1 Y).val V) ≫
        ModuleCat.exteriorPower.desc (holomorphicWedgeAlternating n p Y V.unop)
    naturality := by
      intro V W f
      apply ModuleCat.exteriorPower.hom_ext
      apply ModuleCat.AlternatingMap.ext
      intro α
      change ModuleCat.exteriorPower.desc (holomorphicWedgeAlternating n p Y W.unop)
        (((PresheafOfModulesOfCommRing.exteriorPower
          (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj
            (holomorphicFormSheaf n 1 Y).val).map f (ModuleCat.exteriorPower.mk α)) =
        (holomorphicFormSheaf n p Y).val.map f
          (ModuleCat.exteriorPower.desc (holomorphicWedgeAlternating n p Y V.unop)
            (ModuleCat.exteriorPower.mk α))
      erw [PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk,
        ModuleCat.exteriorPower.desc_mk, ModuleCat.exteriorPower.desc_mk]
      apply holomorphicFormValueInjective n p Y W.unop
      funext y
      rfl }

  let holomorphicWedgeMap :
      (SheafOfModules.exteriorPower (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y) p).obj
        (holomorphicFormSheaf n 1 Y) ⟶ holomorphicFormSheaf n p Y :=
    (SheafOfModules.exteriorPowerIso p (holomorphicFormSheaf n 1 Y)).hom ≫
      (PresheafOfModules.sheafificationHomEquiv
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj)).symm
          (holomorphicWedgePresheafMap n p Y)
  have hformula : ∀ (V : Opens Y)
    (α : Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op V)),
    (holomorphicWedgeMap).val.app (op V)
      ((SheafOfModules.exteriorPowerIso p (holomorphicFormSheaf n 1 Y)).inv.val.app (op V)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower
              (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj
                (holomorphicFormSheaf n 1 Y).val)).app (op V)
                  (ModuleCat.exteriorPower.mk
                    (M := PresheafOfModulesOfCommRing.obj
                      (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj)
                      (holomorphicFormSheaf n 1 Y).val (op V)) α))) =
      holomorphicWedgeSection n p Y V α := by
    intro V α
    exact (holomorphicSheafificationLiftApp n p Y (holomorphicWedgePresheafMap n p Y) V
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj)
          (holomorphicFormSheaf n 1 Y).val (op V)) α)).trans
            (ModuleCat.exteriorPower.desc_mk (holomorphicWedgeAlternating n p Y V) α)
  ⟨holomorphicWedgeSection n p Y, holomorphicWedgeMap,
    holomorphicDeterminantWedgeIsIso n p Y (holomorphicWedgeSection n p Y)
      (holomorphicDeterminantWedgeSection_apply_det n p Y)
      holomorphicWedgeMap hformula, hformula⟩

end HodgeAtoms
