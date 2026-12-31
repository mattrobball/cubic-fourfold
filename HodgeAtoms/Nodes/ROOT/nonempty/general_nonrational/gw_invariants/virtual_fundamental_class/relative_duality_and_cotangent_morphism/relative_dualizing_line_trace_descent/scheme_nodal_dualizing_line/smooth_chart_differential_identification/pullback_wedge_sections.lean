module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk"]
theorem pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (n : ℕ)
    (U : Y.Opens) (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ U) (x : Fin n → Γ(M, U)) :
    ((Scheme.Modules.pullbackExteriorPowerComparison f n).app M).app V
      (f.pullbackSectionsLE ((SheafOfModules.exteriorPower Y.sheaf n).obj M) U V hV
        (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk x))) =
      ((Scheme.Modules.pullback f).obj M).exteriorPowerSections V n
        (ModuleCat.exteriorPower.mk (fun j => f.pullbackSectionsLE M U V hV (x j))) := by
  let G := Scheme.Modules.pullback f
  let c := (Scheme.Modules.pullbackExteriorPowerComparison f n).app M
  have hu := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
    (Scheme.Modules.pullbackPushforwardAdjunction f) n M (op U) x
  have hu' : c.app (f ⁻¹ᵁ U)
      (f.pullbackSections ((SheafOfModules.exteriorPower Y.sheaf n).obj M) U
        (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk x))) =
      (G.obj M).exteriorPowerSections (f ⁻¹ᵁ U) n
        (ModuleCat.exteriorPower.mk (fun j => f.pullbackSections M U (x j))) := by
    simp only [Scheme.Modules.exteriorPowerSections_mk, Scheme.Hom.pullbackSections_apply]
    dsimp only [c]
    rw [Scheme.Modules.pullbackExteriorPowerComparison_eq]
    exact hu
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  change c.app V (((G.obj ((SheafOfModules.exteriorPower Y.sheaf n).obj M)).presheaf.map
    (homOfLE hV).op) (f.pullbackSections ((SheafOfModules.exteriorPower Y.sheaf n).obj M) U
      (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk x)))) = _
  have hn := Scheme.Modules.Hom.naturality_apply c (homOfLE hV)
    (f.pullbackSections ((SheafOfModules.exteriorPower Y.sheaf n).obj M) U
      (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk x)))
  change c.app V (((G.obj ((SheafOfModules.exteriorPower Y.sheaf n).obj M)).presheaf.map
      (homOfLE hV).op) (f.pullbackSections ((SheafOfModules.exteriorPower Y.sheaf n).obj M) U
        (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk x)))) =
    ((Scheme.Modules.presheaf (X := X) ((SheafOfModules.exteriorPower X.sheaf n).obj (G.obj M))).map (homOfLE hV).op)
      (c.app (f ⁻¹ᵁ U) (f.pullbackSections ((SheafOfModules.exteriorPower Y.sheaf n).obj M) U
        (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk x)))) at hn
  rw [hn, hu']
  rw [Scheme.Modules.exteriorPowerSections_restrict_mk]
  congr 2
  funext j
  exact (Scheme.Hom.pullbackSectionsLE_apply f M U V hV (x j)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.openImmersion_pullbackSectionsLE_image_top_surjective"]
theorem openImmersion_pullbackSectionsLE_image_top_surjective
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) :
    let U := f ''ᵁ (⊤ : X.Opens)
    let hV : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U := by
      dsimp only [U]
      rw [Scheme.Hom.preimage_image_eq]
    Function.Surjective (f.pullbackSectionsLE M U ⊤ hV) := by
  intro U hV
  have hpre : f ⁻¹ᵁ U = ⊤ := by
    dsimp only [U]
    rw [Scheme.Hom.preimage_image_eq]
  letI : IsIso (homOfLE hV) := CategoryTheory.homOfLE_isIso_of_eq hV hpre.symm
  have hrest : Function.Surjective (((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hV).op) :=
    (ConcreteCategory.bijective_of_isIso (((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hV).op)).2
  have hU : U ≤ f.opensRange := by
    dsimp only [U]
    rw [Scheme.Hom.image_top_eq_opensRange]
  have hun := (Scheme.Hom.bijective_pullbackSections_of_le_opensRange f M U hU).2
  intro t
  obtain ⟨s', hs'⟩ := hrest t
  obtain ⟨s, hs⟩ := hun s'
  refine ⟨s, ?_⟩
  rw [Scheme.Hom.pullbackSectionsLE_apply, hs, hs']
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.exteriorPowerOneIso_hom_app_sections_mk"]
theorem exteriorPowerOneIso_hom_app_sections_mk {Y : Scheme.{u}}
    (E : Y.Modules) (U : Y.Opens) (z : Fin 1 → Γ(E, U)) :
    Scheme.Modules.Hom.app ((SheafOfModules.exteriorPowerOneIso Y.sheaf).hom.app E) U
      (E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk z)) = z 0 := by
  rw [Scheme.Modules.exteriorPowerSections_mk]
  erw [SheafOfModules.exteriorPowerMk_def E (op U) z]
  have hunit := SheafOfModules.unit_comp_val_exteriorPowerOneIso_hom_app E
  have hv := congrArg (fun φ => φ.app (op U)) hunit
  have hv' := ConcreteCategory.congr_hom hv (ModuleCat.exteriorPower.mk z)
  simp only [PresheafOfModules.comp_app, SheafOfModules.comp_val,
    PresheafOfModulesOfCommRing.exteriorPowerOneIso_hom_app_app] at hv'
  have hmk := ModuleCat.exteriorPower.iso₁_hom_apply
    (M := (Scheme.Modules.sectionsFunctor (X := Y) U).obj E) z
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, hmk] at hv'
  exact hv'
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.scheme_braiding_tmulRight"]
theorem scheme_braiding_tmulRight {X : Scheme.{u}} (F L : X.Modules) (U : X.Opens)
    (x : Γ(F, U)) (y : Γ(L, U)) :
    (β_ F L).hom.app U (Scheme.Modules.tmulRight F y x) = Scheme.Modules.tmulRight L x y := by
  rw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
  let G := Scheme.Modules.sectionsFunctor (X := X) U
  have h := Functor.LaxBraided.braided (F := G) F L
  have he := congrArg (fun k => k (x ⊗ₜ[Γ(X,U)] y)) h
  simp only [ModuleCat.comp_apply] at he
  have hb : (β_ (G.obj F) (G.obj L)).hom (x ⊗ₜ[Γ(X,U)] y) = y ⊗ₜ[Γ(X,U)] x := by rfl
  rw [hb] at he
  exact he
end HodgeAtoms
