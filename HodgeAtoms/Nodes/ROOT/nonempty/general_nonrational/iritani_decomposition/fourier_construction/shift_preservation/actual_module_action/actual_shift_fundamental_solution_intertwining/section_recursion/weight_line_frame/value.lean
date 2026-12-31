module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_cotangent_transition.api
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Factorization
import StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections
public section
open AlgebraicGeometry CategoryTheory Scheme.Modules
open Stacks.AlgebraicGeometry (pullbackGlobalSections)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- In a pulled back frame, a section evaluates by pulling back its
coordinate function. -/
theorem pointedFrameValue_section {A B C D : Scheme.{0}} {x : A ⟶ B} {y : A ⟶ C}
    {M : B.Modules} (e : (pullback x).obj M ≅ SheafOfModules.unit A.ringCatSheaf)
    (u : D ⟶ A) {b : D ⟶ B} {c : D ⟶ C} (hb : u ≫ x = b) (hc : u ≫ y = c)
    (s : Γ(M, ⊤)) :
    ((pointedFrameValue (e ≪≫ (pullbackObjUnitIso y).symm) u hb hc).hom ≫
      (pullbackObjUnitIso c).hom).app ⊤ (pullbackGlobalSections b M s) =
        u.appTop (e.hom.app ⊤ (pullbackGlobalSections x M s)) := by
  subst b c
  let E := e ≪≫ (pullbackObjUnitIso y).symm
  have h := pointedFrameValue_hom E u rfl rfl
  simp only [pullbackCongr, eqToIso_refl, Iso.trans_hom, Iso.app_hom,
    Iso.refl_hom, Category.comp_id] at h
  have hh := congrArg (fun z => z ≫ (pullbackObjUnitIso (u ≫ y)).hom) h
  conv_rhs at hh =>
    rw [← pullbackObjUnitIso_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  simp only [E, Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc] at hh
  rw [← Functor.map_comp_assoc (pullback u) (pullbackObjUnitIso y).inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp] at hh
  rw [← Stacks.AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp]
  let t := pullbackGlobalSections x M s
  have hval := congrArg (fun z => Scheme.Modules.Hom.app z ⊤ (pullbackGlobalSections u _ t)) hh
  refine hval.trans ?_
  rw [pullbackObjUnitIso_hom]
  exact Stacks.Divisors.pullbackGlobalSections_frame_appTop u _ e t

/-- A single section taking a unit value in one frame detects the
scalar relating two frames. -/
theorem pointedFrameValue_scale {X : Scheme.{0}} {M N : X.Modules}
    (f g : M ≅ N) (i : N ≅ SheafOfModules.unit X.ringCatSheaf)
    (s : Γ(M, ⊤)) (a r : Γ(X, ⊤)) (ha : IsUnit a)
    (hf : (f.hom ≫ i.hom).app ⊤ s = a)
    (hg : (g.hom ≫ i.hom).app ⊤ s = r * a) :
    g.hom = f.hom ≫ globalSectionsSmul N r := by
  let k := f ≪≫ i
  let L := k.inv ≫ g.hom ≫ i.hom
  have hL : L.app ⊤ a = r * a := by
    rw [← hg, ← hf]
    change (k.hom ≫ k.inv ≫ g.hom ≫ i.hom).app ⊤ s = _
    rw [Iso.hom_inv_id_assoc]
  have he : L = globalSectionsSmul (SheafOfModules.unit X.ringCatSheaf) r := by
    apply (unitHomEquivTop _).injective
    rw [unitHomEquivTop_apply, unitHomEquivTop_apply]
    let one : Γ(X, ⊤) := 1
    have hm := (L.val.app (Opposite.op ⊤)).hom.map_smul
      (show X.ringCatSheaf.obj.obj (Opposite.op ⊤) from a) one
    have hm' : L.app ⊤ (a * 1) = a * (show Γ(X, ⊤) from L.app ⊤ one) := hm
    rw [mul_one] at hm'
    have hl : (show Γ(X, ⊤) from L.app ⊤ one) = r :=
      ha.mul_right_inj.mp (hm'.symm.trans (hL.trans (mul_comm r a)))
    change L.app ⊤ one = (globalSectionsSmul (SheafOfModules.unit X.ringCatSheaf) r).app ⊤ one
    rw [globalSectionsSmul_app_top_apply]
    exact hl.trans (mul_one r).symm
  rw [← cancel_mono i.hom, Category.assoc, globalSectionsSmul_naturality,
    ← Category.assoc, ← he]
  exact (Iso.hom_inv_id_assoc k _).symm

end HodgeAtoms
