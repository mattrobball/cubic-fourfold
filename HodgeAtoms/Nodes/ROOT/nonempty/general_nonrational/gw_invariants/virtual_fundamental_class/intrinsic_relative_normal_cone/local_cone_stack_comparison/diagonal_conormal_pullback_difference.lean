module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_pullback_difference_section
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" f:arg => Scheme.Modules.pullback f
local notation "PBComp" f:arg g:arg => Scheme.Modules.pullbackComp f g

set_option backward.isDefEq.respectTransparency false in
/-- Given any identification of the relative differentials with the conormal sheaf of the
relative diagonal sending `d a` to the class of `pr₂^* a - pr₁^* a`, the induced map from the
pullback of the differentials to the conormal sheaf of `j` sends the pullback of `d a` to the
class of `f₁^* a - f₀^* a`. -/
@[blueprint "diagonal_conormal_pullback_difference"]
theorem diagonalConormalPullback_difference
    (R : CommRingCat.{u}) {W W' Z : Scheme.{u}} [IsAffine W] [IsAffine W']
    (s : W ⟶ Spec R) (f₀ f₁ : W' ⟶ W) (j : Z ⟶ W') [IsClosedImmersion j]
    (hs : f₀ ≫ s = f₁ ≫ s) (hf : j ≫ f₀ = j ≫ f₁) :
    letI : W.Over (Spec R) := ⟨s⟩
    let D := W.relativeDifferentials R
    let diagonal := pullback.diagonal s
    let pair := pullback.lift f₀ f₁ hs
    let t := j ≫ f₀
    let square : j ≫ pair = t ≫ diagonal := by
      apply pullback.hom_ext
      · simp [diagonal, pair, t, Category.assoc]
      · simpa [diagonal, pair, t, Category.assoc] using hf.symm
    ∀ eDiagonal : D ≅ diagonal.conormal.obj,
      (∀ a : Γ(W, ⊤), ∃ z : Γ(diagonal.ker.sheaf, ⊤),
        diagonal.ker.sheafι.app ⊤ z =
          (pullback.snd s s).appTop a - (pullback.fst s s).appTop a ∧
        eDiagonal.hom.app ⊤ ((W.universalDerivation R).d a) =
          Scheme.Modules.Hom.app diagonal.conormalObjIsoPullbackKer.inv ⊤
            (diagonal.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z)) →
      ∀ a : Γ(W, ⊤), ∃ z : Γ(j.ker.sheaf, ⊤),
        j.ker.sheafι.app ⊤ z = f₁.appTop a - f₀.appTop a ∧
        ((PB j).map ((PB f₀).map eDiagonal.hom) ≫
            (PBComp j f₀).hom.app diagonal.conormal.obj ≫
            conormalSquareMap square).app (j ⁻¹ᵁ ⊤)
          (j.pullbackSections ((PB f₀).obj D) ⊤
            (f₀.pullbackSectionsLE D ⊤ ⊤ (by simp) ((W.universalDerivation R).d a))) =
          Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv (j ⁻¹ᵁ ⊤)
            (j.pullbackSections j.ker.sheaf ⊤ z) := by
  let : W.Over (Spec R) := ⟨s⟩
  intro D diagonal pair t square eDiagonal he a
  obtain ⟨z_d, hz_ι, hz_e⟩ := he a
  have hle : (diagonal.ker.comap pair) ≤ j.ker := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, square]
    exact t.le_ker_comp diagonal
  have hmem : ∀ (W : W'.Opens) (s : Γ((diagonal.ker.comap pair).sheaf, W)),
      Scheme.Modules.Hom.app (diagonal.ker.comap pair).sheafι W s ∈ j.ker.sections W :=
    fun W s => by
      let t : Γ(W', W) := Scheme.Modules.Hom.app (diagonal.ker.comap pair).sheafι W s
      have ht : (diagonal.ker.comap pair).subschemeι.app W t = 0 :=
        ((diagonal.ker.comap pair).mem_sections_iff).mp
          ((diagonal.ker.comap pair).sheafι_app_mem W s)
      change t ∈ j.ker.sections W
      apply (j.ker.mem_sections_iff).mpr
      have vanishes (f : j.ker.subscheme ⟶ W')
          (hf : f = Scheme.IdealSheafData.inclusion hle ≫
            (diagonal.ker.comap pair).subschemeι) :
          f.app W t = 0 := by
        subst f
        change (Scheme.IdealSheafData.inclusion hle).app _
          ((diagonal.ker.comap pair).subschemeι.app W t) = 0
        rw [ht, map_zero]
      exact vanishes _ (Scheme.IdealSheafData.inclusion_subschemeι hle).symm
  let incl : (diagonal.ker.comap pair).sheaf ⟶ j.ker.sheaf :=
    j.ker.sheafLift (diagonal.ker.comap pair).sheafι hmem
  let w : Γ((Scheme.Modules.pullback pair).obj diagonal.ker.sheaf, ⊤) :=
    pair.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d
  let x : Γ((diagonal.ker.comap pair).sheaf, ⊤) :=
    (diagonal.ker.pullbackSheafHom pair).app ⊤ w
  let z_j : Γ(j.ker.sheaf, ⊤) := incl.app ⊤ x
  have hι : j.ker.sheafι.app ⊤ z_j = f₁.appTop a - f₀.appTop a := by
    have hincl_ι : incl ≫ j.ker.sheafι = (diagonal.ker.comap pair).sheafι :=
      j.ker.sheafLift_ι (diagonal.ker.comap pair).sheafι hmem
    have h1 : j.ker.sheafι.app ⊤ z_j = (diagonal.ker.comap pair).sheafι.app ⊤ x := by
      have h := congrArg (fun φ : (diagonal.ker.comap pair).sheaf ⟶
        SheafOfModules.unit W'.ringCatSheaf => Scheme.Modules.Hom.app φ ⊤ x) hincl_ι
      simpa [Scheme.Modules.Hom.comp_app] using h
    have h2 : (diagonal.ker.comap pair).sheafι.app ⊤ x =
        ((Scheme.Modules.pullback pair).map diagonal.ker.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso pair).hom).app ⊤ w := by
      show (diagonal.ker.comap pair).sheafι.app ⊤
          ((diagonal.ker.pullbackSheafHom pair).app ⊤ w) = _
      have h := congrArg (fun φ : (Scheme.Modules.pullback pair).obj diagonal.ker.sheaf ⟶
        SheafOfModules.unit W'.ringCatSheaf => Scheme.Modules.Hom.app φ ⊤ w)
        (Scheme.IdealSheafData.pullbackSheafHom_sheafι diagonal.ker pair)
      exact h
    have h3 : ((Scheme.Modules.pullback pair).map diagonal.ker.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso pair).hom).app ⊤ w =
        pair.app ⊤ (diagonal.ker.sheafι.app ⊤ z_d) := by
      have h3a : ((Scheme.Modules.pullback pair).map diagonal.ker.sheafι).app ⊤ w =
          pair.pullbackSectionsLE (SheafOfModules.unit (pullback s s).ringCatSheaf) ⊤ ⊤
            (by simp) (diagonal.ker.sheafι.app ⊤ z_d) :=
        Scheme.Hom.pullbackSectionsLE_naturality pair diagonal.ker.sheaf ⊤ ⊤ (by simp)
          diagonal.ker.sheafι z_d
      have h3b : ((Scheme.Modules.pullback pair).map diagonal.ker.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso pair).hom).app ⊤ w =
          (Scheme.Modules.pullbackObjUnitIso pair).hom.app ⊤
            (((Scheme.Modules.pullback pair).map diagonal.ker.sheafι).app ⊤ w) := rfl
      rw [h3b, h3a]
      have h3c : pair.pullbackSectionsLE (SheafOfModules.unit (pullback s s).ringCatSheaf)
            ⊤ ⊤ (by simp) (diagonal.ker.sheafι.app ⊤ z_d) =
          pair.pullbackSections (SheafOfModules.unit (pullback s s).ringCatSheaf) ⊤
            (diagonal.ker.sheafι.app ⊤ z_d) :=
        Scheme.Hom.pullbackSectionsLE_top pair _ _
      rw [h3c]
      have h3d := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε pair ⊤
        (diagonal.ker.sheafι.app ⊤ z_d)
      simp only [Scheme.Modules.sectionsFunctor_ε] at h3d
      exact h3d
    have h4 : pair.app ⊤ (diagonal.ker.sheafι.app ⊤ z_d) =
        f₁.appTop a - f₀.appTop a := by
      rw [hz_ι]
      have hfst : pair ≫ pullback.fst s s = f₀ := Limits.pullback.lift_fst _ _ _
      have hsnd : pair ≫ pullback.snd s s = f₁ := Limits.pullback.lift_snd _ _ _
      have hfst_mor : (pullback.fst s s).appTop ≫ pair.appTop = f₀.appTop := by
        have h1 := congrArg (fun φ => φ.appTop) hfst
        rw [Scheme.Hom.comp_appTop] at h1
        exact h1
      have hsnd_mor : (pullback.snd s s).appTop ≫ pair.appTop = f₁.appTop := by
        have h1 := congrArg (fun φ => φ.appTop) hsnd
        rw [Scheme.Hom.comp_appTop] at h1
        exact h1
      have hfst_app : pair.appTop ((pullback.fst s s).appTop a) = f₀.appTop a := by
        rw [← CommRingCat.comp_apply, hfst_mor]
      have hsnd_app : pair.appTop ((pullback.snd s s).appTop a) = f₁.appTop a := by
        rw [← CommRingCat.comp_apply, hsnd_mor]
      show pair.appTop ((pullback.snd s s).appTop a - (pullback.fst s s).appTop a) = _
      rw [map_sub, hsnd_app, hfst_app]
    rw [h1, h2, h3, h4]
  have hdef : conormalSquareMap square =
      (PB t).map diagonal.conormalObjIsoPullbackKer.hom ≫
        (PBComp t diagonal).hom.app diagonal.ker.sheaf ≫
        (Scheme.Modules.pullbackCongr square.symm).hom.app diagonal.ker.sheaf ≫
        (PBComp j pair).inv.app diagonal.ker.sheaf ≫
        (PB j).map (diagonal.ker.pullbackSheafHom pair ≫ incl) ≫
        j.conormalObjIsoPullbackKer.inv := rfl
  have hmap : ((PB j).map ((PB f₀).map eDiagonal.hom) ≫
        (PBComp j f₀).hom.app diagonal.conormal.obj ≫
        conormalSquareMap square).app (j ⁻¹ᵁ ⊤)
      (j.pullbackSections ((PB f₀).obj D) ⊤
        (f₀.pullbackSectionsLE D ⊤ ⊤ (by simp) ((W.universalDerivation R).d a))) =
      Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv (j ⁻¹ᵁ ⊤)
        (j.pullbackSections j.ker.sheaf ⊤ z_j) := by
    have h1 : ((PB j).map ((PB f₀).map eDiagonal.hom) ≫
          (PBComp j f₀).hom.app diagonal.conormal.obj ≫
          conormalSquareMap square).app (j ⁻¹ᵁ ⊤)
        (j.pullbackSections ((PB f₀).obj D) ⊤
          (f₀.pullbackSectionsLE D ⊤ ⊤ (by simp) ((W.universalDerivation R).d a))) =
        Scheme.Modules.Hom.app
          ((PB j).map ((PB f₀).map eDiagonal.hom) ≫
            (PBComp j f₀).hom.app diagonal.conormal.obj ≫
            (PB t).map diagonal.conormalObjIsoPullbackKer.hom ≫
            (PBComp t diagonal).hom.app diagonal.ker.sheaf ≫
            (Scheme.Modules.pullbackCongr square.symm).hom.app diagonal.ker.sheaf ≫
            (PBComp j pair).inv.app diagonal.ker.sheaf ≫
            (PB j).map (diagonal.ker.pullbackSheafHom pair ≫ incl) ≫
            j.conormalObjIsoPullbackKer.inv) (j ⁻¹ᵁ ⊤)
          (j.pullbackSections ((PB f₀).obj D) ⊤
            (f₀.pullbackSectionsLE D ⊤ ⊤ (by simp) ((W.universalDerivation R).d a))) := by
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hdef]
    have h2 : Scheme.Modules.Hom.app ((PB j).map ((PB f₀).map eDiagonal.hom) ≫
            (PBComp j f₀).hom.app diagonal.conormal.obj ≫
            (PB t).map diagonal.conormalObjIsoPullbackKer.hom ≫
            (PBComp t diagonal).hom.app diagonal.ker.sheaf ≫
            (Scheme.Modules.pullbackCongr square.symm).hom.app diagonal.ker.sheaf ≫
            (PBComp j pair).inv.app diagonal.ker.sheaf ≫
            (PB j).map (diagonal.ker.pullbackSheafHom pair ≫ incl) ≫
            j.conormalObjIsoPullbackKer.inv) (j ⁻¹ᵁ ⊤)
          (j.pullbackSections ((PB f₀).obj D) ⊤
            (f₀.pullbackSectionsLE D ⊤ ⊤ (by simp) ((W.universalDerivation R).d a))) =
        Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv (j ⁻¹ᵁ ⊤)
          (j.pullbackSections j.ker.sheaf ⊤ z_j) :=
      conormalPullbackDifference_section R s f₀ j pair diagonal square incl z_d w x z_j
        rfl rfl rfl eDiagonal a hz_e
    rw [h1, h2]
  exact ⟨z_j, hι, hmap⟩

end HodgeAtoms.Stack
