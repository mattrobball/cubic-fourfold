module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_relative_diagonal_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.hom_ext
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_difference_models
import StacksFrontier.Deformation.TangentSpace.LinearFunctor
import TauCeti.CategoryTheory.EqToHom

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" f:arg => Scheme.Modules.pullback f
local notation "PBComp" f:arg g:arg => Scheme.Modules.pullbackComp f g


set_option backward.isDefEq.respectTransparency false in
/-- Pullback naturality of the affine diagonal difference: pulling back along `d` (with `jD`
the pullback of `j`) sends the chosen difference of a pair to the chosen difference of the
restricted pair, under the conormal comparison for the pullback square. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_pullback"]
theorem affineRelativeDiagonalDifference_addCompose_pullback
    (R : CommRingCat.{u}) {W W' Z D ZD : Scheme.{u}} [IsAffine W] [IsAffine W'] [IsAffine D]
    (s : W ⟶ Spec R) (f₀ f₁ : W' ⟶ W) (j : Z ⟶ W') [IsClosedImmersion j]
    (hs : f₀ ≫ s = f₁ ≫ s) (hf : j ≫ f₀ = j ≫ f₁)
    (d : D ⟶ W') (jD : ZD ⟶ D) [IsClosedImmersion jD] (ζ : ZD ⟶ Z)
    (cart : IsPullback jD ζ d j) :
    letI : W.Over (Spec R) := ⟨s⟩
    (PB jD).map ((PBComp d f₀).inv.app (W.relativeDifferentials R)) ≫
        (PBComp jD d).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
        (Scheme.Modules.pullbackCongr cart.w).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
        (PBComp ζ j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
        (PB ζ).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
        conormalCartesianMap cart =
      (affineRelativeDiagonalDifference R s (d ≫ f₀) (d ≫ f₁) jD
        (by rw [Category.assoc, Category.assoc, hs])
        (by
          rw [← Category.assoc, ← Category.assoc, cart.w, Category.assoc, Category.assoc, hf])).exists.choose := by
  letI : W.Over (Spec R) := ⟨s⟩
  obtain ⟨_, _, _, hsecD⟩ :=
    (affineRelativeDiagonalDifference R s (d ≫ f₀) (d ≫ f₁) jD
      (by rw [Category.assoc, Category.assoc, hs])
      (by rw [← Category.assoc, ← Category.assoc, cart.w, Category.assoc, Category.assoc, hf])).exists.choose_spec
  obtain ⟨_, _, _, hsecZ⟩ :=
    (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose_spec
  apply pullbackDifferentials_hom_ext_addCompose R s (d ≫ f₀) jD
  intro a
  obtain ⟨z, hzι, hzval⟩ := hsecZ a
  obtain ⟨z', hz'ι, hz'val⟩ := hsecD a
  have hι : ∀ x : Γ(((j.ker).comap d).sheaf, ⊤),
      jD.ker.sheafι.app ⊤
          ((eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart).symm)).app ⊤ x) =
        ((j.ker).comap d).sheafι.app ⊤ x := by
    intro x
    have hk := Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart
    have hmorph : eqToHom (congrArg Scheme.IdealSheafData.sheaf hk.symm) ≫
        jD.ker.sheafι = ((j.ker).comap d).sheafι :=
      Eq.rec (motive := fun D (h : ((j.ker).comap d) = D) =>
        eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫ D.sheafι =
          ((j.ker).comap d).sheafι) (by simp) hk.symm
    have happ := congrArg (fun φ : ((j.ker).comap d).sheaf ⟶
        SheafOfModules.unit D.ringCatSheaf => Scheme.Modules.Hom.app φ ⊤ x) hmorph
    simpa [Scheme.Modules.Hom.comp_app] using happ
  have hzDι : jD.ker.sheafι.app ⊤
        ((j.ker.pullbackSheafHom d ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart).symm)).app ⊤
          (d.pullbackSections j.ker.sheaf ⊤ z)) =
      (d ≫ f₁).appTop a - (d ≫ f₀).appTop a := by
    rw [← Scheme.Hom.pullbackSectionsLE_top]
    have step1 : ((j.ker).comap d).sheafι.app ⊤
          ((j.ker.pullbackSheafHom d).app ⊤
            (d.pullbackSectionsLE j.ker.sheaf ⊤ ⊤ d.preimage_top.ge z)) =
        ((Scheme.Modules.pullback d).map j.ker.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso d).hom).app ⊤
          (d.pullbackSectionsLE j.ker.sheaf ⊤ ⊤ d.preimage_top.ge z) := by
      have h := congrArg (fun φ : (Scheme.Modules.pullback d).obj j.ker.sheaf ⟶
          SheafOfModules.unit D.ringCatSheaf => Scheme.Modules.Hom.app φ ⊤
          (d.pullbackSectionsLE j.ker.sheaf ⊤ ⊤ d.preimage_top.ge z))
        (Scheme.IdealSheafData.pullbackSheafHom_sheafι j.ker d)
      exact h
    have step2 : ((Scheme.Modules.pullback d).map j.ker.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso d).hom).app ⊤
          (d.pullbackSectionsLE j.ker.sheaf ⊤ ⊤ d.preimage_top.ge z) =
        d.appTop (j.ker.sheafι.app ⊤ z) := by
      have h3a : ((Scheme.Modules.pullback d).map j.ker.sheafι).app ⊤
            (d.pullbackSectionsLE j.ker.sheaf ⊤ ⊤ d.preimage_top.ge z) =
          d.pullbackSectionsLE (SheafOfModules.unit W'.ringCatSheaf) ⊤ ⊤ d.preimage_top.ge
            (j.ker.sheafι.app ⊤ z) :=
        Scheme.Hom.pullbackSectionsLE_naturality d j.ker.sheaf ⊤ ⊤ d.preimage_top.ge
          j.ker.sheafι z
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, h3a,
        Scheme.Hom.pullbackSectionsLE_top]
      have h3d := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε d ⊤
        (j.ker.sheafι.app ⊤ z)
      simp only [Scheme.Modules.sectionsFunctor_ε] at h3d
      exact h3d
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hι, step1, step2, hzι,
      map_sub]
    congr 1 <;>· rw [← CommRingCat.comp_apply, Scheme.Hom.comp_appTop]
  have hzz : (j.ker.pullbackSheafHom d ≫
        eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart).symm)).app ⊤
        (d.pullbackSections j.ker.sheaf ⊤ z) = z' :=
    Scheme.IdealSheafData.sheafι_app_injective _ _ (hzDι.trans hz'ι.symm)
  have hzval' : (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose.app
        ⊤
        (j.pullbackSectionsLE ((PB f₀).obj (W.relativeDifferentials R)) ⊤ (j ⁻¹ᵁ ⊤) le_rfl
          (f₀.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ f₀.preimage_top.ge
            ((W.universalDerivation R).d a))) =
      Scheme.Modules.Hom.app (Scheme.Hom.conormalObjIsoPullbackKer j).inv (j ⁻¹ᵁ ⊤)
        (j.pullbackSectionsLE j.ker.sheaf ⊤ (j ⁻¹ᵁ ⊤) le_rfl z) := by
    rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self]
    exact hzval
  have hcancel : ∀ t : Γ((PB j).obj j.ker.sheaf, j ⁻¹ᵁ ⊤),
      Scheme.Modules.Hom.app (Scheme.Hom.conormalObjIsoPullbackKer j).hom ⊤
          (Scheme.Modules.Hom.app (Scheme.Hom.conormalObjIsoPullbackKer j).inv (j ⁻¹ᵁ ⊤) t) =
        t := by
    intro t
    exact congrArg (fun φ => Scheme.Modules.Hom.app φ (j ⁻¹ᵁ ⊤) t) (Iso.inv_hom_id _)
  rw [hz'val]
  simp only [conormalCartesianMap, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [← Scheme.Hom.pullbackSectionsLE_self]
  rw [Scheme.Hom.pullbackSectionsLE_naturality]
  rw [Scheme.Hom.pullbackSectionsLE_comp f₀ _ ⊤ d ⊤ (by simp) (by simp)]
  simp only [CategoryTheory.Functor.comp_obj]
  have hstep : ((PBComp jD d).hom.app ((PB f₀).obj (W.relativeDifferentials R))).app
        (jD ⁻¹ᵁ ⊤)
        (jD.pullbackSectionsLE ((PB d).obj ((PB f₀).obj (W.relativeDifferentials R))) ⊤
          (jD ⁻¹ᵁ ⊤) le_rfl
          (d.pullbackSectionsLE ((PB f₀).obj (W.relativeDifferentials R)) ⊤ ⊤ (by simp)
            (f₀.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
              ((W.universalDerivation R).d a)))) =
      (jD ≫ d).pullbackSectionsLE ((PB f₀).obj (W.relativeDifferentials R)) ⊤ (jD ⁻¹ᵁ ⊤)
        (by simp)
        (f₀.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
          ((W.universalDerivation R).d a)) :=
    Scheme.Hom.pullbackSectionsLE_comp_hom d _ ⊤ jD ⊤ (by simp) le_rfl _
  erw [hstep]
  rw [Scheme.Hom.pullbackSectionsLE_congr]
  have hstep2 : ((PBComp ζ j).inv.app ((PB f₀).obj (W.relativeDifferentials R))).app
        (jD ⁻¹ᵁ ⊤)
        ((ζ ≫ j).pullbackSectionsLE ((PB f₀).obj (W.relativeDifferentials R)) ⊤ (jD ⁻¹ᵁ ⊤)
          (by simp)
          (f₀.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
            ((W.universalDerivation R).d a))) =
      ζ.pullbackSectionsLE ((PB j).obj ((PB f₀).obj (W.relativeDifferentials R))) ⊤
        (jD ⁻¹ᵁ ⊤) (by simp)
        (j.pullbackSectionsLE ((PB f₀).obj (W.relativeDifferentials R)) ⊤ (j ⁻¹ᵁ ⊤) le_rfl
          (f₀.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
            ((W.universalDerivation R).d a))) :=
    Scheme.Hom.pullbackSectionsLE_comp j _ ⊤ ζ (j ⁻¹ᵁ ⊤) le_rfl
      (show (jD ⁻¹ᵁ ⊤) ≤ ζ ⁻¹ᵁ (j ⁻¹ᵁ ⊤) by simp) _
  erw [hstep2]
  rw [Scheme.Hom.pullbackSectionsLE_naturality]
  rw [hzval']
  rw [Scheme.Hom.pullbackSectionsLE_naturality]
  rw [hcancel]
  simp only [AlgebraicGeometry.Scheme.Hom.preimage_top]
  have hstep3 : ((PBComp ζ j).hom.app j.ker.sheaf).app ⊤
        (ζ.pullbackSectionsLE ((PB j).obj j.ker.sheaf) ⊤ ⊤ (by simp)
          (j.pullbackSectionsLE j.ker.sheaf ⊤ ⊤ (by simp) z)) =
      (ζ ≫ j).pullbackSectionsLE j.ker.sheaf ⊤ ⊤ (by simp) z :=
    Scheme.Hom.pullbackSectionsLE_comp_hom j _ ⊤ ζ ⊤ (by simp) (by simp) _
  erw [hstep3]
  rw [Scheme.Hom.pullbackSectionsLE_congr]
  have hstep4 : ((PBComp jD d).inv.app j.ker.sheaf).app ⊤
        ((jD ≫ d).pullbackSectionsLE j.ker.sheaf ⊤ ⊤ (by simp) z) =
      jD.pullbackSectionsLE ((PB d).obj j.ker.sheaf) ⊤ ⊤ (by simp)
        (d.pullbackSectionsLE j.ker.sheaf ⊤ ⊤ (by simp) z) :=
    Scheme.Hom.pullbackSectionsLE_comp d _ ⊤ jD ⊤ (by simp)
      (show (⊤ : ZD.Opens) ≤ jD ⁻¹ᵁ ⊤ by simp) _
  erw [hstep4]
  rw [Scheme.Hom.pullbackSectionsLE_naturality]
  simp only [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_top]
  rw [hzz]
  try rfl

set_option backward.isDefEq.respectTransparency false in
/-- Additivity of the affine diagonal difference for three lifts: the chosen difference of
`(f₀, f₁)` is the sum of the chosen difference of `(f₀, K)` and, transported along the
identification `j ≫ f₀ = j ≫ K`, the chosen difference of `(K, f₁)`. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_add"]
theorem affineRelativeDiagonalDifference_addCompose_add
    (R : CommRingCat.{u}) {W W' Z : Scheme.{u}} [IsAffine W] [IsAffine W']
    (s : W ⟶ Spec R) (f₀ K f₁ : W' ⟶ W) (j : Z ⟶ W') [IsClosedImmersion j]
    (hs₀ : f₀ ≫ s = K ≫ s) (hs₁ : K ≫ s = f₁ ≫ s)
    (hf₀ : j ≫ f₀ = j ≫ K) (hf₁ : j ≫ K = j ≫ f₁) :
    letI : W.Over (Spec R) := ⟨s⟩
    let α : (PB j).obj ((PB f₀).obj (W.relativeDifferentials R)) ⟶
        (PB j).obj ((PB K).obj (W.relativeDifferentials R)) :=
      (PBComp j f₀).hom.app (W.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackCongr hf₀).hom.app (W.relativeDifferentials R) ≫
        (PBComp j K).inv.app (W.relativeDifferentials R)
    α ≫ (affineRelativeDiagonalDifference R s K f₁ j hs₁ hf₁).exists.choose +
      (affineRelativeDiagonalDifference R s f₀ K j hs₀ hf₀).exists.choose =
    (affineRelativeDiagonalDifference R s f₀ f₁ j (hs₀.trans hs₁) (hf₀.trans hf₁)).exists.choose := by
  letI : W.Over (Spec R) := ⟨s⟩
  intro α
  obtain ⟨_, _, _, hsec0⟩ :=
    (affineRelativeDiagonalDifference R s f₀ K j hs₀ hf₀).exists.choose_spec
  obtain ⟨_, _, _, hsecK⟩ :=
    (affineRelativeDiagonalDifference R s K f₁ j hs₁ hf₁).exists.choose_spec
  obtain ⟨_, _, _, hsec1⟩ :=
    (affineRelativeDiagonalDifference R s f₀ f₁ j (hs₀.trans hs₁) (hf₀.trans hf₁)).exists.choose_spec
  apply pullbackDifferentials_hom_ext_addCompose R s f₀ j
  intro a
  obtain ⟨z0, hz0ι, hz0val⟩ := hsec0 a
  obtain ⟨zK, hzKι, hzKval⟩ := hsecK a
  obtain ⟨z1, hz1ι, hz1val⟩ := hsec1 a
  -- The source transport sends the pulled-back differential along `f₀` to the one along `K`.
  have hα : ((PBComp j f₀).hom.app (W.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackCongr hf₀).hom.app (W.relativeDifferentials R) ≫
        (PBComp j K).inv.app (W.relativeDifferentials R)).app (j ⁻¹ᵁ ⊤)
        (j.pullbackSections ((PB f₀).obj (W.relativeDifferentials R)) ⊤
          (f₀.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
            ((W.universalDerivation R).d a))) =
      j.pullbackSections ((PB K).obj (W.relativeDifferentials R)) ⊤
        (K.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
          ((W.universalDerivation R).d a)) := by
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [← Scheme.Hom.pullbackSectionsLE_self]
    erw [Scheme.Hom.pullbackSectionsLE_comp_hom f₀ (W.relativeDifferentials R) ⊤ j ⊤
      (by simp) le_rfl]
    rw [Scheme.Hom.pullbackSectionsLE_congr]
    erw [Scheme.Hom.pullbackSectionsLE_comp K (W.relativeDifferentials R) ⊤ j ⊤
      (by simp) le_rfl]
    rw [Scheme.Hom.pullbackSectionsLE_self]
  have hz : z1 = zK + z0 :=
    Scheme.IdealSheafData.sheafι_app_injective _ _
      (by rw [map_add, hz1ι, hzKι, hz0ι, sub_add_sub_cancel])
  have hαeq : α = (PBComp j f₀).hom.app (W.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackCongr hf₀).hom.app (W.relativeDifferentials R) ≫
        (PBComp j K).inv.app (W.relativeDifferentials R) := rfl
  have hsum : ∀ (φ ψ : (PB j).obj ((PB f₀).obj (W.relativeDifferentials R)) ⟶ j.conormal.obj)
      (x : Γ((PB j).obj ((PB f₀).obj (W.relativeDifferentials R)), j ⁻¹ᵁ ⊤)),
      ((φ + ψ).app (j ⁻¹ᵁ ⊤)) x = φ.app (j ⁻¹ᵁ ⊤) x + ψ.app (j ⁻¹ᵁ ⊤) x := by
    intro φ ψ x
    simp [Scheme.Modules.Hom.add_app]
  rw [hαeq, hsum, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  erw [hα, hzKval, hz0val, hz1val]
  rw [hz,
    ← Scheme.Hom.pullbackSectionsLE_self, ← Scheme.Hom.pullbackSectionsLE_self,
    ← Scheme.Hom.pullbackSectionsLE_self, map_add, ← map_add]


end HodgeAtoms.Stack
