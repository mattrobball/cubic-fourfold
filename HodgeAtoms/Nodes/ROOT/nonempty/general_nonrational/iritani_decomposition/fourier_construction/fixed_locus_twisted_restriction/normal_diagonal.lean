module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion.api
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G₁" => Grp.X T₀

open CategoryTheory.Limits

/-- For a nonzero weight the difference between its value at two and
its value at one is an invertible scalar on every module. -/
theorem bigJFixed_normal_scalar_iso {Z : Scheme.{0}} (p : Z ⟶ S) (M : Z.Modules)
    (b : ℤ) (hb : b ≠ 0) :
    IsIso (Scheme.Modules.globalSectionsSmul M
      (p.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ b))) - 𝟙 M) := by
  have h2pow : ∀ b : ℤ, b ≠ 0 → (2 : ℂ) ^ b ≠ 1 := by
    intro b hb h
    have hnorm : (2 : ℝ) ^ b = 1 := by
      have h1 : ‖(2 : ℂ) ^ b‖ = 1 := by rw [h]; exact norm_one
      rw [norm_zpow] at h1
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2n] at h1
      exact h1
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · have hle : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [hnorm] at hle
      norm_num at hle
    · have hle : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ b :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [hnorm] at hle
      norm_num at hle
  let a := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
  have hunit := ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h2pow b hb))).map a.hom).map p.appTop.hom
  have eq : Scheme.Modules.globalSectionsSmul M (p.appTop (a ((2 : ℂ) ^ b))) - 𝟙 M =
      Scheme.Modules.globalSectionsSmul M (p.appTop (a ((2 : ℂ) ^ b - 1))) := by
    apply sub_eq_iff_eq_add.mpr
    rw [← Scheme.Modules.globalSectionsSmul_one M, ← Scheme.Modules.globalSectionsSmul_add]
    simp only [map_sub, map_one, sub_add_cancel]
  rw [eq]
  exact Scheme.Modules.isIso_globalSectionsSmul_units M hunit.unit

/-- An action diagonalized by a coproduct with no zero weight differs
from the identity by an isomorphism at the torus point two. -/
theorem bigJFixed_normal_diagonal {Z : Scheme.{0}} (p : Z ⟶ S) (M : Z.Modules)
    (X : ℤ → Z.Modules) (j : ∀ b, X b ⟶ M) (hj : IsIso (Sigma.desc j))
    (hz : IsZero (X 0)) (a e : (Scheme.Modules.pullback (𝟙 Z)).obj M ⟶ M)
    (ha : ∀ b, (Scheme.Modules.pullback (𝟙 Z)).map (j b) ≫ a =
      (Scheme.Modules.pullbackId Z).hom.app (X b) ≫ j b ≫ Scheme.Modules.globalSectionsSmul M
        (p.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ b))))
    (he : ∀ b, (Scheme.Modules.pullback (𝟙 Z)).map (j b) ≫ e =
      (Scheme.Modules.pullbackId Z).hom.app (X b) ≫ j b) : IsIso (a - e) := by
  let u := (Scheme.Modules.pullbackId Z).inv
  let g (b : ℤ) := Scheme.Modules.globalSectionsSmul (X b)
    (p.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ b))) - 𝟙 (X b)
  have hg (b : ℤ) : IsIso (g b) := by
    by_cases hb : b = 0
    · subst b
      exact ⟨𝟙 _,hz.eq_of_src _ _,hz.eq_of_src _ _⟩
    exact bigJFixed_normal_scalar_iso p (X b) b hb
  have eq : Sigma.desc j ≫ u.app M ≫ (a - e) = Limits.Sigma.map g ≫ Sigma.desc j := by
    apply Sigma.hom_ext
    intro b
    rw [Sigma.ι_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_desc]
    have nat : j b ≫ u.app M = u.app (X b) ≫ (Scheme.Modules.pullback (𝟙 Z)).map (j b) :=
      u.naturality (j b)
    rw [← Category.assoc, nat, Category.assoc, Preadditive.comp_sub _ a e, ha, he]
    simp only [u, g, Preadditive.comp_sub, Iso.inv_hom_id_app_assoc,
      Preadditive.sub_comp, Category.id_comp, Scheme.Modules.globalSectionsSmul_naturality]
  have h : IsIso (Sigma.desc j ≫ u.app M ≫ (a - e)) := by rw [eq]; infer_instance
  have h' := IsIso.of_isIso_comp_left (Sigma.desc j) (u.app M ≫ (a - e))
  exact IsIso.of_isIso_comp_left (u.app M) (a - e)

end HodgeAtoms
