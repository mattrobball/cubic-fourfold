module
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.Analysis.Complex.Basic

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- Values of the rank-one characters at two act naturally on modules,
with every difference for distinct weights invertible. -/
theorem bigJFixed_scalar_separation {D : Scheme.{0}} (p : D ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ s : (Fin 1 →₀ ℤ) → (𝟭 D.Modules ⟶ 𝟭 D.Modules),
      (∀ b M, (s b).app M = Scheme.Modules.globalSectionsSmul M
        (p.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ (b 0))))) ∧
      (∀ M, (s 0).app M = 𝟙 M) ∧
      ∀ b c, b ≠ c → ∀ M, IsIso ((s b).app M - (s c).app M) := by
  let a := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
  let v (b : Fin 1 →₀ ℤ) := (2 : ℂ) ^ (b 0)
  let s (b : Fin 1 →₀ ℤ) : 𝟭 D.Modules ⟶ 𝟭 D.Modules :=
    { app := fun M => Scheme.Modules.globalSectionsSmul M (p.appTop (a (v b)))
      naturality := fun _ _ f => (Scheme.Modules.globalSectionsSmul_naturality f _).symm }
  refine ⟨s, fun _ _ => rfl, ?_, ?_⟩
  · intro M
    change Scheme.Modules.globalSectionsSmul M (p.appTop (a (v 0))) = 𝟙 M
    simp [v, Scheme.Modules.globalSectionsSmul_one]
  intro b c h M
  have hv : v b ≠ v c := by
    intro he
    have hr : (2 : ℝ) ^ (b 0) = (2 : ℝ) ^ (c 0) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using he
    have h0 := (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective hr
    exact h (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact h0)
  have hu := ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hv)).map a.hom).map p.appTop.hom
  have eq : (s b).app M - (s c).app M =
      Scheme.Modules.globalSectionsSmul M (p.appTop (a (v b - v c))) := by
    apply sub_eq_iff_eq_add.mpr
    change Scheme.Modules.globalSectionsSmul M (p.appTop (a (v b))) =
      _ + Scheme.Modules.globalSectionsSmul M (p.appTop (a (v c)))
    rw [← Scheme.Modules.globalSectionsSmul_add]
    simp only [map_sub, sub_add_cancel]
  rw [eq]
  exact Scheme.Modules.isIso_globalSectionsSmul_units M hu.unit

end HodgeAtoms
