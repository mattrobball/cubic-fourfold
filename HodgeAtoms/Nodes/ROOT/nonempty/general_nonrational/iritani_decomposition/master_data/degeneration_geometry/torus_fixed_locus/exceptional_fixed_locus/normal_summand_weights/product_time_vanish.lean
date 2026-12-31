module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
namespace HodgeAtoms

theorem productTimeVanishGeneral {C Y B Q : Scheme.{0}} (j : C ⟶ Y) [IsClosedImmersion j]
    (q : Y ⟶ Q) (f : C ⟶ B) (z : B ⟶ Q) (he : j ≫ q = f ≫ z)
    (U : Q.Opens) (r : Γ(Q, U)) (hz : ⊤ ≤ z ⁻¹ᵁ U) (hr : z.appLE U ⊤ hz r = 0) :
    ⊤ ≤ j ⁻¹ᵁ (q ⁻¹ᵁ U) ∧ q.app U r ∈ j.ker.sections (q ⁻¹ᵁ U) := by
  have hh : ⊤ ≤ (f ≫ z) ⁻¹ᵁ U :=
    (show ⊤ ≤ f ⁻¹ᵁ ⊤ from le_top).trans ((TopologicalSpace.Opens.map f.base).map (homOfLE hz)).le
  constructor
  · change ⊤ ≤ (j ≫ q) ⁻¹ᵁ U
    rw [he]
    exact hh
  · rw [Scheme.Hom.mem_ker_sections_iff]
    let W := (j ≫ q) ⁻¹ᵁ U
    have hm : W ≤ (f ≫ z) ⁻¹ᵁ U := le_top.trans hh
    have hc : (j ≫ q).appLE U W le_rfl r = f.appLE ⊤ W le_top (z.appLE U ⊤ hz r) := by
      erw [Stacks.AlgebraicGeometry.Scheme.Hom.appLE_congr_hom he _ _ _ hm,
        ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
    rw [hr, map_zero, Scheme.Hom.appLE_eq_app] at hc
    exact hc

end HodgeAtoms
