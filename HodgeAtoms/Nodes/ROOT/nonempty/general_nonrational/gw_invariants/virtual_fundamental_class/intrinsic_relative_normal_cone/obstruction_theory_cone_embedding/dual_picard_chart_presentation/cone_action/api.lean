module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_translation_action
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_translation_action
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vector_bundle_translation_quotient
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.CartesianMonoidalCategory
open scoped MonoidalCategory AddMonObj MonObj

namespace HodgeAtoms

/-- In bundle coordinates the cone action is translation through the differential. -/
theorem dualPicardChartCone_action_iff {U : Scheme.{0}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual).obj) :
    let A := vectorBundleTranslationAction d
    let G := A.1.X
    let P := A.2.X
    let B := dualPicardChartSymmetricConeAlgebra
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual) hD
    let C := Over.mk (gradedConeProj B)
    let e : C ≅ P := dualPicardChartConeSchemeTotalSpaceOverIso F₁ hD
    let _hG : GrpObj G := A.1.grp
    let _hP : ModObj G P := A.2.mod
    let _hGa : AddGrpObj G := addGrpObjTotalSpaceScheme F₀
    let _hC : AddModObj G C := dualPicardChartTranslationConeAddModObj d hD
    ∀ (T : Over U) (x y : T ⟶ C) (g : T ⟶ G),
      g +ᵥ x = y ↔ y ≫ e.hom = lift g (x ≫ e.hom) ≫ γ[G,P] := by
  intro A G P B C e hG hP hG' hC T x y g
  rw [← cancel_mono e.hom, eq_comm, Hom.vadd_def]
  suffices h : (lift g x ≫ AddModObj.vadd (M := G) (X := C)) ≫ e.hom =
      lift g (x ≫ e.hom) ≫ γ[G,P] by rw [h]
  change (lift g x ≫ ((𝟙 G) ⊗ₘ e.hom) ≫
    ((𝟙 G) ⊗ₘ (𝟙 P)) ≫ γ[G,P] ≫ 𝟙 P ≫ e.inv) ≫ e.hom = _
  simp

end HodgeAtoms
