module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})
  (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
  (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i))

/-- In degree `0` the identification of the signed dual of a two-term complex with the two-term
complex of the transpose is the canonical identification of terms. -/
theorem sheafCochainDualTwoTermIso_hom_f_zero :
    let transpose := (pre (P.d (-1) 0)).app (SheafOfModules.unit (ringCatSheaf R))
    let d₀ : ((sheafCochainDual R).obj (op P)).X 0 ≅
        (ihom (P.X 0)).obj (SheafOfModules.unit (ringCatSheaf R)) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 0
    (sheafCochainDualTwoTermIso R P hP).hom.f 0 =
      d₀.hom ≫ (doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
        transpose (by decide)).inv := by
  intro transpose d₀
  refine Eq.trans (b := (CochainComplex.alternatingDifferentialIso _).inv.f 0 ≫
    (doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) transpose (by decide)).inv) rfl ?_
  refine congrArg (· ≫ _) ((CochainComplex.alternatingDifferentialIso_inv_f _ 0).trans ?_)
  exact one_smul ℤ _

/-- In degree `1` the identification of the signed dual of a two-term complex with the two-term
complex of the transpose is minus the canonical identification of terms. -/
theorem sheafCochainDualTwoTermIso_hom_f_one :
    let transpose := (pre (P.d (-1) 0)).app (SheafOfModules.unit (ringCatSheaf R))
    let d₁ : ((sheafCochainDual R).obj (op P)).X 1 ≅
        (ihom (P.X (-1))).obj (SheafOfModules.unit (ringCatSheaf R)) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    (sheafCochainDualTwoTermIso R P hP).hom.f 1 =
      -(d₁.hom ≫ (doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
        transpose (by decide) (by decide)).inv) := by
  intro transpose d₁
  refine Eq.trans (b := (CochainComplex.alternatingDifferentialIso _).inv.f 1 ≫
    (doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) transpose
      (by decide) (by decide)).inv) rfl ?_
  rw [← Preadditive.neg_comp]
  refine congrArg (· ≫ _) ((CochainComplex.alternatingDifferentialIso_inv_f _ 1).trans ?_)
  exact neg_one_zsmul _

end HodgeAtoms
