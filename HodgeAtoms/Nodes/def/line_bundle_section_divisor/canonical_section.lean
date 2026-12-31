module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.CanonicalSection
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace HodgeAtoms.OfflineLineSectionDivisor

/-- The section divisor of the canonical section of `𝒪_X(C)` is the Weil divisor of `C`. -/
@[blueprint "section_divisor_canonical_section"]
theorem lineBundleSectionDivisor_canonicalSection
    {k : ℕ} {X : Over (Spec ↧ℂ)}
    [IsProjective X.hom] [SmoothOfRelativeDimension (k + 1) X.hom]
    [ConnectedSpace X.left] [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsNoetherian X.left]
    (C : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X.left) (hC : C.IsEffective)
    (hs : hC.canonicalSection ≠ 0) :
    lineBundleSectionDivisor (d := k + 1) C.sheaf hC.canonicalSection hs = C.toWeilDivisor := by
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := k + 1) (f := X.hom)
  let : ∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x) := fun x =>
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.hom x
  apply WeilDivisor.ext
  intro y
  obtain ⟨V, t, hyV⟩ := Scheme.Modules.exists_mem_trivialization C.sheaf (y : X.left)
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  obtain ⟨f, hf⟩ := C.exists_isLocalEquationAt (y : X.left)
  obtain ⟨U, hyU, hU⟩ := isLocalEquationAt_iff.mp hf
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  let W : X.left.Opens := U ⊓ V
  have hyW : (y : X.left) ∈ W := ⟨hyU, hyV⟩
  have : Nonempty W := ⟨⟨y, hyW⟩⟩
  let i : W ⟶ V := homOfLE inf_le_right
  let j : V ⟶ ⊤ := homOfLE le_top
  let sV := C.sheaf.presheaf.map j.op hC.canonicalSection
  let sW := C.sheaf.presheaf.map (homOfLE le_top : W ⟶ ⊤).op hC.canonicalSection
  let r := Scheme.Modules.trivializationCoordinate C.sheaf t i sW
  let rV := Scheme.Modules.trivializationCoordinate C.sheaf t (𝟙 V) sV
  have hcoord : r = X.left.presheaf.map i.op rV := by
    have hj : i ≫ j = (homOfLE le_top : W ⟶ ⊤) := Subsingleton.elim _ _
    have hsW : sW = C.sheaf.presheaf.map i.op sV := by
      dsimp only [sV, sW]
      rw [← hj, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    have h := Scheme.Modules.trivializationCoordinate_map C.sheaf t (𝟙 V) i sV
    rw [Category.comp_id] at h
    simpa only [r, rV, hsW] using h
  have hrestrict : X.left.germToFunctionField W r = X.left.germToFunctionField V rV := by
    rw [hcoord, ← X.left.algebraMap_germ_eq_germToFunctionField hyW,
      ← X.left.algebraMap_germ_eq_germToFunctionField hyV, X.left.presheaf.germ_res_apply]
  let g := C.sheaf.presheaf.map i.op (Scheme.Modules.trivializationGenerator C.sheaf t)
  let G := TauCeti.AlgebraicGeometry.Scheme.rationalFunctionsEquiv W
  let aG := G (Scheme.Modules.Hom.app C.sheafι W g)
  have hscalar (u : Γ(C.sheaf, W)) :
      G (Scheme.Modules.Hom.app C.sheafι W u) =
        X.left.germToFunctionField W (Scheme.Modules.trivializationCoordinate C.sheaf t i u) * aG := by
    conv_lhs =>
      rw [Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator C.sheaf t i u]
    rw [Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hg := C.sheafι_app_mem W g
  obtain ⟨a, ha⟩ := (mem_sections_iff_of_rationalUnitClass_eq inf_le_left hU).mp hg
  change X.left.germToFunctionField W a = (f : X.left.functionField) * aG at ha
  let z := G.symm ((↑(f⁻¹) : X.left.functionField))
  have hz : z ∈ C.sections W := by
    refine (mem_sections_iff_of_rationalUnitClass_eq inf_le_left hU).mpr ⟨1, ?_⟩
    rw [map_one, show G z = _ from G.apply_symm_apply _, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let b := Scheme.Modules.trivializationCoordinate C.sheaf t i (sectionMk z hz)
  have hb : (↑(f⁻¹) : X.left.functionField) = X.left.germToFunctionField W b * aG := by
    have h := hscalar (sectionMk z hz)
    rw [sheafι_app_sectionMk, show G z = _ from G.apply_symm_apply _] at h
    exact h
  have hr : (1 : X.left.functionField) = X.left.germToFunctionField W r * aG :=
    (hC.rationalFunctionsEquiv_sheafι_app_map_canonicalSection W).symm.trans (hscalar sW)
  have hab : X.left.germToFunctionField W a * X.left.germToFunctionField W b = 1 := by
    calc
      _ = (f : X.left.functionField) * (X.left.germToFunctionField W b * aG) := by
        rw [ha]
        ac_rfl
      _ = 1 := by rw [← hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hane : X.left.germToFunctionField W a ≠ 0 := by
    intro h
    rw [h, zero_mul] at hab
    exact zero_ne_one hab
  have hbne : X.left.germToFunctionField W b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hab
    exact zero_ne_one hab
  have hb0 : X.left.ord (X.left.germToFunctionField W b) y = 0 := by
    have hna : 0 ≤ X.left.ord (X.left.germToFunctionField W a) y :=
      TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_nonneg a hyW
    have hnb : 0 ≤ X.left.ord (X.left.germToFunctionField W b) y :=
      TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_nonneg b hyW
    have hsum := congrFun (congrArg X.left.ord hab) (y : X.left)
    rw [X.left.ord_mul hane hbne, X.left.ord_one, Pi.zero_apply] at hsum
    omega
  have hr_eq : X.left.germToFunctionField W r =
      (f : X.left.functionField) * X.left.germToFunctionField W b := by
    have hg_ne : aG ≠ 0 := by
      intro h
      rw [h, mul_zero] at hr
      exact one_ne_zero hr
    apply mul_right_cancel₀ hg_ne
    rw [← hr, mul_assoc, ← hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc :=
    (lineBundleSectionDivisor_coeff (k := k) C.sheaf hC.canonicalSection hs V t V t y hyV hyV).1
  change _ = X.left.ord (X.left.germToFunctionField V rV) y at hc
  rw [hc, ← hrestrict, hr_eq, X.left.ord_mul (Units.ne_zero f) hbne, hb0, add_zero,
    coeff_toWeilDivisor_eq_ord C y hyU f hU]

end HodgeAtoms.OfflineLineSectionDivisor
