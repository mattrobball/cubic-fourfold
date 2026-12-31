module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_form
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)
local notation "value" j:arg T:arg u:arg x:arg =>
  normalConeSectionValue j T u (Scheme.Modules.Hom.app (Scheme.Hom.conormalObjIsoPullbackKer j).inv ⊤
    (Scheme.Hom.pullbackSections j (Scheme.Hom.ker j).sheaf ⊤
      ((Scheme.Hom.ker j).sectionMk (Subtype.val x)
        ((Scheme.IdealSheafData.sections_eq_ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩).ge
          ((pow_one (IT j)).le (Subtype.property x))))))
set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous normal cone lift on the polynomial chart, retaining the
horizontal conormal functional and prescribing the vertical values. -/
theorem coneSpecialization_zeroCoordinates {Z Q : Scheme.{0}} [IsAffine Q] [IsAffine Z]
    (i : Z ⟶ Q) [AlgebraicGeometry.IsClosedImmersion i] {σ : Type} [Fintype σ] :
    let R := Γ(Q, ⊤)
    let S := CommRingCat.of (MvPolynomial σ R)
    let P := Spec S
    let π := Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := σ) (R := R)))
    let s := Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : σ => 0)))
    ∀ (a : Z ⟶ P) [AlgebraicGeometry.IsClosedImmersion a] (j : Q ⟶ P) (r : P ⟶ Q)
      (_ : j = Q.isoSpec.hom ≫ s) (_ : r = π ≫ Q.isoSpec.inv)
      (_ : a = i ≫ j) (sq : a ≫ r = 𝟙 Z ≫ i)
      (T : Over Z) [IsAffine T.left]
      (c : (Over.map (𝟙 Z)).obj T ⟶ Over.mk i.normalConeToBase) (v : σ → Γ(T.left, ⊤)),
    ∃ (d : T ⟶ Over.mk a.normalConeToBase) (α : σ → ↥((IT a) ^ 1)),
      (∀ l, (α l).val = (Scheme.ΓSpecIso S).inv (MvPolynomial.X l)) ∧
      (∀ l, j.appTop (α l).val = 0) ∧ (∀ l, value a T d (α l) = v l) ∧
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map (𝟙 Z)).obj T)
        (c ≫ (MorphismProperty.Over.forget _ _ Z).map i.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp T.hom (𝟙 Z)).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback T.hom).map (conormalSquareMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv a.conormal T
            (d ≫ (MorphismProperty.Over.forget _ _ Z).map a.normalConeToNormalSheafOver) := by
  intro R S P π s a _ j r hj hr ha sq T _ c v
  let k := (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv
  have hx (x : MvPolynomial σ R) : j.appTop ((Scheme.ΓSpecIso S).inv x) =
      MvPolynomial.eval (fun _ => 0) x := by
    let e := CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : σ => 0))
    have h := Scheme.ΓSpecIso_inv_naturality e
    have eq : (Scheme.ΓSpecIso S).inv ≫ j.appTop = e := by
      erw [hj, Scheme.Hom.comp_appTop, ← Category.assoc, ← h, Category.assoc,
        ← Scheme.isoSpec_inv_appTop Q, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop,
        Category.comp_id]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) x
  have hs (x) : MvPolynomial.eval (fun _ => 0) (k x) = j.appTop x := by
    rw [← hx]; exact congrArg j.appTop (k.symm_apply_apply x)
  have hp (x) : k (r.appTop x) = MvPolynomial.C x := by
    apply k.symm.injective
    rw [RingEquiv.symm_apply_apply, hr, Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.C (σ := σ) (R := R)))).symm) x
  let u : T ⟶ (Over.map (𝟙 Z)).obj T := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ T.hom ≫ 𝟙 _ = _
    simp)
  obtain ⟨d,hh,hv⟩ := coneSpecialization_zeroPoints i a j r ha.symm k hs hp T (u ≫ c) v
  have hzero (l : σ) : j.appTop ((Scheme.ΓSpecIso S).inv (MvPolynomial.X l)) = 0 := by
    rw [hx, MvPolynomial.eval_X]
  let α : σ → ↥((IT a) ^ 1) := fun l => ⟨(Scheme.ΓSpecIso S).inv (MvPolynomial.X l), by
    rw [pow_one, ← Scheme.Hom.ker_appTop_eq_ideal_ker, RingHom.mem_ker, ha, Scheme.Hom.comp_appTop]
    exact (congrArg i.appTop (hzero l)).trans (map_zero i.appTop.hom)⟩
  refine ⟨d,α,fun _ => rfl,hzero,fun l => hv l _ (k.apply_symm_apply _),
    coneSpecialization_zeroForm sq T c d (fun x y hy => (hh x y hy).trans ?_)⟩
  rw [normalConeSectionValue_comp]
  change Scheme.Hom.appTop (𝟙 T.left) _ = _
  rw [Scheme.Hom.id_appTop]
  rfl
end HodgeAtoms.Stack
