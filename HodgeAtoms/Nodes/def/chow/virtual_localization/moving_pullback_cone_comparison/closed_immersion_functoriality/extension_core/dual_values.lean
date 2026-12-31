module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_value

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Classical
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A section after base change defines a single semilinear functional on the old dual.
In every frame its values on the dual sections are the coefficients of that section. -/
theorem coneSpecialization_dualValues {T S : Scheme.{0}} (f : S ⟶ T)
    (V : FiniteLocallyFreeSheaf T) (W : FiniteLocallyFreeSheaf S)
    (e : (FiniteLocallyFreeSheaf.pullback f).obj V ≅ W)
    (y : Γ(W.obj, ⊤)) :
    let p := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f V).symm ≫ e.hom.hom
    ∃ v : Γ(V.dual.obj, ⊤) →ₛₗ[f.appTop.hom] Γ(S, ⊤),
      ∀ {ι : Type} [Fintype ι] (b : ι → Γ(V.obj, ⊤)) (r : ι → Γ(S, ⊤)),
        y = ∑ i, r i • p.app ⊤ (Scheme.Hom.pullbackSections f V.obj ⊤ (b i)) →
        ∀ (i : ι) (θ : Γ(V.dual.obj, ⊤)),
          (∀ j, (verticalEvaluation V (b j)).app ⊤ θ = if i = j then (1 : Γ(T, ⊤)) else 0) →
          v θ = r i := by
  intro p
  let q := (dualPullbackIsoOfIso f V W e).hom
  let u := Scheme.Hom.pullbackSections f V.dual.obj ⊤
  let v : Γ(V.dual.obj, ⊤) →ₛₗ[f.appTop.hom] Γ(S, ⊤) :=
    { toFun := fun θ => (verticalEvaluation W y).app ⊤ (q.app ⊤ (u θ))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro a θ
        rw [map_smulₛₗ]
        change (verticalEvaluation W y).app ⊤ (q.app ⊤ (f.appTop a • (show Γ((Scheme.Modules.pullback f).obj V.dual.obj, ⊤) from u θ))) = _
        rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
        }
  refine ⟨v, ?_⟩
  intro ι _ b r hy i θ hd
  let θ' := q.app ⊤ (u θ)
  let s := fun j => p.app ⊤ (Scheme.Hom.pullbackSections f V.obj ⊤ (b j))
  have h (j : ι) : (verticalEvaluation W (s j)).app ⊤ θ' =
      if i = j then (1 : Γ(S, ⊤)) else 0 := by
    have eq := verticalEvaluation_baseChange f V W e (b j) (s j) rfl
    change (q ≫ verticalEvaluation W (s j)).app ⊤ (u θ) = _
    unfold q u
    rw [← eq, Scheme.Modules.Hom.comp_app]
    change (Scheme.Modules.pullbackObjUnitIso f).hom.app (f ⁻¹ᵁ ⊤)
      (((Scheme.Modules.pullback f).map (verticalEvaluation V (b j))).app (f ⁻¹ᵁ ⊤)
        (Scheme.Hom.pullbackSections f V.dual.obj ⊤ θ)) = _
    rw [Scheme.Hom.pullbackSections_naturality]
    have hw := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε f ⊤
      ((verticalEvaluation V (b j)).app ⊤ θ)
    simp only [Scheme.Modules.sectionsFunctor_ε] at hw
    refine hw.trans ?_
    rw [hd]
    split
    · exact map_one f.appTop.hom
    · exact map_zero f.appTop.hom
  change (verticalEvaluation W y).app ⊤ θ' = _
  rw [verticalEvaluation_apply, hy, map_sum]
  simp only [Scheme.Modules.Hom.app_smul]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j _ hj
    have e₀ := h j
    rw [verticalEvaluation_apply, ite_eq_right (Ne.symm hj)] at e₀
    exact (congrArg (r j • ·) e₀).trans (smul_zero _)
  · simp
  · have e₁ := h i
    rw [verticalEvaluation_apply, ite_eq_left rfl] at e₁
    exact (congrArg (r i * ·) e₁).trans (mul_one _)

end HodgeAtoms.Stack
