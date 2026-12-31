module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power.api

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

/-- The complex de Rham comparison intertwines the scalar-extended left wedge with left cup. -/
@[blueprint "complexified_de_rham_wedge_comparison"]
theorem complexifiedDeRhamWedge_comparison
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (p q : ℕ) :
    letI : IsManifold 𝓘(ℝ, E) 2 Y := IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
    ∀ (a : TauCeti.deRhamCohomology 𝓘(ℝ, E) Y p)
      (b : TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) Y q),
      complexDeRhamComparison 𝓘(ℝ, E) Y (p + q) (complexifiedDeRhamWedge p q a b) =
        (TopCat.of Y).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl
          (complexDeRhamComparison 𝓘(ℝ, E) Y p
            (TauCeti.complexDeRhamCohomology.ofReal 𝓘(ℝ, E) p a))
          (complexDeRhamComparison 𝓘(ℝ, E) Y q b) := by
  intro a b
  let _ : IsManifold 𝓘(ℝ, E) 2 Y := IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
  let I := 𝓘(ℝ, E)
  let cmp := complexDeRhamComparison I Y
  let inc := TauCeti.complexDeRhamCohomology.ofReal I (M := Y)
  let cup := (TopCat.of Y).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl
  have realCase (x : TauCeti.deRhamCohomology I Y p) (y : TauCeti.deRhamCohomology I Y q) :
      cmp (p + q) (inc (p + q) (TauCeti.deRhamCohomology.wedge I Y p q x y)) =
        cup (cmp p (inc p x)) (cmp q (inc q y)) := by
    obtain ⟨α, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I p x
    obtain ⟨β, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I q y
    let γ : TauCeti.closedForms I Y (p + q) :=
      ⟨_, TauCeti.SmoothForm.wedge_mem_closedForms α.property β.property⟩
    have he : (TauCeti.closedForms.ofReal I γ).val =
        TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (TauCeti.closedForms.ofReal I α).val (TauCeti.closedForms.ofReal I β).val := by
      simp only [TauCeti.closedForms.coe_ofReal]
      change TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM (TauCeti.SmoothForm.wedge α.val β.val) =
        TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM α.val)
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM β.val)
      have hm : (ContinuousLinearMap.postcomp ℝ Complex.ofRealCLM).comp
            (ContinuousLinearMap.mul ℝ ℝ) =
          (ContinuousLinearMap.mul ℝ ℂ).bilinearComp Complex.ofRealCLM Complex.ofRealCLM := by
        apply ContinuousLinearMap.ext
        intro r
        apply ContinuousLinearMap.ext
        intro s
        exact Complex.ofReal_mul r s
      rw [TauCeti.SmoothForm.wedge_def, TauCeti.SmoothForm.mapCoeff_wedgeWith_eq_postcomp,
        TauCeti.SmoothForm.mapCoeff_wedgeWith_mapCoeff, hm]
    have hc := (TauCeti.closedForms.ofReal I γ).property
    rw [he] at hc
    have hcup := deRhamCupEq (E := E) Y p q
      (TauCeti.closedForms.ofReal I α) (TauCeti.closedForms.ofReal I β) hc
    rw [deRhamClassMap_eq, deRhamClassMap_eq, deRhamClassMap_eq] at hcup
    dsimp only [inc]
    rw [TauCeti.deRhamCohomology.wedge_mk, TauCeti.complexDeRhamCohomology.ofReal_mk,
      TauCeti.complexDeRhamCohomology.ofReal_mk, TauCeti.complexDeRhamCohomology.ofReal_mk]
    refine Eq.trans (congrArg (fun z => cmp (p + q)
      (TauCeti.complexDeRhamCohomology.mk I (p + q) z)) ?_) hcup
    exact Subtype.ext he
  let eqQ := TauCeti.complexDeRhamCohomology.complexificationEquiv I (M := Y) q
  let left := (cmp (p + q)).comp (complexifiedDeRhamWedge p q a)
  let right := (cup (cmp p (inc p a))).comp (cmp q)
  have hs : left.comp eqQ.toLinearMap = right.comp eqQ.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z y
    dsimp only [left, right, eqQ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [complexifiedDeRhamWedge_tmul, TauCeti.complexDeRhamCohomology.complexificationEquiv_tmul,
      map_smul, map_smul, map_smul]
    exact congrArg (z • ·) (realCase a y)
  obtain ⟨v, rfl⟩ := eqQ.surjective b
  exact DFunLike.congr_fun hs v

end HodgeAtoms
