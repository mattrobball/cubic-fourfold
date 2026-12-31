module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization.pullback_local_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization.tensor_power_trivialization
public import HodgeAtoms.Nodes.def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules

universe u

/-- A section is represented canonically by its morphism from the actual unit module via
SheafOfModules.unitHomEquiv. The two imported lemmas give the pullback generator and then the
sectionwise tensor-power formula on every open of the inverse-image chart. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization"]
theorem «ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization»
    {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules)
    (s : E.sections) (V : Y.Opens) :
    let sTop : Γ(E, ⊤) := s.val (Opposite.op (⊤ : Y.Opens))
    let H : X.Modules := (Modules.pullback f).obj E
    let h : Γ(H, ⊤) :=
      ((Modules.pullbackPushforwardAdjunction f).unit.app E).app ⊤ sTop
    let U : X.Opens := f ⁻¹ᵁ V
    let i := V.ι
    let j := U.ι
    let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    let OV : V.toScheme.Modules := SheafOfModules.unit V.toScheme.ringCatSheaf
    let φ : OY ⟶ E := (SheafOfModules.unitHomEquiv E).symm s
    let φV : OV ⟶ (Modules.restrictFunctor i).obj E :=
      (Modules.restrictUnitIso i).inv ≫ (Modules.restrictFunctor i).map φ
    let OU : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
    let hU : Γ((Modules.restrictFunctor j).obj H, ⊤) :=
      (((Modules.pullback f).obj E).restrictAppIso j ⊤).inv
        (((Modules.pullback f).obj E).presheaf.map
          (homOfLE (show j ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top)).op h)
    let tensorPower : ℕ → X.Modules :=
      Nat.rec (SheafOfModules.unit X.ringCatSheaf)
        (fun _ G =>
          («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
            X G H).1)
    let tensorSection : ∀ n, Γ(tensorPower n, ⊤) :=
      Nat.rec
        (Scheme.Modules.Hom.app (𝟙 (SheafOfModules.unit X.ringCatSheaf)) ⊤
          (1 : Γ(X, ⊤)))
        (fun n hn =>
          («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
            X (tensorPower n) H).2 ⊤ hn h)
    IsIso φV →
      (∃ ψ : OU ⟶ (Modules.restrictFunctor j).obj H,
        ψ.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU) ∧
      (∀ ψ' : OU ⟶ (Modules.restrictFunctor j).obj H,
        ψ'.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU → IsIso ψ') ∧
      ∀ n : ℕ, ∀ F : X.Modules,
        ∃ Φ : (Modules.restrictFunctor j).obj F ⟶
            (Modules.restrictFunctor j).obj
              ((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
                X F (tensorPower n)).1),
          (∀ (W : U.toScheme.Opens)
            (u : Γ((Modules.restrictFunctor j).obj F, W)),
            Φ.app W u =
              (((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
                  X F (tensorPower n)).1).restrictAppIso j W).inv
                ((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
                    X F (tensorPower n)).2 (j ''ᵁ W)
                  ((F.restrictAppIso j W).hom u)
                  ((tensorPower n).presheaf.map
                    (homOfLE (show j ''ᵁ W ≤ ⊤ from le_top)).op
                    (tensorSection n)))) ∧ IsIso Φ := by
  let sTop : Γ(E, ⊤) := s.val (Opposite.op (⊤ : Y.Opens))
  let H : X.Modules := (Modules.pullback f).obj E
  let h : Γ(H, ⊤) :=
    ((Modules.pullbackPushforwardAdjunction f).unit.app E).app ⊤ sTop
  let U : X.Opens := f ⁻¹ᵁ V
  let i := V.ι
  let j := U.ι
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let OV : V.toScheme.Modules := SheafOfModules.unit V.toScheme.ringCatSheaf
  let φ : OY ⟶ E := (SheafOfModules.unitHomEquiv E).symm s
  let φV : OV ⟶ (Modules.restrictFunctor i).obj E :=
    (Modules.restrictUnitIso i).inv ≫ (Modules.restrictFunctor i).map φ
  let sV : Γ((Modules.restrictFunctor i).obj E, ⊤) :=
    φV.app ⊤ (1 : Γ(V.toScheme, ⊤))
  let OU : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
  let hU : Γ((Modules.restrictFunctor j).obj H, ⊤) :=
    (((Modules.pullback f).obj E).restrictAppIso j ⊤).inv
      (((Modules.pullback f).obj E).presheaf.map
        (homOfLE (show j ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top)).op h)
  let tensorPower : ℕ → X.Modules :=
    Nat.rec (SheafOfModules.unit X.ringCatSheaf)
      (fun _ G =>
        («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
          X G H).1)
  let tensorSection : ∀ n, Γ(tensorPower n, ⊤) :=
    Nat.rec
      (Scheme.Modules.Hom.app (𝟙 (SheafOfModules.unit X.ringCatSheaf)) ⊤
        (1 : Γ(X, ⊤)))
      (fun n hn =>
        («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
          X (tensorPower n) H).2 ⊤ hn h)
  change IsIso φV →
    (∃ ψ : OU ⟶ (Modules.restrictFunctor j).obj H,
      ψ.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU) ∧
    (∀ ψ' : OU ⟶ (Modules.restrictFunctor j).obj H,
      ψ'.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU → IsIso ψ') ∧
    ∀ n : ℕ, ∀ F : X.Modules,
      ∃ Φ : (Modules.restrictFunctor j).obj F ⟶
          (Modules.restrictFunctor j).obj
            ((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
              X F (tensorPower n)).1),
        (∀ (W : U.toScheme.Opens)
          (u : Γ((Modules.restrictFunctor j).obj F, W)),
          Φ.app W u =
            (((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
                X F (tensorPower n)).1).restrictAppIso j W).inv
              ((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
                  X F (tensorPower n)).2 (j ''ᵁ W)
                ((F.restrictAppIso j W).hom u)
                ((tensorPower n).presheaf.map
                  (homOfLE (show j ''ᵁ W ≤ ⊤ from le_top)).op
                  (tensorSection n)))) ∧ IsIso Φ
  intro hφVIso
  have hφ1 : φ.app ⊤ (1 : Γ(Y, ⊤)) = sTop := by
    have hunit :
        ((SheafOfModules.unitHomEquiv E) φ).val (Opposite.op (⊤ : Y.Opens)) = sTop := by
      change
        ((SheafOfModules.unitHomEquiv E)
          ((SheafOfModules.unitHomEquiv E).symm s)).val
            (Opposite.op (⊤ : Y.Opens)) = s.val (Opposite.op (⊤ : Y.Opens))
      exact congrArg
        (fun t : E.sections => t.val (Opposite.op (⊤ : Y.Opens)))
        ((SheafOfModules.unitHomEquiv E).apply_symm_apply s)
    exact (SheafOfModules.unitHomEquiv_apply_coe E φ (Opposite.op (⊤ : Y.Opens))).symm.trans hunit
  have hlocal :=
    («ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization.pullback_local_generator»
      f E φ V) (show
        (∃ φ' : OV ⟶ (Modules.restrictFunctor i).obj E,
          φ'.app ⊤ (1 : Γ(V.toScheme, ⊤)) = sV ∧ IsIso φ') from
        ⟨φV, rfl, hφVIso⟩)
  have hlocal' :
      (∃ ψ : OU ⟶ (Modules.restrictFunctor j).obj H,
        ψ.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU) ∧
      ∀ ψ' : OU ⟶ (Modules.restrictFunctor j).obj H,
        ψ'.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU → IsIso ψ' := by
    simpa [h, hU, hφ1] using hlocal
  obtain ⟨ψ, hψ⟩ := hlocal'.1
  have hψIso : IsIso ψ := hlocal'.2 ψ hψ
  have hpower :=
    («ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization.tensor_power_trivialization»
      f E sTop V) (show
        ∃ ψ : OU ⟶ (Modules.restrictFunctor j).obj H,
          ψ.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU ∧ IsIso ψ from
        ⟨ψ, hψ, hψIso⟩)
  exact ⟨hlocal'.1, hlocal'.2, hpower⟩
