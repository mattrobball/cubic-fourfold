module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child1
import all HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child1

public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The integer inclusion sends the sheafified constant section of an integer to the corresponding
constant smooth complex-valued function. -/
@[blueprint "HodgeAtoms.smoothIntegerInclusion_apply"]
theorem smoothIntegerInclusion_apply
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (U : Opens M) (n : ℤ) (x : U) :
    ((Additive.toMul ((smoothIntegerInclusion d M).hom.app (op U)
      ((toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of ℤ))).app (op U) n))).1 x : ℂ) =
        (n : ℂ) := by
  let J := Opens.grothendieckTopology (TopCat.of M)
  let A := AddCommGrpCat.of ℤ
  let Zpre := (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj A
  let B := smoothSheafAddCommGroup (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ
  let Z := (constantSheaf J AddCommGrpCat).obj A
  let adj := constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal
  let φ := (adj.homEquiv A B) (smoothIntegerInclusion d M)
  have hφ : φ.hom n = Additive.ofMul (ContMDiffMap.const (n : ℂ)) := by
    set_option backward.isDefEq.respectTransparency false in
    unfold φ smoothIntegerInclusion
    rw [Equiv.apply_symm_apply]
    rfl
  have hEq : φ = adj.unit.app A ≫
      ((sheafSections J AddCommGrpCat).obj (op (⊤_ (Opens (TopCat.of M))))).map
        (smoothIntegerInclusion d M) := by
    simpa [φ] using Adjunction.homEquiv_apply adj A B (smoothIntegerInclusion d M)
  have hunit : adj.unit.app A = (toSheafify J Zpre).app
      (op (⊤_ (Opens (TopCat.of M)))) := by
    simp only [adj, A, constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
      sheafificationAdjunction_unit_app]
    rfl
  have htop : (smoothIntegerInclusion d M).hom.app
      (op (⊤_ (Opens (TopCat.of M))))
      ((toSheafify J Zpre).app (op (⊤_ (Opens (TopCat.of M)))) n) = φ.hom n := by
    rw [hEq, hunit, ConcreteCategory.comp_apply]
    rfl
  have hid : (ConcreteCategory.hom (Zpre.map (Limits.terminal.from U).op)) n = n := rfl
  have hη := (toSheafify J Zpre).naturality (Limits.terminal.from U).op
  have hshift : (ConcreteCategory.hom ((toSheafify J Zpre).app (op U))) n =
      (ConcreteCategory.hom (Z.obj.map (Limits.terminal.from U).op))
        ((ConcreteCategory.hom ((toSheafify J Zpre).app
          (op (⊤_ (Opens (TopCat.of M)))))) n) := by
    have hη' := congrArg
      (fun m : A ⟶ Z.obj.obj (op U) => (ConcreteCategory.hom m) n) hη
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hη'
    exact hid ▸ hη'
  have hnat := (smoothIntegerInclusion d M).hom.naturality (Limits.terminal.from U).op
  have hpush := congrArg
    (fun m : Z.obj.obj (op (⊤_ (Opens (TopCat.of M)))) ⟶ B.obj.obj (op U) =>
      m.hom (((toSheafify J Zpre).app (op (⊤_ (Opens (TopCat.of M))))).hom n)) hnat
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hpush
  rw [← hshift] at hpush
  rw [htop, hφ] at hpush
  have hval := congrArg (fun s => (Additive.toMul s).1 x) hpush
  convert hval using 1
  rfl

end HodgeAtoms
