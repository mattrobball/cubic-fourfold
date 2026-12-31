module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution.api
import StacksFrontier.Cotangent.Resolution
import StacksFrontier.AlgebraicTopology.SimplicialSet.TrivialKanFibration.SimplicialAbelianGroup
import StacksFrontier.AlgebraicTopology.AlexanderWhitneyDecalage

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false

/-- The standard presheaf polynomial resolution evaluates to a polynomial resolution at every object. -/
@[blueprint "HodgeAtoms.Stack.standardSectionwiseResolution"]
theorem standardSectionwiseResolution {E : Type u} [SmallCategory E]
    {P R : Eᵒᵖ ⥤ CommRingCat.{u}} (b : P ⟶ R) :
    SectionwisePolynomialResolution b (presheafCotangentAugmentedStages b) := by
  rw [sectionwisePolynomialResolution_iff]
  intro U
  let A0 : Type u := ↥(P.obj U)
  let F : Under P ⥤ CommAlgCat.{u} A0 :=
    Under.post ((evaluation _ _).obj U) ⋙ (commAlgCatEquivUnder (P.obj U)).inverse
  let B : CommAlgCat.{u} A0 := F.obj (Under.mk b)
  let Z := presheafCotangentAugmentedStages b
  let W := Z ⋙ Over.post F
  let Psim := W ⋙ Over.forget B
  let ε : Psim ⟶ (SimplicialObject.const (CommAlgCat.{u} A0)).obj B := {
    app n := (W.obj n).hom
    naturality := fun _ _ θ => (Over.w (W.map θ)).trans (Category.comp_id _).symm }
  change Stacks.CommAlgCat.IsResolution (P.obj U) B Psim ε
  -- Polynomiality of every evaluated stage.
  have hpoly : ∀ n : SimplexCategoryᵒᵖ,
      Stacks.CommAlgCat.IsPolynomialAlgebra A0 (Psim.obj n) := by
    intro n
    have hn : n = op (SimplexCategory.mk n.unop.len) := by
      rw [SimplexCategory.mk_len]
    rw [hn]
    let K := Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv P)
      (PresheafPolynomial.homEquiv_natural P)
    let G := K.toComonad
    let X := Under.mk b
    have hstage : ∀ k : ℕ,
        Stacks.CommAlgCat.IsPolynomialAlgebra A0
          (F.obj ((G.resolutionStage (k + 1)).obj X)) := by
      intro k
      induction k with
      | zero =>
          refine ⟨(↥(R.obj U)), ⟨?_⟩⟩
          exact AlgEquiv.ofCommutes (RingEquiv.refl _) (fun _ => rfl)
      | succ k ih =>
          refine ⟨↥(F.obj ((G.resolutionStage (k + 1)).obj X)), ⟨?_⟩⟩
          exact AlgEquiv.ofCommutes (RingEquiv.refl _) (fun _ => rfl)
    exact hstage n.unop.len
  -- The extra degeneracy of the free-forget adjunction gives the trivial Kan fibration.
  let K := Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv P)
    (PresheafPolynomial.homEquiv_natural P)
  let ed := K.resolutionExtraDegeneracy (Under.mk b)
  let evalU : (Eᵒᵖ ⥤ Type u) ⥤ Type u := (evaluation Eᵒᵖ (Type u)).obj U
  let Xset : SimplicialObject.Augmented (Type u) := {
    left := Psim ⋙ forget (CommAlgCat.{u} A0)
    right := (forget (CommAlgCat.{u} A0)).obj B
    hom := Functor.whiskerRight ε (forget (CommAlgCat.{u} A0)) }
  let edX : Xset.ExtraDegeneracy := ed.map evalU
  have hEq := Stacks.CategoryTheory.SimplicialObject.homotopyEquivalences_hom_of_extraDegeneracy
    Xset edX
  let Fcd : CommAlgCat.{u} A0 ⥤ AddCommGrpCat.{u} :=
    forget₂ (CommAlgCat.{u} A0) (AlgCat.{u} A0) ⋙
      forget₂ (AlgCat.{u} A0) (ModuleCat.{u} A0) ⋙
      forget₂ (ModuleCat.{u} A0) AddCommGrpCat.{u}
  let f := Functor.whiskerRight ε Fcd
  have hforget : Functor.whiskerRight f (forget AddCommGrpCat.{u}) =
      Functor.whiskerRight ε (forget (CommAlgCat.{u} A0)) := by
    ext n x
    rfl
  have hqi : QuasiIso ((alternatingFaceMapComplex AddCommGrpCat.{u}).map f) :=
    Stacks.AlgebraicTopology.quasiIso_alternatingFaceMapComplex_map_of_homotopyEquivalences_forget
      f (hforget.symm ▸ hEq)
  have hsurj : ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (f.app n).hom := by
    intro n
    have hsec := edX.section_app_comp_hom_app n
    have hsec_app : ∀ y : (Xset.right : Type u),
        Xset.hom.app n (edX.section_.app n y) = y := by
      intro y
      have h1 := congrArg (fun g : Xset.right ⟶ Xset.right => g y) hsec
      exact h1
    intro y
    refine ⟨edX.section_.app n y, ?_⟩
    change Xset.hom.app n (edX.section_.app n y) = y
    exact hsec_app y
  have htriv :=
    Stacks.CategoryTheory.SimplicialObject.trivialKanFibrations_whiskerRight_forget_of_surjective_of_quasiIso
      f hsurj
  exact ⟨hpoly, hforget ▸ htriv⟩

end HodgeAtoms.Stack
