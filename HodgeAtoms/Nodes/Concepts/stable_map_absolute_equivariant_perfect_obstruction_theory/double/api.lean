module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation
import all HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism
import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation.api

public section
open CategoryTheory TauCeti.AlgebraicGeometry HomologicalComplex
namespace HodgeAtoms.Stack
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Recover the original two-term presentation after marking the packaged theory. -/
theorem twoTermPresentation_of_double
    {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (A : RelativeDmCotangentPresentation f)
    {K : DerivedCategory (DifferentialStackModules X)}
    (P : GlobalTwoTermPresentation X hX K)
    (φ : K ⟶ A.cotangentObject hX hB)
    [IsIso ((DerivedCategory.homologyFunctor _ 0).map φ)]
    [Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ)] :
    ∃ (E : RelativePerfectObstructionTheory f hX hB) (h : E.presentation = A)
      (j : DerivedCategory.Q.obj E.resolution ≅ K),
      E.morphism ≫ eqToHom (congrArg (fun a => a.cotangentObject hX hB) h) = j.hom ≫ φ ∧
      ({ E.twoTermPresentation with iso := E.twoTermPresentation.iso ≪≫ j } :
        GlobalTwoTermPresentation X hX K) = P := by
  let E := relativeObstructionTheoryOfTwoTermMorphism hX hB A P φ
  refine ⟨E, rfl, P.iso, ?_, ?_⟩
  · dsimp only [E, relativeObstructionTheoryOfTwoTermMorphism]
    rw [eqToHom_refl, Category.comp_id]
  let step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let D := double P.differential step
  have hn : E.twoTermPresentation.neg = P.neg :=
    (twoTermPresentation_neg E).trans (show D.X (-1) = P.neg by simp [D, double])
  have hz : E.twoTermPresentation.zero = P.zero :=
    (twoTermPresentation_zero E).trans (show D.X 0 = P.zero by simp [D, double])
  obtain ⟨θ, hθ, h₀, h₁⟩ := twoTermPresentation_iso E
  have hneg : θ.hom.f (-1) ≫ (doubleXIso₀ P.differential step).hom =
      (doubleXIso₀ E.twoTermPresentation.differential step).hom ≫ eqToHom hn := by
    rw [h₀]
    simp only [Iso.trans_hom, eqToIso.hom, doubleXIso₀, eqToHom_trans]
  have hzero : θ.hom.f 0 ≫ (doubleXIso₁ P.differential step (by decide)).hom =
      (doubleXIso₁ E.twoTermPresentation.differential step (by decide)).hom ≫ eqToHom hz := by
    rw [h₁]
    simp only [Iso.trans_hom, eqToIso.hom, doubleXIso₁, eqToHom_trans]
  have hd : E.twoTermPresentation.differential =
      eqToHom hn ≫ P.differential ≫ eqToHom hz.symm := by
    rw [twoTermPresentation_differential]
    change _ ≫ D.d (-1) 0 ≫ _ = _
    rw [double_d _ _ (by decide)]
    simp only [doubleXIso₀, doubleXIso₁, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans]
  clear h₀ h₁
  generalize E.twoTermPresentation = Q at *
  obtain ⟨N, Z, d, l, r, i⟩ := Q
  dsimp only at hn hz hd hneg hzero hθ ⊢
  subst N Z
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hd hneg hzero
  subst d
  have ht : θ = Iso.refl D := by
    apply Iso.ext
    apply from_double_hom_ext
    · apply (cancel_mono (doubleXIso₀ P.differential step).hom).mp
      exact hneg.trans (Category.id_comp _).symm
    · apply (cancel_mono (doubleXIso₁ P.differential step (by decide)).hom).mp
      exact hzero.trans (Category.id_comp _).symm
  rw [hθ, ht, Functor.mapIso_refl, Iso.refl_trans]
end HodgeAtoms.Stack
