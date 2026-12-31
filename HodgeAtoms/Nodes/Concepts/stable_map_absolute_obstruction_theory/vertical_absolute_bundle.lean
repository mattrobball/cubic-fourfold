module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_abs_triangle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.unique

public section

open CategoryTheory Limits Pretriangulated TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
local notation "H[" n "]" => DerivedCategory.homologyFunctor _ (n : ℤ)

/-- Undo the rotations of two triangles whose last arrows agree under
the shift of the obstruction map. -/
theorem verticalRotateComparison {C : Type*} [Category* C]
    [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {K P Q L M : C} {q : P ⟶ Q} {r : Q ⟶ K⟦(1 : ℤ)⟧}
    {c : L ⟶ M} {k : M ⟶ K⟦(1 : ℤ)⟧}
    {y : K⟦(1 : ℤ)⟧ ⟶ P⟦(1 : ℤ)⟧} {m : K⟦(1 : ℤ)⟧ ⟶ L⟦(1 : ℤ)⟧}
    {φ : P ⟶ L}
    (tr : Triangle.mk q r y ∈ distTriang C)
    (cot : Triangle.mk c k m ∈ distTriang C)
    (eq : y ≫ (shiftFunctor C (1 : ℤ)).map φ = m) :
    ∃ i : K ⟶ P, Triangle.mk i q r ∈ distTriang C ∧
      Triangle.mk (i ≫ φ) c k ∈ distTriang C := by
  obtain ⟨i, hi⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (-y)
  refine ⟨i, (rotate_distinguished_triangle _).mpr ?_,
    (rotate_distinguished_triangle _).mpr ?_⟩
  · change Triangle.mk q r (-(shiftFunctor C (1 : ℤ)).map i) ∈ distTriang C
    rwa [hi, neg_neg]
  · change Triangle.mk c k (-(shiftFunctor C (1 : ℤ)).map (i ≫ φ)) ∈ distTriang C
    rwa [Functor.map_comp, hi, Preadditive.neg_comp, neg_neg, eq]

/-- Compare the two absolute arrows after identifying their fibres with
the resolutions used by the cone witnesses. -/
theorem verticalAbsoluteBundleComparison
    {B₁ B₂ X C₁ C₂ Y₁ Y₂ : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (g₁ : StackInGroupoids.Hom X C₁) (g₂ : StackInGroupoids.Hom X C₂)
    (h₁ : StackInGroupoids.Hom C₁ B₁) (h₂ : StackInGroupoids.Hom C₂ B₂)
    (f₁ : StackInGroupoids.Hom X B₁) (f₂ : StackInGroupoids.Hom X B₂)
    (hf₁ : f₁ = g₁.vcomp h₁) (hf₂ : f₂ = g₂.vcomp h₂)
    (R₁ : RelativePerfectObstructionTheory g₁ hX hC₁)
    (R₂ : RelativePerfectObstructionTheory g₂ hX hC₂)
    (F₁ : RelativeDmCotangentPresentation f₁)
    (F₂ : RelativeDmCotangentPresentation f₂)
    (T₁ : StackCotangentTransitivityForComposite g₁ h₁ hX hC₁ hB₁ R₁.presentation (hf₁ ▸ F₁))
    (T₂ : StackCotangentTransitivityForComposite g₂ h₂ hX hC₂ hB₂ R₂.presentation (hf₂ ▸ F₂))
    (A : StableMapAbsoluteObstructionTheory g₁ h₁ f₁ hf₁ hX hC₁ hB₁ R₁ F₁ T₁)
    (B : StableMapAbsoluteObstructionTheory g₂ h₂ f₂ hf₂ hX hC₂ hB₂ R₂ F₂ T₂)
    {hY₁ : IsAlgebraicStack Y₁} {hY₂ : IsAlgebraicStack Y₂}
    {p₁ : StackInGroupoids.Hom X Y₁} {p₂ : StackInGroupoids.Hom X Y₂}
    (P : RelativePerfectObstructionTheory p₁ hX hY₁)
    (Q : RelativePerfectObstructionTheory p₂ hX hY₂)
    (a : DerivedCategory.Q.obj P.resolution ≅ A.homotopyFiber.fiber)
    (d : DerivedCategory.Q.obj Q.resolution ≅ B.homotopyFiber.fiber)
    (u : DerivedCategory.Q.obj R₁.resolution ⟶ DerivedCategory.Q.obj R₂.resolution)
    (hu : IsIso ((H[-1]).map u))
    (hQ : IsZero ((H[-2]).obj (T₁.pullback⟦(1 : ℤ)⟧)))
    (hP : IsZero ((H[-2]).obj (T₂.pullback⟦(1 : ℤ)⟧))) :
    let L := (hf₁ ▸ F₁ : RelativeDmCotangentPresentation (g₁.vcomp h₁)).cotangentObject hX hB₁
    let M := (hf₂ ▸ F₂ : RelativeDmCotangentPresentation (g₂.vcomp h₂)).cotangentObject hX hB₂
    ∀ (v : R₁.presentation.cotangentObject hX hC₁ ⟶ R₂.presentation.cotangentObject hX hC₂)
      (c : L ⟶ M),
    c ≫ relativeDmCotangentChangeBaseMap h₂ _ T₂.chartComparison hX hC₂ hB₂ =
      relativeDmCotangentChangeBaseMap h₁ _ T₁.chartComparison hX hC₁ hB₁ ≫ v →
    u ≫ R₂.morphism = R₁.morphism ≫ v →
    Epi ((H[-1]).map c) → Mono ((H[-1]).map v) →
    ∀ (K : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor))))
      (k : M ⟶ K⟦(1 : ℤ)⟧)
      (m : K⟦(1 : ℤ)⟧ ⟶ (L)⟦(1 : ℤ)⟧),
      Triangle.mk c k m ∈ distTriang _ →
      (∀ n : ℤ, n ≠ -1 → IsZero ((H[n]).obj (K⟦(1 : ℤ)⟧))) →
      ∃ (q : DerivedCategory.Q.obj P.resolution ⟶ DerivedCategory.Q.obj Q.resolution)
        (i : K ⟶ DerivedCategory.Q.obj P.resolution),
        Triangle.mk i q (d.hom ≫ B.morphism ≫ k) ∈ distTriang _ ∧
        Triangle.mk (i ≫ a.hom ≫ A.morphism) c k ∈ distTriang _ ∧
        a.hom ≫ A.morphism ≫ c = q ≫ d.hom ≫ B.morphism := by
  intro L M v c bc rel hc hv K k m cot hK
  obtain ⟨q, y, tr, sq, edge, -⟩ := verticalAbsoluteObstructionTriangle hX hC₁ hC₂
    hB₁ hB₂ g₁ g₂ h₁ h₂ f₁ f₂ hf₁ hf₂ R₁ R₂ F₁ F₂ T₁ T₂ A B u hu hQ hP
    (fun n h h' => IsZero.of_iso (P.isZero_homology_of_ne n h h') ((H[n]).mapIso a.symm))
    (fun n h h' => IsZero.of_iso (Q.isZero_homology_of_ne n h h') ((H[n]).mapIso d.symm))
    v c bc rel hc hv K k m cot hK
  obtain ⟨i, pot, base⟩ := verticalRotateComparison tr cot edge
  refine ⟨a.hom ≫ q ≫ d.inv, i ≫ a.inv, ?_, ?_, ?_⟩
  · refine isomorphic_distinguished _ pot _ (Triangle.isoMk _ _ (Iso.refl _) a d ?_ ?_ ?_)
    · simp
    · simp
    · simp
  · simpa only [Category.assoc, a.inv_hom_id_assoc] using base
  · simp only [Category.assoc, d.inv_hom_id_assoc]
    exact congrArg (a.hom ≫ ·) sq

end HodgeAtoms.Stack
