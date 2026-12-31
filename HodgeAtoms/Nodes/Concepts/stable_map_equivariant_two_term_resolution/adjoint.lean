module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {P : C ⥤ D} {R : D ⥤ C} [P.Additive] (adj : P ⊣ R)
  {F : C} {I : Type} [DecidableEq (ULift.{1} I)] [HasCoproduct (fun _ : ULift.{1} I => F)]
  (t : I → (P.obj F ⟶ P.obj F))
  (e : (∐ fun _ : ULift.{1} I => F) ≅ R.obj (P.obj F))
  (he : ∀ i, Sigma.ι (fun _ : ULift.{1} I => F) ⟨i⟩ ≫ e.hom =
    adj.homEquiv F (P.obj F) (t i))

include he

/-- Finite support in the coproduct model of the right adjoint gives an expansion of
a morphism in the corresponding endomorphisms of the pulled-back target. -/
theorem dmOrbitAdjointExpansion {B : C}
    (hf : ∀ f : B ⟶ ∐ fun _ : ULift.{1} I => F, ∃ s : Finset (ULift.{1} I),
      f = ∑ i ∈ s, (f ≫ Sigma.π (fun _ : ULift.{1} I => F) i) ≫
        Sigma.ι (fun _ : ULift.{1} I => F) i)
    (x : P.obj B ⟶ P.obj F) :
    ∃ (s : Finset I) (w : I → (B ⟶ F)), x = ∑ i ∈ s, P.map (w i) ≫ t i := by
  classical
  let f := adj.homEquiv B (P.obj F) x ≫ e.inv
  obtain ⟨s,hs⟩ := hf f
  let w := fun i : I => f ≫ Sigma.π (fun _ : ULift.{1} I => F) ⟨i⟩
  refine ⟨s.map Equiv.ulift.toEmbedding,w,?_⟩
  apply (adj.homAddEquiv B (P.obj F)).injective
  rw [Finset.sum_map, map_sum]
  have h := congrArg (· ≫ e.hom) hs
  rw [Preadditive.sum_comp] at h
  refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl ?_))
  · simp [f]
  · intro i _
    rw [Category.assoc, Adjunction.homAddEquiv_apply, Adjunction.homEquiv_naturality_left,
      ← he]
    rfl

/-- If the adjuncts of the endomorphisms are coproduct inclusions then their
coefficients in any finite expansion are unique. -/
theorem dmOrbitAdjointIndependent (B : C) (s : Finset I) (w : I → (B ⟶ F))
    (h : (∑ i ∈ s, P.map (w i) ≫ t i) = 0) : ∀ i ∈ s, w i = 0 := by
  classical
  intro i hi
  have h' := congrArg (adj.homAddEquiv B (P.obj F)) h
  rw [map_sum, map_zero] at h'
  let π := e.inv ≫ Sigma.π (fun _ : ULift.{1} I => F) ⟨i⟩
  have h'' := congrArg (· ≫ π) h'
  rw [Preadditive.sum_comp, zero_comp, Finset.sum_eq_single_of_mem i hi] at h''
  · simpa only [Adjunction.homAddEquiv_apply, Adjunction.homEquiv_naturality_left, ← he, π,
      Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_π_eq_id, Category.comp_id] using h''
  · intro j _ hji
    have hne : (⟨j⟩ : ULift.{1} I) ≠ ⟨i⟩ := fun h => hji (congrArg ULift.down h)
    simp only [Adjunction.homAddEquiv_apply, Adjunction.homEquiv_naturality_left, ← he, π,
      Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_π, dite_eq_right hne, comp_zero]

end HodgeAtoms
