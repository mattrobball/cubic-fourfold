module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_projection_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_tensor_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_dual_braid

public section

open CategoryTheory MonoidalCategory MonoidalClosed Functor.OplaxMonoidal

namespace HodgeAtoms.Stack

/-- A trace preserving arrow and the pushed-forward tangent unit determine
a natural comparison compatible with projection and invertible at the dual
of the tangent coefficient. -/
theorem contractionTensorComparison
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed E]
    {L₁ : C ⥤ D} {L₂ : D ⥤ E} {L : C ⥤ E}
    [L₁.Monoidal] [L₂.Braided] [L.Monoidal]
    {q : D ⥤ C} {R : E ⥤ D} {p : E ⥤ C}
    (aq : L₁ ⊣ q) (a : L₂ ⊣ R) (ap : L ⊣ p)
    (m : L₁ ⋙ L₂ ≅ L) [m.hom.IsMonoidal]
    {H : D} {K : E} (b : H ⟶ R.obj K) (B : C)
    (X : D) [IsIso ((L₂.ihomComparison X).app (𝟙_ D))]
    (τ : q.obj H ⟶ 𝟙_ C) (τ' : p.obj K ⟶ 𝟙_ C)
    (hu : IsIso (q.map (a.unit.app X)))
    (hq : IsIso (traceDualityMorphism aq (traceEvalPair X H) τ))
    (hp : IsIso (traceDualityMorphism ap (traceEvalPair (L₂.obj X) K) τ')) :
    let c := Adjunction.rightAdjointUniq ((aq.comp a).ofNatIsoLeft m) ap
    let γ := fun (X : D) => aq.homEquiv (q.obj X ⊗ B) (X ⊗ L₁.obj B)
      (δ L₁ (q.obj X) B ≫ (aq.counit.app X ⊗ₘ 𝟙 (L₁.obj B)))
    let γ' := ap.homEquiv (p.obj K ⊗ B) (K ⊗ L.obj B)
      (δ L (p.obj K) B ≫ (ap.counit.app K ⊗ₘ 𝟙 (L.obj B)))
    let π := fun (Z : D) => a.homEquiv (R.obj K ⊗ Z) (K ⊗ L₂.obj Z)
      (δ L₂ (R.obj K) Z ≫ (a.counit.app K ⊗ₘ 𝟙 (L₂.obj Z)))
    let t := fun (Z : D) => q.map (b ▷ Z) ≫ q.map (π Z) ≫ c.hom.app (K ⊗ L₂.obj Z)
    q.map b ≫ c.hom.app K ≫ τ' = τ →
    (∀ {Z Z' : D} (f : Z ⟶ Z'),
      q.map (H ◁ f) ≫ t Z' = t Z ≫ p.map (K ◁ L₂.map f)) ∧
    γ H ≫ t (L₁.obj B) ≫ p.map (K ◁ m.hom.app B) =
      ((q.map b ≫ c.hom.app K) ▷ B) ≫ γ' ∧
    IsIso (t ((ihom X).obj (𝟙_ D))) := by
  intro c γ γ' π t ht
  obtain ⟨hn, hπ⟩ := contractionProjection_paste aq a ap m b B
  refine ⟨hn, hπ, ?_⟩
  let φ : 𝟭 C ⋙ L ⟶ L₁ ⋙ L₂ := (Functor.leftUnitor L).hom ≫ m.inv
  have : φ.IsMonoidal := NatTrans.IsMonoidal.comp _ _
  let u := mateEquiv aq ap φ
  let l := (a.homEquiv H K).symm b
  have hx : IsIso (u.app X) := by
    have e : u.app X = q.map (a.unit.app X) ≫ c.hom.app (L₂.obj X) :=
      contractionMate_eq_unit aq a ap m X
    rw [e]
    infer_instance
  obtain ⟨hl, he⟩ := contractionTensor_eq_mate aq a ap m b
  have hτ : u.app H ≫ p.map l ≫ τ' = τ := by
    rw [← Category.assoc, hl, Category.assoc, ht]
  have hd := traceDuality_contraction_isIso aq ap φ X H K l (𝟙_ C) τ τ' hτ hx hq hp
  let D₀ := (ihom X).obj (𝟙_ D)
  have hi : IsIso (u.app (H ⊗ D₀) ≫ p.map (δ L₂ H D₀ ≫ l ▷ L₂.obj D₀)) :=
    contractionTensor_isIso_of_duality L₂ q p u X H l hd
  rw [he D₀] at hi
  exact hi

end HodgeAtoms.Stack
