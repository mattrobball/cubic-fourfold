module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective.api

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace HodgeAtoms.Stack

/-- If the unit is preserved by the right adjoint, trace duality at a
coefficient isomorphic to the unit detects invertibility of the trace itself. -/
theorem isIso_trace_of_unit_duality
    {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    [MonoidalClosed A] [MonoidalClosed B]
    {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) [L.Monoidal]
    (X H : A) (U : B) (e : X ≅ 𝟙_ A) (tr : R.obj H ⟶ U)
    (hu : IsIso (adj.unit.app (𝟙_ B)))
    (h : IsIso (traceDualityMorphism adj (traceEvalPair X H) tr)) : IsIso tr := by
  let := adj.rightAdjointLaxMonoidal
  have hε : IsIso (ε R) := by
    change IsIso (adj.homEquiv _ _ (Functor.OplaxMonoidal.η L))
    rw [Adjunction.homEquiv_apply]
    infer_instance
  have hμ : IsIso (μ R ((ihom X).obj (𝟙_ A) ⊗ H) X) := by
    let T := (ihom X).obj (𝟙_ A) ⊗ H
    have h₀ : IsIso (R.obj T ◁ ε R ≫ μ R T (𝟙_ A) ≫ R.map (ρ_ T).hom) := by
      rw [← right_unitality]
      infer_instance
    have h₁ := IsIso.of_isIso_comp_left (R.obj T ◁ ε R) (μ R T (𝟙_ A) ≫ R.map (ρ_ T).hom)
    have h₂ := IsIso.of_isIso_comp_right (μ R T (𝟙_ A)) (R.map (ρ_ T).hom)
    have h₃ : IsIso (R.obj T ◁ R.map e.inv ≫ μ R T X) := by
      rw [μ_natural_right]
      infer_instance
    exact IsIso.of_isIso_comp_left (R.obj T ◁ R.map e.inv) (μ R T X)
  let e' := R.mapIso e ≪≫ (asIso (ε R)).symm
  have : (tensorLeft X).IsEquivalence :=
    Functor.isEquivalence_of_iso ((curriedTensor A).mapIso e ≪≫ leftUnitorNatIso A).symm
  have : (tensorLeft (R.obj X)).IsEquivalence :=
    Functor.isEquivalence_of_iso ((curriedTensor B).mapIso e' ≪≫ leftUnitorNatIso B).symm
  have hev : IsIso (traceEvalPair X H) := by
    rw [traceEvalPair_eq]
    have : IsIso ((ihom.ev X).app (𝟙_ A)) :=
      inferInstanceAs (IsIso ((ihom.adjunction X).counit.app (𝟙_ A)))
    infer_instance
  have hc := traceDualityMorphism_uncurry adj (traceEvalPair X H) tr
  rw [Adjunction.homEquiv_symm_apply] at hc
  have hi : IsIso ((β_ _ _).hom ≫ μ R _ X ≫ R.map (traceEvalPair X H) ≫ tr) := by
    rw [← hc]
    infer_instance
  rw [← Category.assoc, ← Category.assoc] at hi
  exact IsIso.of_isIso_comp_left (((β_ _ _).hom ≫ μ R _ X) ≫ R.map (traceEvalPair X H)) tr

end HodgeAtoms.Stack
