module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- Naturality and coherence of the canonical comparison with the internal dual. -/
@[blueprint "monoidal_internal_dual_coherence"]
theorem monoidalInternalDualCoherence
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed E]
    (F G : C ⥤ D) [F.Monoidal] [G.Monoidal]
    (H : D ⥤ E) [H.Monoidal]
    (P Q : C) (f : P ⟶ Q) (a : F ≅ G) [NatTrans.IsMonoidal a.hom] :
    (F.map ((pre f).app (𝟙_ C)) ≫ monoidalInternalDualComparison F P =
      monoidalInternalDualComparison F Q ≫ (pre (F.map f)).app (𝟙_ D)) ∧
    monoidalInternalDualComparison (𝟭 C) P = 𝟙 _ ∧
    (monoidalInternalDualComparison (F ⋙ H) P =
      H.map (monoidalInternalDualComparison F P) ≫
        monoidalInternalDualComparison H (F.obj P)) ∧
    (a.hom.app (P ⟶[C] 𝟙_ C) ≫ monoidalInternalDualComparison G P ≫
      (pre (a.hom.app P)).app (𝟙_ D) = monoidalInternalDualComparison F P) := by
  have ev : ∀ (K : C ⥤ D) [K.Monoidal] (X : C),
      K.obj X ◁ monoidalInternalDualComparison K X ≫ (ihom.ev (K.obj X)).app (𝟙_ D) =
        Functor.LaxMonoidal.μ K X (X ⟶[C] 𝟙_ C) ≫ K.map ((ihom.ev X).app (𝟙_ C)) ≫
          Functor.OplaxMonoidal.η K :=
    fun K _ X => K.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev X
  have hη : a.hom.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η G = Functor.OplaxMonoidal.η F := by
    rw [← cancel_epi (Functor.LaxMonoidal.ε F), ← Category.assoc,
      NatTrans.IsMonoidal.unit, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply uncurry_injective
    simp only [uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [ev F P, id_tensor_pre_app_comp_ev, whisker_exchange_assoc, ev F Q,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc,
      id_tensor_pre_app_comp_ev, F.map_comp_assoc,
      Functor.LaxMonoidal.μ_natural_left_assoc]
  · apply uncurry_injective
    rw [uncurry_eq]
    unfold monoidalInternalDualComparison
    rw [Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev]
    simp [uncurry_id_eq_ev]
  · simp only [monoidalInternalDualComparison]
    rw [Functor.ihomComparison_comp, Functor.OplaxMonoidal.comp_η, Functor.map_comp_assoc,
      Category.assoc, Functor.map_comp]
    have hn := (H.ihomComparison (F.obj P)).naturality (Functor.OplaxMonoidal.η F)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn
    rw [reassoc_of% hn]
    rfl
  · apply uncurry_injective
    simp only [uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [id_tensor_pre_app_comp_ev, whisker_exchange_assoc, ev G P, ev F P,
      ← tensorHom_def'_assoc, ← NatTrans.IsMonoidal.tensor_assoc,
      ← a.hom.naturality_assoc]
    dsimp only [Functor.id_obj]
    rw [hη]

end HodgeAtoms
