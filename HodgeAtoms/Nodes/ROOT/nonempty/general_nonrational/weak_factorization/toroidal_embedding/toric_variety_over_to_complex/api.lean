module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex

public section

open AlgebraicGeometry CategoryTheory

/-- Passing a toric variety over `Spec ℂ` to a complex toric variety does not change the image
of its torus. -/
@[blueprint "toric_variety_over_to_complex.range_embedding"]
theorem HodgeAtoms.ToricVarietyOver.range_toComplex_embedding
    (X : HodgeAtoms.ToricVarietyOver (Spec (CommRingCat.of ℂ))) :
    Set.range X.toComplex.embedding.left = Set.range X.embedding.left := by
  have key : ∀ (e : (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X ≅
        (HodgeAtoms.splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift (Fin X.rank))).X),
      X.toComplex.embedding = e.hom ≫ X.embedding →
      Set.range X.toComplex.embedding.left = Set.range X.embedding.left := by
    intro e he
    have hsurj : Function.Surjective e.hom.left := by
      intro y
      refine ⟨e.inv.left y, ?_⟩
      have h : e.inv.left ≫ e.hom.left = 𝟙 _ := by simp
      rw [← Scheme.Hom.comp_apply, h]
      rfl
    rw [he]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨e.hom.left t, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨t, rfl⟩ := hsurj s
      exact ⟨t, Scheme.Hom.comp_apply _ _ _⟩
  exact key _ rfl

/-- The torus, torus embedding and torus action of `X.toComplex` are those of `X`, transported
along an isomorphism of tori. -/
theorem HodgeAtoms.ToricVarietyOver.exists_toComplex_torusIso
    (X : HodgeAtoms.ToricVarietyOver (Spec (CommRingCat.of ℂ))) :
    ∃ e : TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank) ≅
        HodgeAtoms.splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift (Fin X.rank)),
      X.toComplex.embedding =
          (Grp.forget (Over (Spec (CommRingCat.of ℂ)))).map e.hom ≫ X.embedding ∧
        X.toComplex.action.smul =
          MonoidalCategory.whiskerRight
              ((Grp.forget (Over (Spec (CommRingCat.of ℂ)))).map e.hom) X.X ≫ X.action.smul := by
  let f : (ULift.{0} (Fin X.rank) → ℤ) ≃ₗ[ℤ] (Fin X.rank → ℤ) :=
    LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift.symm
  let eULift : TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank) ≅
      TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin X.rank)) :=
    { hom := TauCeti.SplitTorus.ofLinearMap ℂ f.toLinearMap
      inv := TauCeti.SplitTorus.ofLinearMap ℂ f.symm.toLinearMap
      hom_inv_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
          TauCeti.SplitTorus.ofLinearMap_id]
      inv_hom_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
          TauCeti.SplitTorus.ofLinearMap_id] }
  exact ⟨eULift ≪≫ (HodgeAtoms.splitTorusOverSpecIso ℂ (ULift.{0} (Fin X.rank))).symm, rfl, rfl⟩
