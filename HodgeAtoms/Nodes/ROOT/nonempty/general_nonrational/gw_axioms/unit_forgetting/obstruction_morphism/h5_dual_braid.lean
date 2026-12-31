module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square.api

public section

open CategoryTheory MonoidalCategory MonoidalClosed Functor.OplaxMonoidal

namespace HodgeAtoms.Stack

/-- Change the order of the line and the dual coefficient in the mate comparison.
The dual transport is invertible on the coefficient, even though the map of
lines need not be invertible. -/
theorem contractionTensor_isIso_of_duality
    {A A' B : Type*} [Category* A] [Category* A'] [Category* B]
    [MonoidalCategory A] [MonoidalCategory A']
    [BraidedCategory A] [BraidedCategory A'] [MonoidalClosed A] [MonoidalClosed A']
    (K : A ⥤ A') [K.Braided] (q : A ⥤ B) (p : A' ⥤ B) (t : q ⟶ K ⋙ p)
    (X H : A) {H' : A'} (l : K.obj H ⟶ H')
    [IsIso ((K.ihomComparison X).app (𝟙_ A))]
    (h : IsIso (t.app ((ihom X).obj (𝟙_ A) ⊗ H) ≫
      p.map (dualTensorTransport K (Iso.refl (K.obj X)) l))) :
    let D := (ihom X).obj (𝟙_ A)
    IsIso (t.app (H ⊗ D) ≫ p.map (δ K H D ≫ l ▷ K.obj D)) := by
  intro D
  let i := dualityTargetTransport K (Iso.refl (K.obj X)) (η K)
  have hi : IsIso i := dualityTargetTransport_isIso_of_isIso K (Iso.refl (K.obj X))
  let w := (H' ◁ i) ≫ (β_ H' ((ihom (K.obj X)).obj (𝟙_ A'))).hom
  have hw : IsIso w := by dsimp only [w]; infer_instance
  let v := dualTensorTransport K (Iso.refl (K.obj X)) l
  have he : (δ K H D ≫ l ▷ K.obj D) ≫ w = K.map (β_ H D).hom ≫ v := by
    have hn := BraidedCategory.braiding_naturality l i
    dsimp only [w, v]
    rw [dualTensorTransport_def, Functor.map_braiding, Category.assoc, Category.assoc,
      Category.assoc, Functor.Monoidal.μ_δ_assoc, ← hn, tensorHom_def l i, Category.assoc]
  have ht : q.map (β_ H D).hom ≫ t.app (D ⊗ H) =
      t.app (H ⊗ D) ≫ p.map (K.map (β_ H D).hom) := t.naturality _
  have hv : IsIso (t.app (D ⊗ H) ≫ p.map v) := h
  have hh : IsIso ((t.app (H ⊗ D) ≫ p.map (δ K H D ≫ l ▷ K.obj D)) ≫ p.map w) := by
    rw [Category.assoc, ← p.map_comp, he, p.map_comp, ← Category.assoc, ← ht, Category.assoc]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (p.map w)

end HodgeAtoms.Stack
