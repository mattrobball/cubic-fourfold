module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDerivedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public noncomputable section
open CategoryTheory Limits
namespace HodgeAtoms.Stack.CotangentLocal

universe t t'
/-- An exact functor transports the derived fraction of a two-term roof,
using the canonical comparison between applying the functor to an arrow
and applying it to its two-term complex. -/
theorem transportedDoubleRoof {C E : Type*} [Category* C] [Category* E]
    [Abelian C] [Abelian E] [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} E]
    (W : C ⥤ E) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (n : ℤ) {x a b : Arrow C} (l : x ⟶ a) (r : x ⟶ b) :
    let D := cochainDoubleFunctor C n
    let F := cochainDoubleFunctor E n
    let I : W.mapArrow ⋙ F ⋙ DerivedCategory.Q ≅
        (D ⋙ DerivedCategory.Q) ⋙ W.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (HodgeAtoms.cochainDoubleFunctorMapComplexIso W n) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D W.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm
    ∀ (φ : (D ⋙ DerivedCategory.Q).obj a ⟶ (D ⋙ DerivedCategory.Q).obj b),
    IsIso ((D ⋙ DerivedCategory.Q).map l) →
    (D ⋙ DerivedCategory.Q).map l ≫ φ = (D ⋙ DerivedCategory.Q).map r →
    ∃ _ : IsIso ((F ⋙ DerivedCategory.Q).map (W.mapArrow.map l)),
      inv ((F ⋙ DerivedCategory.Q).map (W.mapArrow.map l)) ≫
        (F ⋙ DerivedCategory.Q).map (W.mapArrow.map r) =
          I.hom.app a ≫ W.mapDerivedCategory.map φ ≫ I.inv.app b := by
  intro D F I φ hl hr
  have hi : IsIso ((F ⋙ DerivedCategory.Q).map (W.mapArrow.map l)) :=
    (NatIso.isIso_map_iff I l).mpr (by
      change IsIso (W.mapDerivedCategory.map ((D ⋙ DerivedCategory.Q).map l))
      infer_instance)
  refine ⟨hi, ?_⟩
  rw [IsIso.inv_comp_eq, ← Category.assoc]
  change _ = ((W.mapArrow ⋙ F ⋙ DerivedCategory.Q).map l ≫ I.hom.app a) ≫ _
  rw [I.hom.naturality, Category.assoc, ← Category.assoc _ (W.mapDerivedCategory.map φ)]
  change _ = I.hom.app x ≫ (W.mapDerivedCategory.map ((D ⋙ DerivedCategory.Q).map l) ≫ _) ≫ _
  rw [← Functor.map_comp, hr, ← Category.assoc,
    ← show _ = I.hom.app x ≫ W.mapDerivedCategory.map ((D ⋙ DerivedCategory.Q).map r) from
      I.hom.naturality r, Category.assoc, I.hom_inv_id_app, Category.comp_id]
  rfl

end HodgeAtoms.Stack.CotangentLocal
