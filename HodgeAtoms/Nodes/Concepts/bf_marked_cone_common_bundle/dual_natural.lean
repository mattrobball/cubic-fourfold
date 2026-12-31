module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale

public section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

/-- Compare the two dual functors, with the actual comparison on each object. -/
theorem markedDualNaturalIso
    {T C D : Type*} [Category* T] [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (M : T ⥤ C) (N : T ⥤ D) (L : C ⥤ D) [L.Monoidal]
    (j : M ⋙ L ≅ N) (h : ∀ A, IsIso (monoidalInternalDualComparison L A)) :
    let U := MonoidalClosed.internalHom.flip.obj (𝟙_ C)
    let V := MonoidalClosed.internalHom.flip.obj (𝟙_ D)
    ∃ i : (M.op ⋙ U) ⋙ L ≅ N.op ⋙ V, ∀ X : T,
      i.hom.app (op X) = monoidalInternalDualComparison L (M.obj X) ≫
        V.map (j.inv.app X).op := by
  intro U V
  let a : U ⋙ L ≅ L.op ⋙ V := NatIso.ofComponents
    (fun X => @asIso D _ _ _ (monoidalInternalDualComparison L X.unop) (h X.unop)) (by
      intro X Y f
      change L.map (U.map f) ≫ monoidalInternalDualComparison L Y.unop =
        monoidalInternalDualComparison L X.unop ≫ V.map (L.map f.unop).op
      simp only [U, V, Functor.flip_obj_map, MonoidalClosed.internalHom_map,
        Quiver.Hom.unop_op]
      exact (monoidalInternalDualComparison_naturality L f.unop).symm)
  exact ⟨(Functor.associator M.op U L) ≪≫ Functor.isoWhiskerLeft M.op a ≪≫
    (Functor.associator M.op L.op V).symm ≪≫ Functor.isoWhiskerRight (NatIso.op j.symm) V,
    fun X => by simp [a]; rfl⟩

end HodgeAtoms.Stack
