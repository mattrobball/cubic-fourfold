module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- The canonical internal dual comparison is natural across a compatible square of functors. -/
@[blueprint "derived_dual_slice_comparison_naturality"]
theorem derivedDual_sliceComparison_naturality
    {C A B E : Type*} [Category* C] [Category* A] [Category* B] [Category* E]
    [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalClosed A] [MonoidalClosed B]
    (L : C ⥤ A) (resFl : A ⥤ B) [resFl.Monoidal]
    (resEt : C ⥤ E) (LSlice : E ⥤ B)
    (b : L ⋙ resFl ≅ resEt ⋙ LSlice) :
    ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y),
      ((L.op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ A)) ⋙ resFl).map f ≫
          (monoidalInternalDualComparison resFl (L.obj Y.unop) ≫
            ((MonoidalClosed.internalHom.flip).obj (𝟙_ B)).map
              (Quiver.Hom.op (b.inv.app Y.unop))) =
        (monoidalInternalDualComparison resFl (L.obj X.unop) ≫
          ((MonoidalClosed.internalHom.flip).obj (𝟙_ B)).map
            (Quiver.Hom.op (b.inv.app X.unop))) ≫
          (resEt.op ⋙ (LSlice.op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ B))).map f := by
  intro X Y f
  have hDualNat : resFl.map ((MonoidalClosed.pre (L.map (Quiver.Hom.unop f))).app (𝟙_ A))
        ≫ monoidalInternalDualComparison resFl (L.obj Y.unop)
      = monoidalInternalDualComparison resFl (L.obj X.unop)
        ≫ (MonoidalClosed.pre ((L ⋙ resFl).map (Quiver.Hom.unop f))).app (𝟙_ B) := by
    unfold monoidalInternalDualComparison
    have h1 := CategoryTheory.Functor.map_pre_app_comp_ihomComparison_app
      (F := resFl) (f := L.map (Quiver.Hom.unop f)) (B := 𝟙_ A)
    have h2 := CategoryTheory.MonoidalClosed.pre_comm_ihom_map
      (f := resFl.map (L.map (Quiver.Hom.unop f)))
      (g := CategoryTheory.Functor.OplaxMonoidal.η resFl)
    simp only [Functor.comp_map]
    rw [← CategoryTheory.Category.assoc, h1, CategoryTheory.Category.assoc, h2,
      CategoryTheory.Category.assoc]
  have hBNat : (MonoidalClosed.pre ((L ⋙ resFl).map (Quiver.Hom.unop f))).app (𝟙_ B)
        ≫ (MonoidalClosed.pre (b.inv.app Y.unop)).app (𝟙_ B)
      = (MonoidalClosed.pre (b.inv.app X.unop)).app (𝟙_ B)
        ≫ (MonoidalClosed.pre ((resEt ⋙ LSlice).map (Quiver.Hom.unop f))).app (𝟙_ B) := by
    have hnat := b.inv.naturality (Quiver.Hom.unop f)
    have h := congrArg (fun h => (MonoidalClosed.pre h).app (𝟙_ B)) hnat
    simp only [MonoidalClosed.pre_map, CategoryTheory.NatTrans.comp_app] at h
    exact h.symm
  have hMain : resFl.map ((MonoidalClosed.pre (L.map (Quiver.Hom.unop f))).app (𝟙_ A))
        ≫ monoidalInternalDualComparison resFl (L.obj Y.unop)
        ≫ (MonoidalClosed.pre (b.inv.app Y.unop)).app (𝟙_ B)
      = (monoidalInternalDualComparison resFl (L.obj X.unop)
          ≫ (MonoidalClosed.pre (b.inv.app X.unop)).app (𝟙_ B))
        ≫ (MonoidalClosed.pre ((resEt ⋙ LSlice).map (Quiver.Hom.unop f))).app (𝟙_ B) := by
    rw [← CategoryTheory.Category.assoc, hDualNat, CategoryTheory.Category.assoc, hBNat,
      ← CategoryTheory.Category.assoc]
  exact hMain

end HodgeAtoms
