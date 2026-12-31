module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Mates

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.tensorOfRightMateSquare

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
namespace HodgeAtoms

/-- A tensor identity for specified comparison maps, transported through mates
when the second pullback has invertible tensor comparison. -/
theorem tensorOfMateComparisons
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    {L : A ⥤ B} {R : B ⥤ A} {P : C ⥤ D} {S : D ⥤ C}
    (a : L ⊣ R) (b : P ⊣ S) [R.LaxMonoidal] [S.LaxMonoidal]
    {G : A ⥤ C} {H : B ⥤ D} [G.Monoidal] [H.Monoidal] [P.Monoidal] [L.OplaxMonoidal]
    (t : G ⋙ P ⟶ L ⋙ H) (β : R ⋙ G ⟶ H ⋙ S)
    (ht : mateEquiv a b (TwoSquare.mk _ _ _ _ t) = TwoSquare.mk _ _ _ _ β)
    (s : ∀ X Y, G.obj X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y))
    (r : ∀ X Y, H.obj X ⊗ H.obj Y ⟶ H.obj (X ⊗ Y))
    (hs : ∀ X Y, μ G X Y = s X Y) (hr : ∀ X Y, μ H X Y = r X Y)
    (X Y : A)
    (hd : @δ _ _ _ _ _ _ L a.leftAdjointOplaxMonoidal X Y = δ L X Y)
    (hp : @δ _ _ _ _ _ _ P b.leftAdjointOplaxMonoidal (G.obj X) (G.obj Y) ≫
      μ P (G.obj X) (G.obj Y) = 𝟙 _)
    (h : ∀ U V, s (R.obj U) (R.obj V) ≫ G.map (μ R U V) ≫ β.app (U ⊗ V) =
      (β.app U ⊗ₘ β.app V) ≫ μ S (H.obj U) (H.obj V) ≫ S.map (r U V)) :
    μ P (G.obj X) (G.obj Y) ≫ P.map (s X Y) ≫ t.app (X ⊗ Y) ≫ H.map (δ L X Y) =
      (t.app X ⊗ₘ t.app Y) ≫ r (L.obj X) (L.obj Y) := by
  have q := tensorOfRightMateSquare a b β X Y (by rw [hs, hr]; exact h _ _)
  have hmate := (mateEquiv a b).symm_apply_eq.mpr ht.symm
  dsimp only at q
  erw [hmate, hs, hr, hd, IsIso.eq_inv_of_inv_hom_id hp] at q
  exact (congrArg (fun f => μ P (G.obj X) (G.obj Y) ≫ f) q).trans
    (IsIso.hom_inv_id_assoc _ _)

end HodgeAtoms
