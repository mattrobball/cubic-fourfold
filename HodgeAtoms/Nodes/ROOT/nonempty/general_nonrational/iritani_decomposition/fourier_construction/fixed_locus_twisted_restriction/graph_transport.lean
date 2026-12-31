module
public import Mathlib.CategoryTheory.NatIso

public section
open CategoryTheory
namespace HodgeAtoms

/-- The restriction of a composite differential to the graph at a point
on the diagonal is calculated by the differential on the section. -/
theorem bigJFixed_graph_transport {X W Z Y : Type*}
    [Category* X] [Category* W] [Category* Z] [Category* Y]
    (P : X ⥤ W) (S : W ⥤ X) (E : X ⥤ X) (T : W ⥤ Z) (R : Z ⥤ Y)
    (F : X ⥤ Y) (V : X ⥤ Z)
    (σ : P ⋙ S ≅ E) (u : P ⋙ T ≅ V) (e : V ⋙ R ≅ F)
    (B : E ⋙ F ≅ F) (D : T ⋙ R ≅ S ⋙ F)
    {K A : X} {L : W} {N : Z} (f : A ⟶ K)
    (dp : P.obj K ⟶ L) (dw : T.obj L ⟶ N) (dv : V.obj K ⟶ N)
    (hp : u.inv.app K ≫ T.map dp ≫ dw = dv)
    (hc : e.inv.app K ≫ R.map (u.inv.app K) =
      B.inv.app K ≫ F.map (σ.inv.app K) ≫ D.inv.app (P.obj K)) :
    F.map f ≫ e.inv.app K ≫ R.map dv =
      B.inv.app A ≫ F.map (E.map f ≫ σ.inv.app K ≫ S.map dp) ≫ D.inv.app L ≫ R.map dw := by
  have h₁ : F.map f ≫ B.inv.app K = B.inv.app A ≫ F.map (E.map f) := B.inv.naturality f
  have h₂ : D.inv.app (P.obj K) ≫ R.map (T.map dp) =
      F.map (S.map dp) ≫ D.inv.app L := (D.inv.naturality dp).symm
  rw [← hp, R.map_comp, R.map_comp, ← Category.assoc (e.inv.app K), hc]
  simp only [Category.assoc, F.map_comp, reassoc_of% h₂, reassoc_of% h₁]
end HodgeAtoms
