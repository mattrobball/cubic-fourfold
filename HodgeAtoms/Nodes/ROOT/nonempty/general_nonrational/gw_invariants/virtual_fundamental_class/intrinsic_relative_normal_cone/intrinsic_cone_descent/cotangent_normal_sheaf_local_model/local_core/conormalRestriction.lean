module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Perfect.Approximation.OpenSubscheme

public noncomputable section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

/-- Test the conormal square on the scheme charts. The two vertical
identifications compare the restricted cotangent objects and the two-term
complexes, respectively. Only the comparison on the second chart has to be faithful. -/
theorem conormalRestriction_of_chart {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    (F : A ⥤ B) (T : A ⥤ C) (L : C ⥤ E) (S : B ⥤ E) [S.Faithful]
    (σ : T ⋙ L ≅ F ⋙ S)
    {X Y : A} {X' Y' : B} {U V : C} {U' V' : E}
    (c : X ⟶ Y) (c' : X' ⟶ Y') (δ : F.obj X ≅ X') (z : F.obj Y ⟶ Y')
    (e : T.obj X ≅ U) (e' : S.obj X' ≅ U')
    (y : T.obj Y ≅ V) (y' : S.obj Y' ≅ V')
    (p : L.obj U ⟶ U') (q : L.obj V ⟶ V')
    (hp : L.map e.hom ≫ p = σ.hom.app X ≫ S.map δ.hom ≫ e'.hom)
    (hq : L.map y.hom ≫ q = σ.hom.app Y ≫ S.map z ≫ y'.hom)
    (hc : L.map (e.inv ≫ T.map c ≫ y.hom) ≫ q =
      p ≫ e'.inv ≫ S.map c' ≫ y'.hom) :
    F.map c ≫ z = δ.hom ≫ c' := by
  have hn := σ.hom.naturality c
  simp only [Functor.comp_map] at hn
  have ht := congrArg (fun f => L.map e.hom ≫ f) hc
  simp only [L.map_comp, Category.assoc, ← Functor.mapIso_hom, ← Functor.mapIso_inv, Iso.hom_inv_id_assoc] at ht
  apply S.map_injective
  apply (cancel_epi (σ.hom.app X)).mp
  apply (cancel_mono y'.hom).mp
  simp only [S.map_comp, Category.assoc]
  rw [← reassoc_of% hn, ← hq]
  simpa only [L.map_comp, Category.assoc, Functor.mapIso_hom, Iso.hom_inv_id_assoc,
    reassoc_of% hp] using ht

end HodgeAtoms.Stack.CotangentLocal
