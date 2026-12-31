module
public import Mathlib.CategoryTheory.Triangulated.Functor

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Transport the obstruction triangle along an exact site functor. The
comparison from pullback needs to be invertible only on the two theories. -/
theorem bigJFixed_site_triangle
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    (H T : C ⥤ D) [T.CommShift ℤ] [T.IsTriangulated] (θ : H ⟶ T)
    {U V K L R : C} {N P Q : D}
    {i : U ⟶ V} {z : V ⟶ R} {b : R ⟶ K} {c : K ⟶ U⟦(1 : ℤ)⟧}
    (ht : Triangle.mk i (z ≫ b) c ∈ distTriang _)
    [IsIso (θ.app U)] [IsIso (θ.app V)]
    (a : U ⟶ L) (d : K ⟶ L⟦(1 : ℤ)⟧) (hd : c ≫ a⟦(1 : ℤ)⟧' = d)
    (j : T.obj K ≅ N) (m : T.obj R ⟶ Q) (n : T.obj L ⟶ P)
    (q : Q ⟶ N) (t : N ⟶ P⟦(1 : ℤ)⟧)
    (hq : T.map b ≫ j.hom = m ≫ q)
    (he : T.map d ≫ (T.commShiftIso 1).hom.app L ≫ n⟦(1 : ℤ)⟧' = j.hom ≫ t) :
    ∃ δ : N ⟶ (H.obj U)⟦(1 : ℤ)⟧,
      Triangle.mk (H.map i) ((H.map z ≫ θ.app R ≫ m) ≫ q) δ ∈ distTriang _ ∧
      δ ≫ (H.map a ≫ θ.app L ≫ n)⟦(1 : ℤ)⟧' = t := by
  let u := asIso (θ.app U)
  let v := asIso (θ.app V)
  let s := (T.commShiftIso (1 : ℤ)).hom.app U
  refine ⟨j.inv ≫ T.map c ≫ s ≫ u.inv⟦(1 : ℤ)⟧', ?_, ?_⟩
  · refine isomorphic_distinguished _ (T.map_distinguished _ ht) _
      (Triangle.isoMk _ _ u v j.symm ?_ ?_ ?_)
    · exact θ.naturality i
    · change ((H.map z ≫ θ.app R ≫ m) ≫ q) ≫ j.inv = θ.app V ≫ T.map (z ≫ b)
      apply (cancel_mono j.hom).mp
      simp only [Category.assoc, j.inv_hom_id, Category.comp_id, T.map_comp, hq,
        θ.naturality_assoc]
    · change (j.inv ≫ T.map c ≫ s ≫ u.inv⟦(1 : ℤ)⟧') ≫ u.hom⟦(1 : ℤ)⟧' = _
      simp [s, ← Functor.map_comp, Functor.mapTriangle]
  · rw [← Category.assoc (H.map a), θ.naturality, Category.assoc (θ.app U)]
    change _ ≫ (u.hom ≫ T.map a ≫ n)⟦(1 : ℤ)⟧' = _
    unfold s
    rw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
      u.inv_hom_id_assoc, Functor.map_comp, ← T.commShiftIso_hom_naturality_assoc,
      ← T.map_comp_assoc, hd, he, j.inv_hom_id_assoc]

end HodgeAtoms.Stack
