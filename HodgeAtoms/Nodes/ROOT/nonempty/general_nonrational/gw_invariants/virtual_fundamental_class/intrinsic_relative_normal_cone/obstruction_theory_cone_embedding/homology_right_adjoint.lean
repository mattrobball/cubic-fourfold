module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import StacksFrontier.CategoryTheory.Monoidal.DualityFormulaYoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.hom_of_bounds

public section

open CategoryTheory

namespace HodgeAtoms

/-- A top cohomology comparison for a left adjoint induces a bottom
cohomology comparison for its right adjoint. -/
theorem homology_rightAdjoint_of_top_comparison
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    {L : DerivedCategory A ⥤ DerivedCategory B} {R : DerivedCategory B ⥤ DerivedCategory A}
    {l : A ⥤ B} {r : B ⥤ A} (adj : L ⊣ R) (adj₀ : l ⊣ r)
    (S : A ⥤ DerivedCategory A) (n m : ℤ)
    (s : S ⋙ DerivedCategory.homologyFunctor A n ≅ 𝟭 A)
    (t : S ⋙ L ⋙ DerivedCategory.homologyFunctor B m ≅ l)
    (hs : ∀ X, (S.obj X).IsLE n) (ht : ∀ X, (L.obj (S.obj X)).IsLE m)
    (U : DerivedCategory B) (hu : U.IsGE m) (hr : (R.obj U).IsGE n) :
    Nonempty ((DerivedCategory.homologyFunctor A n).obj (R.obj U) ≅
      r.obj ((DerivedCategory.homologyFunctor B m).obj U)) := by
  let H := DerivedCategory.homologyFunctor A n
  let G := DerivedCategory.homologyFunctor B m
  let a (X : A) : (S.obj X ⟶ R.obj U) ≃ (X ⟶ H.obj (R.obj U)) := by
    have := hs X
    exact (Equiv.ofBijective _ (hom_of_bounds_bijective n (X := S.obj X) (Y := R.obj U))).trans
      ((s.app X).homCongr (Iso.refl _))
  let b (X : A) : (L.obj (S.obj X) ⟶ U) ≃ (l.obj X ⟶ G.obj U) := by
    have := ht X
    exact (Equiv.ofBijective _ (hom_of_bounds_bijective m (X := L.obj (S.obj X)) (Y := U))).trans
      ((t.app X).homCongr (Iso.refl _))
  have ha {X Y : A} (g : X ⟶ Y) (x : S.obj Y ⟶ R.obj U) :
      a X (S.map g ≫ x) = g ≫ a Y x := by
    have h : g ≫ s.inv.app Y = s.inv.app X ≫ H.map (S.map g) := s.inv.naturality g
    change s.inv.app X ≫ H.map (S.map g ≫ x) ≫ 𝟙 _ = g ≫ s.inv.app Y ≫ H.map x ≫ 𝟙 _
    rw [Functor.map_comp, ← Category.assoc g, h]
    simp only [Category.assoc]
  have hb {X Y : A} (g : X ⟶ Y) (x : L.obj (S.obj Y) ⟶ U) :
      b X (L.map (S.map g) ≫ x) = l.map g ≫ b Y x := by
    have h : l.map g ≫ t.inv.app Y = t.inv.app X ≫ G.map (L.map (S.map g)) :=
      t.inv.naturality g
    change t.inv.app X ≫ G.map (L.map (S.map g) ≫ x) ≫ 𝟙 _ =
      l.map g ≫ t.inv.app Y ≫ G.map x ≫ 𝟙 _
    rw [Functor.map_comp, ← Category.assoc (l.map g), h]
    simp only [Category.assoc]
  let E (X : A) := (a X).symm.trans ((adj.homEquiv (S.obj X) U).symm.trans
    ((b X).trans (adj₀.homEquiv X (G.obj U))))
  refine ⟨Stacks.CategoryTheory.DualityFormula.isoOfHomEquiv (fun _ : A => True)
    trivial trivial (fun X _ => E X) ?_⟩
  intro Y X _ _ g x
  obtain ⟨y, rfl⟩ := (a Y).surjective x
  rw [← ha]
  simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply, adj.homEquiv_naturality_left_symm,
    hb, adj₀.homEquiv_naturality_left]

end HodgeAtoms
