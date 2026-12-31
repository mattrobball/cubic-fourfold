module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactAdjunctionUnboundedSource
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

public section
open CategoryTheory
namespace HodgeAtoms.Stack

theorem affineObstruction_universal_projection
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {X : DerivedCategory C} {K M : C} :
  let F := DerivedCategory.singleFunctor C 0 ⋙ shiftFunctor _ (1 : ℤ)
  let t := DerivedCategory.TStructure.t (C := C)
  ∀ (e : (t.truncGE (-1)).obj X ≅ F.obj K) (x : X ⟶ F.obj M),
    (∀ N, Function.Bijective (fun f : M ⟶ N => x ≫ F.map f)) →
    ∃ u : K ≅ M, (t.truncGEπ (-1)).app X ≫ e.hom ≫ F.map u.hom = x := by
  intro F t e x h
  let p := (t.truncGEπ (-1)).app X ≫ e.hom
  have hp (N : C) : Function.Bijective (fun f : K ⟶ N => p ≫ F.map f) := by
    have hN : t.IsGE (F.obj N) (-1) :=
      t.isGE_shift ((DerivedCategory.singleFunctor _ 0).obj N) 0 1 (-1) (by decide)
    have he : Function.Bijective (fun f : F.obj K ⟶ F.obj N => e.hom ≫ f) :=
      ⟨fun _ _ h' => (cancel_epi e.hom).mp h', fun f => ⟨e.inv ≫ f, by simp⟩⟩
    have hm : Function.Bijective (fun f : K ⟶ N => F.map f) :=
      (Functor.FullyFaithful.ofFullyFaithful F).map_bijective K N
    simp only [p, Category.assoc]
    exact (Stacks.CategoryTheory.Adjunction.bijective_precomp_truncGEπ t X
      (F.obj N) (-1)).comp (he.comp hm)
  obtain ⟨u, hu⟩ := (hp M).2 x
  obtain ⟨v, hv⟩ := (h K).2 p
  change p ≫ F.map u = x at hu
  change x ≫ F.map v = p at hv
  have huv : u ≫ v = 𝟙 K := by
    apply (hp K).1
    change p ≫ F.map (u ≫ v) = p ≫ F.map (𝟙 K)
    rw [F.map_comp, F.map_id, Category.comp_id, ← Category.assoc, hu, hv]
  have hvu : v ≫ u = 𝟙 M := by
    apply (h M).1
    change x ≫ F.map (v ≫ u) = x ≫ F.map (𝟙 M)
    rw [F.map_comp, F.map_id, Category.comp_id, ← Category.assoc, hv, hu]
  refine ⟨⟨u, v, huv, hvu⟩, ?_⟩
  simpa only [p, Category.assoc] using hu

end HodgeAtoms.Stack
