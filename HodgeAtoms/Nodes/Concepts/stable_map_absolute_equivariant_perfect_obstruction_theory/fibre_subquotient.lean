module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import StacksFrontier.Algebra.Homology.DerivedCategory.CanonicalDeltaFunctor

public section

open CategoryTheory Pretriangulated

namespace HodgeAtoms

/-- A split cohomological embedding lifts through a fibre over a nonnegative object
when its degree-zero obstruction vanishes. If the quotient realizes the chosen
retraction on cohomology, this gives a marking compatible with the comparison. -/
theorem stableMapFibreSubquotient
    {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [Category* B] [Abelian B] [HasDerivedCategory B]
    {K J V W C : DerivedCategory A} [K.IsLE 0] [W.IsGE 0]
    (h : K ⟶ J) (l : V ⟶ J) (p : J ⟶ W) (δ : W ⟶ V⟦(1 : ℤ)⟧)
    (q : V ⟶ C) (ht : Triangle.mk l p δ ∈ distTriang _)
    (hz : (DerivedCategory.homologyFunctor A 0).map h ≫
      (DerivedCategory.homologyFunctor A 0).map p = 0)
    (hr : ∀ n, let H := DerivedCategory.homologyFunctor A n
      ∃ (r : H.obj J ⟶ H.obj K) (e : H.obj C ≅ H.obj K),
        H.map h ≫ r = 𝟙 _ ∧ H.map l ≫ r = H.map q ≫ e.hom)
    (P F : DerivedCategory A ⥤ DerivedCategory B)
    (k : P.obj K ⟶ F.obj K) (j : P.obj J ⟶ F.obj J)
    (v : P.obj V ⟶ F.obj V) (c : P.obj C ⟶ F.obj C)
    (hm : ∀ n, Mono ((DerivedCategory.homologyFunctor B n).map (F.map l)))
    (hh : ∀ n, (DerivedCategory.homologyFunctor B n).map (P.map h ≫ j) =
      (DerivedCategory.homologyFunctor B n).map (k ≫ F.map h))
    (hl : P.map l ≫ j = v ≫ F.map l)
    (hq : P.map q ≫ c = v ≫ F.map q) :
    ∃ e : C ≅ K, ∀ n,
      (DerivedCategory.homologyFunctor B n).map (P.map e.inv ≫ c ≫ F.map e.hom) =
        (DerivedCategory.homologyFunctor B n).map k := by
  have hzero : h ≫ p = 0 := by
    apply Stacks.hom_eq_zero_of_isLE_isGE K W 0
    rw [Functor.map_comp, hz]
  obtain ⟨t, he⟩ := Triangle.coyoneda_exact₂ _ ht h hzero
  change h = t ≫ l at he
  subst h
  have hi : IsIso (t ≫ q) := by
    apply (DerivedCategory.isIso_iff A _).mpr
    intro n
    let H := DerivedCategory.homologyFunctor A n
    obtain ⟨r, e, h₁, h₂⟩ := hr n
    change H.map (t ≫ l) ≫ r = 𝟙 _ at h₁
    change H.map l ≫ r = H.map q ≫ e.hom at h₂
    rw [H.map_comp, Category.assoc, h₂, ← Category.assoc, ← H.map_comp] at h₁
    have ha := (cancel_mono e.hom).1 (h₁.trans e.inv_hom_id.symm)
    change IsIso (H.map (t ≫ q))
    rw [ha]
    infer_instance
  refine ⟨(asIso (t ≫ q)).symm, fun n => ?_⟩
  let H := DerivedCategory.homologyFunctor B n
  have hm' := hm n
  have hv : H.map (P.map t ≫ v) = H.map (k ≫ F.map t) := by
    apply (cancel_mono (H.map (F.map l))).1
    rw [← H.map_comp, ← H.map_comp, Category.assoc, ← hl, ← Category.assoc,
      ← P.map_comp, Category.assoc, ← F.map_comp]
    exact hh n
  change H.map (P.map (t ≫ q) ≫ c ≫ F.map (inv (t ≫ q))) = H.map k
  rw [P.map_comp, Category.assoc, ← Category.assoc (P.map q), hq, Category.assoc,
    ← Category.assoc, H.map_comp, hv, ← H.map_comp, Category.assoc, ← F.map_comp,
    ← F.map_comp, ← Category.assoc, IsIso.hom_inv_id, F.map_id, Category.comp_id]

end HodgeAtoms
