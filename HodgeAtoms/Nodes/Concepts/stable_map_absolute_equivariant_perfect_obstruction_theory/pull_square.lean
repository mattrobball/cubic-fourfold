module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.local_fibre

public section

open CategoryTheory Limits Pretriangulated

namespace HodgeAtoms

/-- A commutative square is a fibre square if its conservative pullback
identifies with the pullback of a distinguished square and the local fibre is rigid. -/
theorem distinguishedSquare_of_pullback {C R D : Type*} [Category* R] [Category* C] [Category* D]
    [Preadditive R] [HasZeroObject R] [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
    [HasShift R ℤ] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor R n).Additive] [Pretriangulated R] [Pretriangulated C] [Pretriangulated D]
    (P : C ⥤ D) (A : R ⥤ D) [P.CommShift ℤ] [P.IsTriangulated] [A.CommShift ℤ] [A.IsTriangulated]
    {K E L B : C} [HasBinaryBiproduct E L]
    (i : K ⟶ E) (u : K ⟶ L) (φ : E ⟶ B) (r : L ⟶ B)
    (comm : i ≫ φ = u ≫ r)
    (reflect : ∀ {V : C} (g : K ⟶ V), IsIso (P.map g) → IsIso g)
    (rigid : ∀ f : P.obj K ⟶ P.obj K, f ≫ P.map i = P.map i → f ≫ P.map u = P.map u → IsIso f)
    {K' E' L' B' : R} [HasBinaryBiproduct E' L']
    (i' : K' ⟶ E') (u' : K' ⟶ L') (φ' : E' ⟶ B') (r' : L' ⟶ B')
    (δ : B' ⟶ K'⟦(1 : ℤ)⟧)
    (ht : Triangle.mk (biprod.lift i' u') (biprod.desc φ' (-r')) δ ∈ distTriang _)
    (k : P.obj K ≅ A.obj K') (e : P.obj E ≅ A.obj E') (l : P.obj L ≅ A.obj L') (b : P.obj B ≅ A.obj B')
    (hi : P.map i ≫ e.hom = k.hom ≫ A.map i') (hu : P.map u ≫ l.hom = k.hom ≫ A.map u')
    (he : P.map φ ≫ b.hom = e.hom ≫ A.map φ') (hl : P.map r ≫ b.hom = l.hom ≫ A.map r') :
    ∃ d : B ⟶ K⟦(1 : ℤ)⟧, Triangle.mk (biprod.lift i u) (biprod.desc φ (-r)) d ∈ distTriang _ := by
  have : P.Additive := inferInstance
  have : A.Additive := inferInstance
  let w : P.obj (E ⊞ L) ≅ A.obj (E' ⊞ L') :=
    { hom := P.map biprod.fst ≫ e.hom ≫ A.map biprod.inl + P.map biprod.snd ≫ l.hom ≫ A.map biprod.inr
      inv := A.map biprod.fst ≫ e.inv ≫ P.map biprod.inl + A.map biprod.snd ≫ l.inv ≫ P.map biprod.inr
      hom_inv_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        simp only [← A.map_comp_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
          A.map_zero, A.map_id, zero_comp, comp_zero, Category.id_comp, Iso.hom_inv_id_assoc,
          add_zero, zero_add]
        rw [← P.map_comp, ← P.map_comp, ← P.map_add, biprod.total, P.map_id]
      inv_hom_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        simp only [← P.map_comp_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
          P.map_zero, P.map_id, zero_comp, comp_zero, Category.id_comp, Iso.inv_hom_id_assoc,
          add_zero, zero_add]
        rw [← A.map_comp, ← A.map_comp, ← A.map_add, biprod.total, A.map_id] }
  have hw : P.map (biprod.desc φ (-r)) ≫ b.hom = w.hom ≫ A.map (biprod.desc φ' (-r')) := by
    have h1 : (biprod.desc φ (-r) : E ⊞ L ⟶ B) = biprod.fst ≫ φ - biprod.snd ≫ r := by
      ext <;> simp
    have h2 : (biprod.inl : E' ⟶ E' ⊞ L') ≫ biprod.desc φ' (-r') = φ' := by simp
    have h3 : (biprod.inr : L' ⟶ E' ⊞ L') ≫ biprod.desc φ' (-r') = -r' := by simp
    dsimp only [w]
    rw [Preadditive.add_comp]
    simp only [Category.assoc, ← A.map_comp, h2, h3]
    rw [h1, P.map_sub, Preadditive.sub_comp, P.map_comp, P.map_comp, Category.assoc, Category.assoc,
      he, hl, A.map_neg]
    simp only [Preadditive.comp_neg, sub_eq_add_neg]
  have hk : P.map (biprod.lift i u) ≫ w.hom = k.hom ≫ A.map (biprod.lift i' u') := by
    have h : (biprod.lift i' u' : K' ⟶ E' ⊞ L') = i' ≫ biprod.inl + u' ≫ biprod.inr := by
      ext <;> simp
    dsimp only [w]
    rw [Preadditive.comp_add, ← P.map_comp_assoc, ← P.map_comp_assoc, biprod.lift_fst,
      biprod.lift_snd, ← Category.assoc, hi, ← Category.assoc (P.map u), hu, h]
    simp only [Functor.map_add, Functor.map_comp, Preadditive.comp_add, Category.assoc]
  refine Stack.distinguished_of_local_fibre P _ _ ?_ reflect ?_
    (b.hom ≫ A.map δ ≫ (A.commShiftIso (1 : ℤ)).hom.app K' ≫ k.inv⟦(1 : ℤ)⟧') ?_
  · simp [biprod.lift_desc, comm]
  · intro f hf
    apply rigid
    · simpa only [Category.assoc, ← P.map_comp, biprod.lift_fst] using
        congrArg (fun z => z ≫ P.map biprod.fst) hf
    · simpa only [Category.assoc, ← P.map_comp, biprod.lift_snd] using
        congrArg (fun z => z ≫ P.map biprod.snd) hf
  · refine isomorphic_distinguished _ (A.map_distinguished _ ht) _ ?_
    refine Triangle.isoMk _ _ k w b hk hw ?_
    simp [← Functor.map_comp]

end HodgeAtoms
