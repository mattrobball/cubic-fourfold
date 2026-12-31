module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action

/-!
# The projection morphism at the unit for an object in degree zero

A formal criterion: if the right adjoint sends the unit to a coproduct of copies of the unit, and
the image of `H` to a coproduct of copies of `H` along the corresponding maps, the projection
morphism at the unit and `H` is an isomorphism.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HodgeAtoms

/-- A cofan isomorphic to a coproduct cofan is a coproduct cofan. -/
theorem nonempty_isColimit_cofan_of_iso {C I : Type*} [Category* C] {X X' : I → C}
    {P P' : C} (i : ∀ j, X j ⟶ P) (h : IsColimit (Cofan.mk P i)) (a : ∀ j, X' j ≅ X j)
    (e : P ≅ P') (i' : ∀ j, X' j ⟶ P') (hi : ∀ j, i' j = (a j).hom ≫ i j ≫ e.hom) :
    Nonempty (IsColimit (Cofan.mk P' i')) := by
  refine ⟨mkCofanColimit _
    (fun t => e.inv ≫ Cofan.IsColimit.desc h (fun j => (a j).inv ≫ t.inj j)) ?_ ?_⟩
  · intro t j
    have h1 : i j ≫ Cofan.IsColimit.desc h (fun j => (a j).inv ≫ t.inj j) =
        (a j).inv ≫ t.inj j := Cofan.IsColimit.fac h _ j
    change i' j ≫ e.inv ≫ _ = _
    rw [hi, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, h1, Iso.hom_inv_id_assoc]
  · intro t m hm
    rw [Iso.eq_inv_comp]
    refine Cofan.IsColimit.hom_ext h _ _ fun j => ?_
    refine Eq.trans ?_ (Cofan.IsColimit.fac h _ j).symm
    rw [Iso.eq_inv_comp]
    refine Eq.trans ?_ (hm j)
    change (a j).hom ≫ i j ≫ e.hom ≫ m = i' j ≫ m
    rw [hi, Category.assoc, Category.assoc]

/-- A map between coproducts that matches the coproduct inclusions is an isomorphism. -/
private theorem isIso_of_isColimit_cofan {C I : Type*} [Category* C] {X : I → C} {P Q : C}
    (i : ∀ j, X j ⟶ P) (h : IsColimit (Cofan.mk P i)) (q : ∀ j, X j ⟶ Q)
    (h' : IsColimit (Cofan.mk Q q)) (m : P ⟶ Q) (hm : ∀ j, i j ≫ m = q j) : IsIso m := by
  have key : m = (h.coconePointUniqueUpToIso h').hom :=
    Cofan.IsColimit.hom_ext h _ _ fun j =>
      (hm j).trans (h.comp_coconePointUniqueUpToIso_hom h' ⟨j⟩).symm
  rw [key]
  infer_instance

variable {A B DA DB : Type*} [Category* A] [Category* B] [Category* DA] [MonoidalCategory DA]
  [Category* DB] [MonoidalCategory DB]

/-- Transposes of actions of endomorphisms of the unit on an object in degree zero. -/
private theorem unit_projection_single_leg (sA : A ⥤ DA) (sB : B ⥤ DB) (L : DA ⥤ DB)
    [L.Monoidal] {R : DB ⥤ DA} (adj : L ⊣ R) {H N' : A} {N : B}
    (c : L.obj (sA.obj H) ⟶ sB.obj N) (e₁ : R.obj (sB.obj N) ⟶ sA.obj N')
    (tr : (N ⟶ N) → (H ⟶ N'))
    (htr : ∀ k : N ⟶ N, adj.homEquiv _ _ (c ≫ sB.map k) ≫ e₁ = sA.map (tr k))
    (d : L.obj (𝟙_ DA) ⟶ 𝟙_ DB) (t : N ⟶ N)
    (hact : (λ_ (sB.obj N)).inv ≫ (((Functor.Monoidal.εIso L).hom ≫ d) ▷ sB.obj N) ≫
      (λ_ (sB.obj N)).hom = sB.map t) :
    ((λ_ (sA.obj H)).inv ≫ (adj.homEquiv _ _ d ▷ sA.obj H)) ≫
        adj.homEquiv (R.obj (𝟙_ DB) ⊗ sA.obj H) (𝟙_ DB ⊗ L.obj (sA.obj H))
          ((Functor.Monoidal.μIso L (R.obj (𝟙_ DB)) (sA.obj H)).inv ≫
            (adj.counit.app (𝟙_ DB) ⊗ₘ 𝟙 (L.obj (sA.obj H)))) ≫
          R.map ((λ_ (L.obj (sA.obj H))).hom ≫ c) ≫ e₁ = sA.map (tr t) := by
  have h1 := unit_projection_transpose L adj (sA.obj H) d
  have h2 := unit_action_naturality ((Functor.Monoidal.εIso L).hom ≫ d) c
  rw [← htr, ← hact, ← h2]
  refine Eq.trans ?_ (congrArg (· ≫ e₁) (adj.homEquiv_naturality_right _ c).symm)
  rw [← h1]
  simp only [Category.assoc, Functor.map_comp]

/-- Let `L ⊣ R` be an adjunction with `L` monoidal, and let `sA`, `sB` be functors to the two
categories (objects in degree zero). Suppose `R 𝟙` is a coproduct `G` of copies of the unit along
the transposes of maps `d i : L 𝟙 ⟶ 𝟙`, that `L H` and its image under `R` are the objects `N` and
`N'` in degree zero, that `d i` acts on `N` as `t i`, and that the transposes of the `t i` exhibit
`N'` as a coproduct of copies of `H`. Then the projection morphism `R 𝟙 ⊗ H ⟶ R (𝟙 ⊗ L H)` is an
isomorphism. -/
theorem isIso_unit_projection_single (sA : A ⥤ DA) (sB : B ⥤ DB) (L : DA ⥤ DB) [L.Monoidal]
    {R : DB ⥤ DA} (adj : L ⊣ R) {I : Type*} {OA G H N' : A} {N : B}
    (uA : 𝟙_ DA ≅ sA.obj OA) (e : R.obj (𝟙_ DB) ≅ sA.obj G) (ι : I → (OA ⟶ G))
    (hG : IsColimit (Cofan.mk G ι)) (d : I → (L.obj (𝟙_ DA) ⟶ 𝟙_ DB))
    (he : ∀ i, sA.map (ι i) ≫ e.inv = uA.inv ≫ adj.homEquiv _ _ (d i))
    [PreservesColimit (Discrete.functor fun _ : I => OA) sA]
    [PreservesColimit (Discrete.functor fun _ : I => H) sA]
    [PreservesColimit (Discrete.functor fun _ : I => sA.obj OA) (tensorRight (sA.obj H))]
    (c : L.obj (sA.obj H) ⟶ sB.obj N) [IsIso c] (e₁ : R.obj (sB.obj N) ≅ sA.obj N')
    (tr : (N ⟶ N) → (H ⟶ N'))
    (htr : ∀ k : N ⟶ N, adj.homEquiv _ _ (c ≫ sB.map k) ≫ e₁.hom = sA.map (tr k))
    (t : I → (N ⟶ N))
    (hact : ∀ i, (λ_ (sB.obj N)).inv ≫ (((Functor.Monoidal.εIso L).hom ≫ d i) ▷ sB.obj N) ≫
      (λ_ (sB.obj N)).hom = sB.map (t i))
    (hN : IsColimit (Cofan.mk N' fun i => tr (t i))) :
    IsIso (adj.homEquiv (R.obj (𝟙_ DB) ⊗ sA.obj H) (𝟙_ DB ⊗ L.obj (sA.obj H))
      ((Functor.Monoidal.μIso L (R.obj (𝟙_ DB)) (sA.obj H)).inv ≫
        (adj.counit.app (𝟙_ DB) ⊗ₘ 𝟙 (L.obj (sA.obj H))))) := by
  have h1 := isColimitCofanMkObjOfIsColimit (tensorRight (sA.obj H)) _ _
    (isColimitCofanMkObjOfIsColimit sA _ _ hG)
  obtain ⟨h2⟩ := nonempty_isColimit_cofan_of_iso _ h1
    (X' := fun _ : I => sA.obj H)
    (fun _ => (λ_ (sA.obj H)).symm ≪≫ whiskerRightIso uA (sA.obj H))
    (whiskerRightIso e.symm (sA.obj H))
    (fun i => (λ_ (sA.obj H)).inv ≫ (adj.homEquiv _ _ (d i) ▷ sA.obj H)) (fun i => by
      have h3 : adj.homEquiv _ _ (d i) = uA.hom ≫ sA.map (ι i) ≫ e.inv := by
        rw [he, Iso.hom_inv_id_assoc]
      rw [h3, comp_whiskerRight, comp_whiskerRight]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
      rfl)
  have h4 := isIso_of_isColimit_cofan _ h2 _ (isColimitCofanMkObjOfIsColimit sA _ _ hN) _
    fun i => unit_projection_single_leg sA sB L adj c e₁.hom tr htr (d i) (t i) (hact i)
  exact IsIso.of_isIso_comp_right _ (R.map ((λ_ (L.obj (sA.obj H))).hom ≫ c) ≫ e₁.hom)

end HodgeAtoms
