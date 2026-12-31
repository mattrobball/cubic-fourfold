module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Transposing endomorphisms of a unit across an adjunction

A formal computation with two adjoint functors `L ⊣ R` between categories `DA` and `DB` that
contain categories `A` and `B` as full subcategories.
-/

public section

open CategoryTheory

namespace HodgeAtoms

variable {A B DA DB : Type*} [Category* A] [Category* B] [Category* DA] [Category* DB]

/-- Let `L ⊣ R` be adjoint functors between categories containing `A` and `B` as full
subcategories, let `uA : 1A ≅ OA`, `uB : 1B ≅ OB` and `ε : 1B ≅ L 1A`, and suppose that `L OA` is an
object `N` of `B`, that `R N` is an object `N'` of `A`, and that transposes of endomorphisms `k` of
`N` are maps `tr k : OA ⟶ N'` of `A`. Let `t i` be endomorphisms of `N` and `χ i` endomorphisms of
`OB` that correspond to each other under every map `N ⟶ OB`. If `m : G ≅ N'` sends `ι i` to
`tr (t i)`, then `R 1B` is isomorphic to `G`, so that `ι i` corresponds to the transpose of the
endomorphism of `1B` given by `χ i`. -/
theorem exists_directImage_unit_iso (sA : A ⥤ DA) (sB : B ⥤ DB) [sB.Full] [sB.Faithful]
    {L : DA ⥤ DB} {R : DB ⥤ DA} (adj : L ⊣ R) {OA G N' : A} {N OB : B} {oneA : DA} {oneB : DB}
    (uA : oneA ≅ sA.obj OA) (uB : oneB ≅ sB.obj OB) (ε : oneB ≅ L.obj oneA)
    (c : L.obj (sA.obj OA) ⟶ sB.obj N) [IsIso c] (e₁ : R.obj (sB.obj N) ≅ sA.obj N')
    (tr : (N ⟶ N) → (OA ⟶ N'))
    (htr : ∀ k : N ⟶ N, adj.homEquiv _ _ (c ≫ sB.map k) ≫ e₁.hom = sA.map (tr k))
    {I : Type*} (ι : I → (OA ⟶ G)) (t : I → (N ⟶ N)) (χ : I → (OB ⟶ OB))
    (hcomm : ∀ (a : N ⟶ OB) (i : I), t i ≫ a = a ≫ χ i)
    (m : G ≅ N') (hm : ∀ i, ι i ≫ m.hom = tr (t i)) :
    ∃ e : R.obj oneB ≅ sA.obj G, ∀ i, sA.map (ι i) ≫ e.inv =
      uA.inv ≫ adj.homEquiv _ _ (ε.inv ≫ uB.hom ≫ sB.map (χ i) ≫ uB.inv) := by
  let d : L.obj (sA.obj OA) ≅ sB.obj OB := L.mapIso uA.symm ≪≫ ε.symm ≪≫ uB
  let a : N ≅ OB := sB.preimageIso ((asIso c).symm ≪≫ d)
  have ha : c ≫ sB.map a.hom = L.map uA.inv ≫ ε.inv ≫ uB.hom := by
    have h : sB.map a.hom = inv c ≫ d.hom := sB.map_preimage _
    rw [h, IsIso.hom_inv_id_assoc]
    rfl
  refine ⟨R.mapIso (uB ≪≫ (sB.mapIso a).symm) ≪≫ e₁ ≪≫ sA.mapIso m.symm, fun i => ?_⟩
  have h₁ : sA.map (ι i) ≫ sA.map m.hom ≫ e₁.inv = adj.homEquiv _ _ (c ≫ sB.map (t i)) := by
    rw [← Functor.map_comp_assoc, hm, Iso.comp_inv_eq]
    exact (htr (t i)).symm
  have h₂ : (c ≫ sB.map (t i)) ≫ sB.map a.hom ≫ uB.inv =
      L.map uA.inv ≫ ε.inv ≫ uB.hom ≫ sB.map (χ i) ≫ uB.inv := by
    rw [Category.assoc, ← Functor.map_comp_assoc, hcomm, Functor.map_comp_assoc, reassoc_of% ha]
  calc sA.map (ι i) ≫ _ = (sA.map (ι i) ≫ sA.map m.hom ≫ e₁.inv) ≫
        R.map (sB.map a.hom ≫ uB.inv) := by
        simp
    _ = adj.homEquiv _ _ (L.map uA.inv ≫ ε.inv ≫ uB.hom ≫ sB.map (χ i) ≫ uB.inv) := by
        rw [h₁, ← Adjunction.homEquiv_naturality_right, h₂]
    _ = _ := Adjunction.homEquiv_naturality_left _ _ _

end HodgeAtoms
