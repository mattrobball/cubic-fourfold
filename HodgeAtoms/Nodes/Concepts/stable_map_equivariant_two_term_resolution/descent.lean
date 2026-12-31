module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.CommSq

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms

variable {C E : Type*} [Category* C] [Category* E]
  (P A : C ⥤ E) {B F : C} (q : B ⟶ F)
  (b : P.obj B ≅ A.obj B)
/-- A square over an epimorphism transports the identity law between equal indices
of a family of functors. -/
theorem unitLawAlongEpi {I : Type*} (U : I → C ⥤ E) {i j k : I} (hi : k = i) (hj : j = k)
    [Epi ((U k).map q)] {x : (U i).obj B ⟶ (U j).obj B} {y : (U i).obj F ⟶ (U j).obj F}
    (h : CommSq ((U i).map q) x y ((U j).map q)) (hx : HEq x (𝟙 ((U k).obj B))) :
    HEq y (𝟙 ((U k).obj F)) := by
  subst i j
  apply heq_of_eq
  rw [← cancel_epi ((U k).map q), h.w, eq_of_heq hx, Category.id_comp, Category.comp_id]

variable [Preadditive C] [Preadditive E] [P.Additive] [A.Additive]

/-- A left adjoint sends the factorization property of a quotient to the analogous
property for the image. -/
theorem adjointDescThroughQuotient {G : E ⥤ C} (adj : P ⊣ G) {N : C} (d : N ⟶ B)
    (h : ∀ (W : C) (u : B ⟶ W), d ≫ u = 0 → ∃ v : F ⟶ W, q ≫ v = u)
    {W : E} (u : P.obj B ⟶ W) (hu : P.map d ≫ u = 0) :
    ∃ v : P.obj F ⟶ W, P.map q ≫ v = u := by
  obtain ⟨v,hv⟩ := h (G.obj W) (adj.homEquiv _ _ u) (by
    rw [← adj.homEquiv_naturality_left, hu, adj.homAddEquiv_zero])
  refine ⟨(adj.homEquiv _ _).symm v,(adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, hv]

/-- Two additive left adjoints carry an intertwining square to an isomorphism of
the corresponding quotients compatible with the quotient maps. -/
theorem equivariantQuotientIso [Epi q] {G H : E ⥤ C} (p : P ⊣ G) (a : A ⊣ H)
    {N : C} (d : N ⟶ B) (n : P.obj N ≅ A.obj N)
    (hd : P.map d ≫ b.hom = n.hom ≫ A.map d) (hz : d ≫ q = 0)
    (h : ∀ (W : C) (u : B ⟶ W), d ≫ u = 0 → ∃ v : F ⟶ W, q ≫ v = u) :
    ∃ e : P.obj F ≅ A.obj F, P.map q ≫ e.hom = b.hom ≫ A.map q := by
  have : P.PreservesEpimorphisms := Functor.preservesEpimorphisms_of_adjunction p
  have : A.PreservesEpimorphisms := Functor.preservesEpimorphisms_of_adjunction a
  obtain ⟨u,hu⟩ := adjointDescThroughQuotient P q p d h (b.hom ≫ A.map q) (by
    rw [← Category.assoc, hd, Category.assoc, ← A.map_comp, hz, A.map_zero, comp_zero])
  obtain ⟨v,hv⟩ := adjointDescThroughQuotient A q a d h (b.inv ≫ P.map q) (by
    rw [← cancel_epi n.hom, ← Category.assoc, ← hd, Category.assoc, b.hom_inv_id_assoc,
      ← P.map_comp, hz, P.map_zero, comp_zero])
  refine ⟨⟨u,v,?_,?_⟩,hu⟩
  · rw [← cancel_epi (P.map q), ← Category.assoc, hu, Category.assoc, hv,
      b.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi (A.map q), ← Category.assoc, hv, Category.assoc, hu,
      b.inv_hom_id_assoc, Category.comp_id]

end HodgeAtoms
