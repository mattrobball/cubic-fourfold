module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- The commuting square of dual maps behind the base change of tautological inclusions, for
abstract categories and morphisms: it follows from naturality of the pullback-dual comparison,
the two dual descriptions of the inclusions, the compatibility of the ambient identification
and of the degree-one quotients, and the dual description of the base change of lines. -/
private theorem dual_square_of_base_change_facts
    {K₀ K K₁ : Type*} [Category K₀] [Category K] [Category K₁]
    (F : K₀ ⥤ K) (G : K₁ ⥤ K)
    {DEc DLc W Oc : K₀} {DFEc DFLc DL' DB O' : K} {U V : K₁}
    (di : DEc ⟶ DLc) (dFi : DFEc ⟶ DFLc) (dt : DL' ⟶ DFLc) (di' : DB ⟶ DL') (dα : DB ⟶ DFEc)
    (δE : F.obj DEc ≅ DFEc) (δL : F.obj DLc ≅ DFLc)
    (q : W ⟶ Oc) (q' : G.obj V ⟶ O') (c : DLc ≅ Oc) (c' : DL' ≅ O')
    (p : W ≅ DEc) (p' : G.obj V ≅ DB) (φ : F.obj Oc ≅ O') (β : G.obj U ≅ F.obj W) (ε : U ≅ V)
    (hnat : F.map di ≫ δL.hom = δE.hom ≫ dFi)
    (hincl : p.hom ≫ di ≫ c.hom = q)
    (hincl' : p'.hom ≫ di' ≫ c'.hom = q')
    (hC : dα ≫ δE.inv ≫ F.map p.inv = p'.inv ≫ G.map ε.inv ≫ β.hom)
    (hφ : β.hom ≫ F.map q ≫ φ.hom = G.map ε.hom ≫ q')
    (ht : dt ≫ δL.inv ≫ F.map c.hom = c'.hom ≫ φ.inv) :
    dα ≫ dFi = di' ≫ dt := by
  have h1 : dFi ≫ δL.inv = δE.inv ≫ F.map di := by
    rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
  have h2 : di ≫ c.hom = p.inv ≫ q := by rw [← hincl, Iso.inv_hom_id_assoc]
  have h3 : di' ≫ c'.hom = p'.inv ≫ q' := by rw [← hincl', Iso.inv_hom_id_assoc]
  have h4 : β.hom ≫ F.map q = G.map ε.hom ≫ q' ≫ φ.inv := by
    rw [← Category.assoc (G.map ε.hom), ← hφ, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  apply (cancel_mono (δL.inv ≫ F.map c.hom)).1
  rw [Category.assoc, Category.assoc, reassoc_of% h1, ← F.map_comp, h2, F.map_comp,
    reassoc_of% hC, h4, ht, reassoc_of% h3, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id,
    Category.id_comp]

/-- Two inclusions of finite locally free sheaves are compatible under a base change `F` when
their duals are described by quotient maps that are compatible under `F`, and the dual of the
comparison of the subsheaves is the inverse of the comparison of the quotient sheaves. The
functors `F` and `G` are free variables, so applying this to pullback functors unfolds nothing. -/
theorem flf_inclusion_baseChange_of_dual_facts {X₀ X Y : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf X₀ ⥤ FiniteLocallyFreeSheaf X)
    (G : FiniteLocallyFreeSheaf Y ⥤ FiniteLocallyFreeSheaf X)
    (δ : ∀ E : FiniteLocallyFreeSheaf X₀,
      F.obj (FiniteLocallyFreeSheaf.dual E) ≅ FiniteLocallyFreeSheaf.dual (F.obj E))
    (hδ : ∀ {A B : FiniteLocallyFreeSheaf X₀} (m : A ⟶ B),
      F.map (FiniteLocallyFreeSheaf.dualFunctor.map m.op) ≫ (δ A).hom =
        (δ B).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map (X := .op (F.obj B))
          (Y := .op (F.obj A)) (F.map m).op)
    {Lc Ec Oc : FiniteLocallyFreeSheaf X₀} {W : FiniteLocallyFreeSheaf X₀}
    {L' B O' : FiniteLocallyFreeSheaf X} {U V : FiniteLocallyFreeSheaf Y}
    (i : Lc ⟶ Ec) (i' : L' ⟶ B) (t : F.obj Lc ≅ L') (α : F.obj Ec ≅ B)
    (q : W ⟶ Oc) (q' : G.obj V ⟶ O')
    (c : FiniteLocallyFreeSheaf.dual Lc ≅ Oc) (c' : FiniteLocallyFreeSheaf.dual L' ≅ O')
    (p : W ≅ FiniteLocallyFreeSheaf.dual Ec) (p' : G.obj V ≅ FiniteLocallyFreeSheaf.dual B)
    (φ : F.obj Oc ≅ O') (β : G.obj U ≅ F.obj W) (ε : U ≅ V)
    (hincl : p.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map i.op ≫ c.hom = q)
    (hincl' : p'.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map i'.op ≫ c'.hom = q')
    (hC : FiniteLocallyFreeSheaf.dualFunctor.map α.hom.op ≫ (δ Ec).inv ≫ F.map p.inv =
      p'.inv ≫ G.map ε.inv ≫ β.hom)
    (hφ : β.hom ≫ F.map q ≫ φ.hom = G.map ε.hom ≫ q')
    (ht : FiniteLocallyFreeSheaf.dualFunctor.map t.hom.op ≫ (δ Lc).inv ≫ F.map c.hom =
      c'.hom ≫ φ.inv) :
    F.map i ≫ α.hom = t.hom ≫ i' := by
  have key : ∀ {A C : FiniteLocallyFreeSheaf X} (a b : A ⟶ C),
      FiniteLocallyFreeSheaf.dualFunctor.map a.op =
        FiniteLocallyFreeSheaf.dualFunctor.map b.op → a = b := by
    intro A C a b hab
    rw [← FiniteLocallyFreeSheaf.dualEquiv_inverse] at hab
    exact Quiver.Hom.op_inj
      ((FiniteLocallyFreeSheaf.dualEquiv (X := X)).inverse.map_injective hab)
  have hmc : ∀ {A C E : FiniteLocallyFreeSheaf X} (a : A ⟶ C) (b : C ⟶ E),
      FiniteLocallyFreeSheaf.dualFunctor.map (a ≫ b).op =
        FiniteLocallyFreeSheaf.dualFunctor.map b.op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map a.op := fun a b => by
    rw [CategoryTheory.op_comp, Functor.map_comp]
  refine key _ _ ((hmc _ _).trans (Eq.trans ?_ (hmc t.hom i').symm))
  exact dual_square_of_base_change_facts F G
    (FiniteLocallyFreeSheaf.dualFunctor.map i.op)
    (FiniteLocallyFreeSheaf.dualFunctor.map (F.map i).op)
    (FiniteLocallyFreeSheaf.dualFunctor.map t.hom.op)
    (FiniteLocallyFreeSheaf.dualFunctor.map i'.op)
    (FiniteLocallyFreeSheaf.dualFunctor.map α.hom.op)
    (δ Ec) (δ Lc) q q' c c' p p' φ β ε (hδ i) hincl hincl' hC hφ ht

end HodgeAtoms.Stack
