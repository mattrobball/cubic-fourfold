module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualizedSquare
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Abstract categorical identity showing that dualizing a base-change isomorphism between
duals of involutive objects recovers the inverse of the original isomorphism. -/
theorem dual_baseChange_cancel_cat {K L : Type*} [Category K] [Category L]
    (DK : Kᵒᵖ ⥤ K) (DL : Lᵒᵖ ⥤ L)
    (ηK : ∀ X : K, X ≅ DK.obj (op (DK.obj (op X))))
    (ηL : ∀ X : L, X ≅ DL.obj (op (DL.obj (op X))))
    (hnatK : ∀ {A B : K} (m : A ⟶ B),
      m ≫ (ηK B).hom = (ηK A).hom ≫ DK.map (DK.map m.op).op)
    (P : L ⥤ K)
    (δ : ∀ X : L, P.obj (DL.obj (op X)) ≅ DK.obj (op (P.obj X)))
    (hδ_nat : ∀ {A B : L} (m : A ⟶ B),
      P.map (DL.map m.op) ≫ (δ A).hom = (δ B).hom ≫ DK.map (P.map m).op)
    {A B : L} {A' B' : K}
    (sA : A ≅ DL.obj (op B))
    (sA' : A' ≅ DK.obj (op B'))
    (φ : P.obj B ≅ B')
    (hηδ : P.map (ηL B).hom ≫ (δ (DL.obj (op B))).hom =
      (ηK (P.obj B)).hom ≫ DK.map (δ B).hom.op) :
    ((ηK B').hom ≫ DK.map sA'.hom.op) ≫
      DK.map (P.map sA.hom ≫ (δ B).hom ≫ DK.map φ.inv.op ≫ sA'.inv).op ≫
      (δ A).inv ≫
      P.map (DL.map sA.inv.op ≫ (ηL B).inv) = φ.inv := by
  simp only [op_comp, CategoryTheory.Functor.map_comp, Category.assoc]
  have hsA' : DK.map sA'.hom.op ≫ DK.map sA'.inv.op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
      CategoryTheory.Functor.map_id]
  rw [reassoc_of% hsA']
  rw [← reassoc_of% (hnatK φ.inv)]
  have hnat_s : DK.map (P.map sA.hom).op ≫ (δ A).inv =
      (δ (DL.obj (op B))).inv ≫ P.map (DL.map sA.hom.op) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hδ_nat sA.hom).symm
  rw [reassoc_of% hnat_s]
  have hsA : P.map (DL.map sA.hom.op) ≫ P.map (DL.map sA.inv.op) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp,
      Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hsA]
  have hmid : (ηK (P.obj B)).hom ≫ DK.map (δ B).hom.op ≫
      (δ (DL.obj (op B))).inv ≫ P.map (ηL B).inv = 𝟙 _ := by
    rw [← Category.assoc, ← hηδ, Category.assoc, Iso.hom_inv_id_assoc,
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rw [hmid, Category.comp_id]

/-- Transport form of `dual_baseChange_cancel_cat`: the comparison of dual objects after a
base change, stated for named maps `T`, `c` and `c'` in abstract categories. -/
theorem dual_baseChange_transport_cat {K L : Type*} [Category K] [Category L]
    (DK : Kᵒᵖ ⥤ K) (DL : Lᵒᵖ ⥤ L)
    (ηK : ∀ X : K, X ≅ DK.obj (op (DK.obj (op X))))
    (ηL : ∀ X : L, X ≅ DL.obj (op (DL.obj (op X))))
    (hnatK : ∀ {A B : K} (m : A ⟶ B),
      m ≫ (ηK B).hom = (ηK A).hom ≫ DK.map (DK.map m.op).op)
    (P : L ⥤ K)
    (δ : ∀ X : L, P.obj (DL.obj (op X)) ≅ DK.obj (op (P.obj X)))
    (hδ_nat : ∀ {A B : L} (m : A ⟶ B),
      P.map (DL.map m.op) ≫ (δ A).hom = (δ B).hom ≫ DK.map (P.map m).op)
    {A B : L} {A' B' : K}
    (sA : A ≅ DL.obj (op B))
    (sA' : A' ≅ DK.obj (op B'))
    (φ : P.obj B ≅ B')
    (hηδ : P.map (ηL B).hom ≫ (δ (DL.obj (op B))).hom =
      (ηK (P.obj B)).hom ≫ DK.map (δ B).hom.op)
    {T : P.obj A ⟶ A'}
    (hT : P.map sA.hom ≫ (δ B).hom ≫ DK.map φ.inv.op ≫ sA'.inv = T)
    {c : DL.obj (op A) ⟶ B} (hc : c = DL.map sA.inv.op ≫ (ηL B).inv)
    {c' : DK.obj (op A') ⟶ B'} (hc' : c' = DK.map sA'.inv.op ≫ (ηK B').inv) :
    DK.map T.op ≫ (δ A).inv ≫ P.map c = c' ≫ φ.inv := by
  have hcancel : (c' ≫ (ηK B').hom) ≫ DK.map sA'.hom.op = 𝟙 _ := by
    rw [hc', Category.assoc (DK.map sA'.inv.op), Iso.inv_hom_id, Category.comp_id,
      ← CategoryTheory.Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
      CategoryTheory.Functor.map_id]
  subst hT hc
  have h := dual_baseChange_cancel_cat DK DL ηK ηL hnatK P δ hδ_nat sA sA' φ hηδ
  generalize DK.map (P.map sA.hom ≫ (δ B).hom ≫ DK.map φ.inv.op ≫ sA'.inv).op ≫
    (δ A).inv ≫ P.map (DL.map sA.inv.op ≫ (ηL B).inv) = M at h ⊢
  rw [← h, ← Category.assoc c', ← Category.assoc c', hcancel, Category.id_comp]

/-- Dualizing an isomorphism `T : P A ≅ A'` built from duality identifications of `A`, `A'`
with the duals of `B`, `B'` and an isomorphism `P B ≅ B'` recovers the inverse of the latter,
for any functor `P` of finite locally free sheaves with a natural dual comparison `δ`. -/
theorem dual_baseChange_transport_flf {X Y : Scheme.{u}}
    (P : FiniteLocallyFreeSheaf Y ⥤ FiniteLocallyFreeSheaf X)
    (δ : ∀ E : FiniteLocallyFreeSheaf Y,
      P.obj (FiniteLocallyFreeSheaf.dual E) ≅ FiniteLocallyFreeSheaf.dual (P.obj E))
    (hδ : ∀ {E F : FiniteLocallyFreeSheaf Y} (g : E ⟶ F),
      P.map (FiniteLocallyFreeSheaf.dualFunctor.map g.op) ≫ (δ E).hom =
        (δ F).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map (X := .op (P.obj F))
          (Y := .op (P.obj E)) (P.map g).op)
    (hηδ : ∀ E : FiniteLocallyFreeSheaf Y,
      P.map (FiniteLocallyFreeSheaf.evalIso E).hom ≫ (δ (FiniteLocallyFreeSheaf.dual E)).hom =
        (FiniteLocallyFreeSheaf.evalIso (P.obj E)).hom ≫
          ObjectProperty.homMk ((MonoidalClosed.pre (δ E).hom.hom).app (𝟙_ X.Modules)))
    {A B : FiniteLocallyFreeSheaf Y} {A' B' : FiniteLocallyFreeSheaf X}
    (sA : A ≅ FiniteLocallyFreeSheaf.dual B) (sA' : A' ≅ FiniteLocallyFreeSheaf.dual B')
    (φ : P.obj B ≅ B') (T : P.obj A ≅ A')
    (hT : P.map sA.hom ≫ (δ B).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map φ.inv.op ≫ sA'.inv = T.hom) :
    FiniteLocallyFreeSheaf.dualFunctor.map T.hom.op ≫ (δ A).inv ≫
        P.map ((FiniteLocallyFreeSheaf.dualIsoOfIso sA).symm ≪≫
          (FiniteLocallyFreeSheaf.evalIso B).symm).hom =
      ((FiniteLocallyFreeSheaf.dualIsoOfIso sA').symm ≪≫
        (FiniteLocallyFreeSheaf.evalIso B').symm).hom ≫ φ.inv := by
  have hc : ((FiniteLocallyFreeSheaf.dualIsoOfIso sA).symm ≪≫
        (FiniteLocallyFreeSheaf.evalIso B).symm).hom =
      FiniteLocallyFreeSheaf.dualFunctor.map sA.inv.op ≫
        (FiniteLocallyFreeSheaf.evalIso B).inv := by
    rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, FiniteLocallyFreeSheaf.dualIsoOfIso_inv]
    rfl
  have hc' : ((FiniteLocallyFreeSheaf.dualIsoOfIso sA').symm ≪≫
        (FiniteLocallyFreeSheaf.evalIso B').symm).hom =
      FiniteLocallyFreeSheaf.dualFunctor.map sA'.inv.op ≫
        (FiniteLocallyFreeSheaf.evalIso B').inv := by
    rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, FiniteLocallyFreeSheaf.dualIsoOfIso_inv]
    rfl
  exact dual_baseChange_transport_cat
    (K := FiniteLocallyFreeSheaf X) (L := FiniteLocallyFreeSheaf Y)
    FiniteLocallyFreeSheaf.dualFunctor FiniteLocallyFreeSheaf.dualFunctor
    (fun E => FiniteLocallyFreeSheaf.evalIso E) (fun E => FiniteLocallyFreeSheaf.evalIso E)
    (fun m => FiniteLocallyFreeSheaf.evalIso_naturality m)
    P (fun E => δ E) (fun m => hδ m)
    (B := B) (B' := B') sA sA' φ
    ((hηδ B).trans (congrArg (fun t => (FiniteLocallyFreeSheaf.evalIso (P.obj B)).hom ≫ t)
      (dualFunctor_map_op_eq (δ B).hom).symm))
    (T := T.hom) hT hc hc'

end HodgeAtoms.Stack
