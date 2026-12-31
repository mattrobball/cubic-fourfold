module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso
import Mathlib.Tactic.CategoryTheory.Reassoc

public section

open CategoryTheory

namespace HodgeAtoms

/-- Conjugating an isomorphism of functor values by an isomorphism `j : L ≅ K` turns a map out of
`K` which intertwines it into a map out of `L` which intertwines the conjugate. -/
theorem intertwine_conj_iso {C D : Type*} [Category* C] [Category* D] (F A : C ⥤ D) {L K M : C}
    (j : L ≅ K) (φ : K ⟶ M) (δ : F.obj K ≅ A.obj K) (γ : F.obj M ⟶ A.obj M)
    (h : F.map φ ≫ γ = δ.hom ≫ A.map φ) :
    F.map (j.hom ≫ φ) ≫ γ =
      (F.mapIso j ≪≫ δ ≪≫ A.mapIso j.symm).hom ≫ A.map (j.hom ≫ φ) := by
  simp only [Functor.map_comp, Category.assoc, h, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← A.map_comp_assoc, j.inv_hom_id, A.map_id, Category.id_comp]

/-- Maps between the end terms of two composites of three commute with the composites if they
commute with the three parts. -/
theorem conj_iso_naturality {D : Type*} [Category* D] {X₁ X₂ Y₁ Y₂ U₁ U₂ V₁ V₂ : D}
    (e : U₁ ≅ X₁) (e' : U₂ ≅ X₂) (g : V₁ ≅ Y₁) (g' : V₂ ≅ Y₂) (α : U₁ ≅ V₁) (α' : U₂ ≅ V₂)
    (p : X₂ ⟶ X₁) (q : Y₂ ⟶ Y₁) (a : U₂ ⟶ U₁) (b : V₂ ⟶ V₁)
    (h₁ : a ≫ e.hom = e'.hom ≫ p) (h₂ : b ≫ g.hom = g'.hom ≫ q)
    (h : a ≫ α.hom = α'.hom ≫ b) :
    p ≫ (e.symm ≪≫ α ≪≫ g).hom = (e'.symm ≪≫ α' ≪≫ g').hom ≫ q := by
  apply (cancel_epi e'.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% h₁, Iso.hom_inv_id_assoc, ← h₂, reassoc_of% h]

/-- Transfer of a compatibility square between a descent map `δ` and a map `χ` of models along a
map `f : K' ⟶ K` of models which becomes an isomorphism after localization. -/
theorem presentation_square_transfer {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] (Q : C ⥤ C') (Q' : D ⥤ D') (LP LA : C' ⥤ D') (FP FA : C ⥤ D)
    (cP : Q ⋙ LP ⟶ FP ⋙ Q') (cA : Q ⋙ LA ⟶ FA ⋙ Q') {K K' : C} {E : C'} (f : K' ⟶ K)
    (π : Q.obj K' ≅ Q.obj K) (hπ : π.hom = Q.map f) (i : Q.obj K ≅ E) (δ : LP.obj E ⟶ LA.obj E)
    (χ : FP.obj K ⟶ FA.obj K) (χ' : FP.obj K' ⟶ FA.obj K') (hχ : FP.map f ≫ χ = χ' ≫ FA.map f)
    [Mono (Q'.map (FA.map f))]
    (h : LP.map i.hom ≫ δ ≫ LA.map i.inv ≫ cA.app K = cP.app K ≫ Q'.map χ) :
    LP.map (π ≪≫ i).hom ≫ δ ≫ LA.map (π ≪≫ i).inv ≫ cA.app K' = cP.app K' ≫ Q'.map χ' := by
  have hA : LA.map (Q.map f) ≫ cA.app K = cA.app K' ≫ Q'.map (FA.map f) := cA.naturality f
  have hP : LP.map (Q.map f) ≫ cP.app K = cP.app K' ≫ Q'.map (FP.map f) := cP.naturality f
  have hinv : LA.map (π ≪≫ i).inv ≫ LA.map (Q.map f) = LA.map i.inv := by
    rw [← LA.map_comp, ← hπ, Iso.trans_inv, Category.assoc, π.inv_hom_id, Category.comp_id]
  apply (cancel_mono (Q'.map (FA.map f))).mp
  calc (LP.map (π ≪≫ i).hom ≫ δ ≫ LA.map (π ≪≫ i).inv ≫ cA.app K') ≫ Q'.map (FA.map f)
      = LP.map (π ≪≫ i).hom ≫ δ ≫ (LA.map (π ≪≫ i).inv ≫ LA.map (Q.map f)) ≫ cA.app K := by
        simp only [Category.assoc, hA]
    _ = LP.map (Q.map f) ≫ LP.map i.hom ≫ δ ≫ LA.map i.inv ≫ cA.app K := by
        rw [hinv, Iso.trans_hom, hπ, LP.map_comp, Category.assoc]
    _ = cP.app K' ≫ Q'.map (FP.map f ≫ χ) := by
        rw [h, reassoc_of% hP, Q'.map_comp]
    _ = (cP.app K' ≫ Q'.map χ') ≫ Q'.map (FA.map f) := by
        rw [hχ, Q'.map_comp, Category.assoc]

end HodgeAtoms
