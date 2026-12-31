module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Rewriting a composable projection identity after an arbitrary following morphism. -/
theorem grrCompProjection {C : Type*} [Category C] {X Y Z : C}
    (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z) (h : a ≫ b = c)
    {W : C} (g : Z ⟶ W) : a ≫ b ≫ g = c ≫ g := by
  rw [← Category.assoc, h]
/-- A morphism of bounded complexes of Cartesian finite locally free modules on a stack. -/
structure StackBoundedLocallyFreeComplexMap {X : StackInGroupoids.{u}}
    (K L : StackBoundedLocallyFreeComplex X) where
  complexMap : K.complex ⟶ L.complex

namespace StackBoundedLocallyFreeComplexMap

variable {X : StackInGroupoids.{u}} {K L : StackBoundedLocallyFreeComplex X}

/-- The induced morphism of small étale complexes. -/
noncomputable def etaleMap (f : StackBoundedLocallyFreeComplexMap K L) :
    K.etale ⟶ L.etale where
  f i := (K.etaleIso i).inv ≫
    stackFiniteLocallyFree_toEtaleMap
      ((K.termIso i).hom ≫ f.complexMap.f i ≫ (L.termIso i).inv) ≫
    (L.etaleIso i).hom
  comm' i j hij := by
    let κ (i : ℤ) : (K.term i).carrier ⟶ (L.term i).carrier :=
      (K.termIso i).hom ≫ f.complexMap.f i ≫ (L.termIso i).inv
    let Kbig (i j : ℤ) : (K.term i).carrier ⟶ (K.term j).carrier :=
      (K.termIso i).hom ≫ K.complex.d i j ≫ (K.termIso j).inv
    let Lbig (i j : ℤ) : (L.term i).carrier ⟶ (L.term j).carrier :=
      (L.termIso i).hom ≫ L.complex.d i j ≫ (L.termIso j).inv
    have hKd : K.etale.d i j =
        (K.etaleIso i).inv ≫ stackFiniteLocallyFree_toEtaleMap (Kbig i j) ≫
          (K.etaleIso j).hom := by
      have h := K.differential i j
      calc
        K.etale.d i j = (K.etaleIso i).inv ≫ (K.etaleIso i).hom ≫ K.etale.d i j := by
          rw [Iso.inv_hom_id_assoc]
        _ = (K.etaleIso i).inv ≫
              (stackFiniteLocallyFree_toEtaleMap (Kbig i j) ≫ (K.etaleIso j).hom) := by
          rw [h]
        _ = (K.etaleIso i).inv ≫ stackFiniteLocallyFree_toEtaleMap (Kbig i j) ≫
              (K.etaleIso j).hom := rfl
    have hLd : (L.etaleIso i).hom ≫ L.etale.d i j =
        stackFiniteLocallyFree_toEtaleMap (Lbig i j) ≫ (L.etaleIso j).hom := by
      have h := L.differential i j
      have h' := h
      dsimp only [Lbig]
      simpa only using h'
    have hκL : κ i ≫ Lbig i j =
        (K.termIso i).hom ≫ K.complex.d i j ≫ f.complexMap.f j ≫ (L.termIso j).inv := by
      dsimp only [κ, Lbig]
      calc
        ((K.termIso i).hom ≫ f.complexMap.f i ≫ (L.termIso i).inv) ≫
            ((L.termIso i).hom ≫ L.complex.d i j ≫ (L.termIso j).inv)
            = (K.termIso i).hom ≫ f.complexMap.f i ≫
                ((L.termIso i).inv ≫ (L.termIso i).hom) ≫
                L.complex.d i j ≫ (L.termIso j).inv := by
              simp only [Category.assoc]
        _ = (K.termIso i).hom ≫ f.complexMap.f i ≫
              L.complex.d i j ≫ (L.termIso j).inv := by
              rw [Iso.inv_hom_id, Category.id_comp]
        _ = (K.termIso i).hom ≫
              (f.complexMap.f i ≫ L.complex.d i j) ≫ (L.termIso j).inv := by
              simp only [Category.assoc]
        _ = (K.termIso i).hom ≫
              (K.complex.d i j ≫ f.complexMap.f j) ≫ (L.termIso j).inv := by
              rw [f.complexMap.comm i j]
        _ = (K.termIso i).hom ≫ K.complex.d i j ≫
              f.complexMap.f j ≫ (L.termIso j).inv := by
              simp only [Category.assoc]
    have hKκ : Kbig i j ≫ κ j =
        (K.termIso i).hom ≫ K.complex.d i j ≫ f.complexMap.f j ≫ (L.termIso j).inv := by
      dsimp only [Kbig, κ]
      calc
        ((K.termIso i).hom ≫ K.complex.d i j ≫ (K.termIso j).inv) ≫
            ((K.termIso j).hom ≫ f.complexMap.f j ≫ (L.termIso j).inv)
            = (K.termIso i).hom ≫ K.complex.d i j ≫
                ((K.termIso j).inv ≫ (K.termIso j).hom) ≫
                f.complexMap.f j ≫ (L.termIso j).inv := by
              simp only [Category.assoc]
        _ = (K.termIso i).hom ≫ K.complex.d i j ≫
              f.complexMap.f j ≫ (L.termIso j).inv := by
              rw [Iso.inv_hom_id, Category.id_comp]
    calc
      ((K.etaleIso i).inv ≫ stackFiniteLocallyFree_toEtaleMap (κ i) ≫
          (L.etaleIso i).hom) ≫ L.etale.d i j
          = (K.etaleIso i).inv ≫ stackFiniteLocallyFree_toEtaleMap (κ i) ≫
              ((L.etaleIso i).hom ≫ L.etale.d i j) := by
            simp only [Category.assoc]
      _ = (K.etaleIso i).inv ≫ stackFiniteLocallyFree_toEtaleMap (κ i) ≫
            (stackFiniteLocallyFree_toEtaleMap (Lbig i j) ≫ (L.etaleIso j).hom) := by
            rw [hLd]
      _ = (K.etaleIso i).inv ≫
            (stackFiniteLocallyFree_toEtaleMap (κ i) ≫
              stackFiniteLocallyFree_toEtaleMap (Lbig i j)) ≫ (L.etaleIso j).hom := by
            simp only [Category.assoc]
      _ = (K.etaleIso i).inv ≫
            stackFiniteLocallyFree_toEtaleMap (κ i ≫ Lbig i j) ≫ (L.etaleIso j).hom := by
            rw [← stackFiniteLocallyFree_toEtaleMap_comp]
      _ = (K.etaleIso i).inv ≫ stackFiniteLocallyFree_toEtaleMap (Kbig i j ≫ κ j) ≫
            (L.etaleIso j).hom := by
            rw [hκL, ← hKκ]
      _ = (K.etaleIso i).inv ≫
            (stackFiniteLocallyFree_toEtaleMap (Kbig i j) ≫
              stackFiniteLocallyFree_toEtaleMap (κ j)) ≫ (L.etaleIso j).hom := by
            rw [stackFiniteLocallyFree_toEtaleMap_comp]
      _ = ((K.etaleIso i).inv ≫ stackFiniteLocallyFree_toEtaleMap (Kbig i j) ≫
            (K.etaleIso j).hom) ≫
            ((K.etaleIso j).inv ≫ stackFiniteLocallyFree_toEtaleMap (κ j) ≫
              (L.etaleIso j).hom) := by
            calc
              (K.etaleIso i).inv ≫
                  (stackFiniteLocallyFree_toEtaleMap (Kbig i j) ≫
                    stackFiniteLocallyFree_toEtaleMap (κ j)) ≫ (L.etaleIso j).hom
                  = (K.etaleIso i).inv ≫ stackFiniteLocallyFree_toEtaleMap (Kbig i j) ≫
                      stackFiniteLocallyFree_toEtaleMap (κ j) ≫ (L.etaleIso j).hom := by
                    simp only [Category.assoc]
              _ = (K.etaleIso i).inv ≫ stackFiniteLocallyFree_toEtaleMap (Kbig i j) ≫
                    ((K.etaleIso j).hom ≫ (K.etaleIso j).inv) ≫
                    stackFiniteLocallyFree_toEtaleMap (κ j) ≫ (L.etaleIso j).hom := by
                    rw [Iso.hom_inv_id, Category.id_comp]
              _ = ((K.etaleIso i).inv ≫ stackFiniteLocallyFree_toEtaleMap (Kbig i j) ≫
                    (K.etaleIso j).hom) ≫
                    ((K.etaleIso j).inv ≫ stackFiniteLocallyFree_toEtaleMap (κ j) ≫
                      (L.etaleIso j).hom) := by
                    simp only [Category.assoc]
      _ = K.etale.d i j ≫
            ((K.etaleIso j).inv ≫ stackFiniteLocallyFree_toEtaleMap (κ j) ≫
              (L.etaleIso j).hom) := by
            rw [← hKd]

end StackBoundedLocallyFreeComplexMap

end HodgeAtoms.Stack
