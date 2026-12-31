module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pulling back a fibrewise equivalence projection along a fibrewise equivalence preserves the
equivalence of the other projection of a 2-fibre product. -/
@[blueprint "pullback_open_fiberwise_equiv"]
theorem twoFibreProductFst_isFiberwiseEquiv_of_comp_left
    {S X Y V : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom S X) (he : e.IsFiberwiseEquiv)
    (p : StackInGroupoids.Hom X Y) (j : StackInGroupoids.Hom V Y)
    (hProj : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p j).app ⟨b⟩).toFunctor.IsEquivalence) :
    ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j (e.vcomp p)).app ⟨b⟩).toFunctor.IsEquivalence := by
  intro b
  obtain ⟨T⟩ := b
  have hE : ((e.app ⟨op T⟩).toFunctor).IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he T
  have hP : (CategoricalPullback.π₂ (p.app ⟨op T⟩).toFunctor (j.app ⟨op T⟩).toFunctor).IsEquivalence :=
    hProj (op T)
  set jB := (j.app ⟨op T⟩).toFunctor with hjB
  set pB := (p.app ⟨op T⟩).toFunctor with hpB
  set EB := (e.app ⟨op T⟩).toFunctor with hEB
  let phi : CategoricalPullback jB ((e.vcomp p).app ⟨op T⟩).toFunctor ⥤ CategoricalPullback jB pB :=
    { obj := fun x => ⟨x.fst, EB.obj x.snd, x.iso⟩
      map := fun {x y} m => ⟨m.fst, EB.map m.snd, CategoricalPullback.Hom.w m⟩
      map_id := fun x => by ext <;> simp
      map_comp := fun f g => by ext <;> simp }
  let eqv := EB.asEquivalence
  let phiI : CategoricalPullback jB pB ⥤ CategoricalPullback jB ((e.vcomp p).app ⟨op T⟩).toFunctor :=
    { obj := fun x => ⟨x.fst, EB.inv.obj x.snd, x.iso ≪≫ (pB.mapIso (eqv.counitIso.app x.snd).symm)⟩
      map := fun {x y} m => ⟨m.fst, EB.inv.map m.snd, by
      have hnat : (eqv.inverse ⋙ eqv.functor).map m.snd ≫ (eqv.counitIso.app y.snd).hom =
          (eqv.counitIso.app x.snd).hom ≫ m.snd :=
        eqv.counitIso.hom.naturality m.snd
      have hC : (eqv.counitIso.app x.snd).inv ≫ (eqv.inverse ⋙ eqv.functor).map m.snd ≫
          (eqv.counitIso.app y.snd).hom = m.snd := by
        rw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have h2 : m.snd ≫ (eqv.counitIso.app y.snd).inv =
          (eqv.counitIso.app x.snd).inv ≫ (eqv.inverse ⋙ eqv.functor).map m.snd := by
        calc m.snd ≫ (eqv.counitIso.app y.snd).inv
            = ((eqv.counitIso.app x.snd).inv ≫ (eqv.inverse ⋙ eqv.functor).map m.snd ≫
                (eqv.counitIso.app y.snd).hom) ≫ (eqv.counitIso.app y.snd).inv := by rw [hC]
          _ = (eqv.counitIso.app x.snd).inv ≫ (eqv.inverse ⋙ eqv.functor).map m.snd := by
              simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      show jB.map m.fst ≫ y.iso.hom ≫ pB.map (eqv.counitIso.app y.snd).inv =
        (x.iso.hom ≫ pB.map (eqv.counitIso.app x.snd).inv) ≫
          pB.map ((eqv.inverse ⋙ eqv.functor).map m.snd)
      rw [CategoricalPullback.Hom.w_assoc m (pB.map (eqv.counitIso.app y.snd).inv),
        ← CategoryTheory.Functor.map_comp, h2, CategoryTheory.Functor.map_comp,
        Category.assoc]⟩
      map_id := fun x => by ext <;> simp
      map_comp := fun f g => by ext <;> simp }
  have ηPhi : 𝟭 (CategoricalPullback jB ((e.vcomp p).app ⟨op T⟩).toFunctor) ≅ phi ⋙ phiI := by
    refine NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl x.fst) (eqv.unitIso.app x.snd) ?_) ?_
    · have eT : ((phi ⋙ phiI).obj x).iso.hom =
          x.iso.hom ≫ pB.map (eqv.counitIso.app (EB.obj x.snd)).inv := rfl
      have hcu : EB.map (eqv.unitIso.app x.snd).hom = (eqv.counitIso.app (EB.obj x.snd)).inv := by
        have h : EB.map (eqv.unitIso.app x.snd).hom ≫ (eqv.counitIso.app (EB.obj x.snd)).hom =
            𝟙 _ :=
          eqv.functor_unitIso_comp x.snd
        calc EB.map (eqv.unitIso.app x.snd).hom
            = (EB.map (eqv.unitIso.app x.snd).hom ≫ (eqv.counitIso.app (EB.obj x.snd)).hom) ≫
                (eqv.counitIso.app (EB.obj x.snd)).inv := by
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = (eqv.counitIso.app (EB.obj x.snd)).inv := by rw [h, Category.id_comp]
      rw [eT]
      show jB.map (𝟙 x.fst) ≫ (x.iso.hom ≫ pB.map (eqv.counitIso.app (EB.obj x.snd)).inv) =
        x.iso.hom ≫ pB.map (EB.map ((eqv.unitIso.app x.snd).hom))
      rw [CategoryTheory.Functor.map_id, Category.id_comp, hcu]
    · intro x y m
      refine CategoricalPullback.hom_ext ?_ ?_
      · show m.fst ≫ 𝟙 y.fst = 𝟙 x.fst ≫ m.fst
        rw [Category.comp_id, Category.id_comp]
      · show m.snd ≫ (eqv.unitIso.app y.snd).hom =
          (eqv.unitIso.app x.snd).hom ≫ EB.inv.map (EB.map m.snd)
        exact eqv.unitIso.hom.naturality m.snd
  have εPhi : phiI ⋙ phi ≅ 𝟭 (CategoricalPullback jB pB) := by
    refine NatIso.ofComponents
      (fun y => CategoricalPullback.mkIso (Iso.refl y.fst) (eqv.counitIso.app y.snd) ?_) ?_
    · have eT : ((phiI ⋙ phi).obj y).iso.hom =
          y.iso.hom ≫ pB.map (eqv.counitIso.app y.snd).inv := rfl
      show jB.map (𝟙 y.fst) ≫ y.iso.hom =
        ((phiI ⋙ phi).obj y).iso.hom ≫ pB.map (eqv.counitIso.app y.snd).hom
      rw [CategoryTheory.Functor.map_id, Category.id_comp, eT, Category.assoc,
        ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    · intro x y m
      refine CategoricalPullback.hom_ext ?_ ?_
      · show m.fst ≫ 𝟙 y.fst = 𝟙 x.fst ≫ m.fst
        rw [Category.comp_id, Category.id_comp]
      · show EB.map (EB.inv.map m.snd) ≫ (eqv.counitIso.app y.snd).hom =
          (eqv.counitIso.app x.snd).hom ≫ m.snd
        exact eqv.counitIso.hom.naturality m.snd
  have hPhi : phi.IsEquivalence := Functor.IsEquivalence.mk' phiI ηPhi εPhi
  let exch : CategoricalPullback jB pB ⥤ CategoricalPullback pB jB :=
    { obj := fun x => ⟨x.snd, x.fst, x.iso.symm⟩
      map := fun {x y} m => ⟨m.snd, m.fst, by
        rw [Iso.symm_hom, Iso.symm_hom]
        exact CategoricalPullback.Hom.w' m⟩
      map_id := fun x => by ext <;> simp
      map_comp := fun f g => by ext <;> simp }
  let exchI : CategoricalPullback pB jB ⥤ CategoricalPullback jB pB :=
    { obj := fun x => ⟨x.snd, x.fst, x.iso.symm⟩
      map := fun {x y} m => ⟨m.snd, m.fst, by
        rw [Iso.symm_hom, Iso.symm_hom]
        exact CategoricalPullback.Hom.w' m⟩
      map_id := fun x => by ext <;> simp
      map_comp := fun f g => by ext <;> simp }
  have ηS : 𝟭 (CategoricalPullback jB pB) ≅ exch ⋙ exchI := by
    refine NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) ?_) ?_
    · show jB.map (𝟙 x.fst) ≫ x.iso.hom = x.iso.hom ≫ pB.map (𝟙 x.snd)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
    · intro x y m
      refine CategoricalPullback.hom_ext ?_ ?_
      · show m.fst ≫ 𝟙 y.fst = 𝟙 x.fst ≫ m.fst
        rw [Category.comp_id, Category.id_comp]
      · show m.snd ≫ 𝟙 y.snd = 𝟙 x.snd ≫ m.snd
        rw [Category.comp_id, Category.id_comp]
  have εS : exchI ⋙ exch ≅ 𝟭 (CategoricalPullback pB jB) := by
    refine NatIso.ofComponents
      (fun y => CategoricalPullback.mkIso (Iso.refl y.fst) (Iso.refl y.snd) ?_) ?_
    · show pB.map (𝟙 y.fst) ≫ y.iso.hom = y.iso.hom ≫ jB.map (𝟙 y.snd)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
    · intro x y m
      refine CategoricalPullback.hom_ext ?_ ?_
      · show m.fst ≫ 𝟙 y.fst = 𝟙 x.fst ≫ m.fst
        rw [Category.comp_id, Category.id_comp]
      · show m.snd ≫ 𝟙 y.snd = 𝟙 x.snd ≫ m.snd
        rw [Category.comp_id, Category.id_comp]
  have hExch : exch.IsEquivalence := Functor.IsEquivalence.mk' exchI ηS εS
  have hComposite : (phi ⋙ exch ⋙ CategoricalPullback.π₂ pB jB).IsEquivalence := by
    have := hExch
    have := hP
    have := hPhi
    infer_instance
  have hEq : phi ⋙ exch ⋙ CategoricalPullback.π₂ pB jB =
      CategoricalPullback.π₁ jB ((e.vcomp p).app ⟨op T⟩).toFunctor := rfl
  show (CategoricalPullback.π₁ jB ((e.vcomp p).app ⟨op T⟩).toFunctor).IsEquivalence
  rw [← hEq]
  exact hComposite

end HodgeAtoms.Stack
