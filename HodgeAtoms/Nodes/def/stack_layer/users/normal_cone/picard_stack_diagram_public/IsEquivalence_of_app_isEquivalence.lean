module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite MonoidalCategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans CategoryTheory.Bicategory

namespace HodgeAtoms.Stack

universe u v u' v' w

namespace PicardStackDiagram

variable {B : Type u} [Category.{v} B]

/-- The quasi-inverse of a braided monoidal equivalence of monoidal categories
is braided monoidal. -/
@[reducible]
private noncomputable def braided_inverseMonoidal {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [SymmetricCategory D]
    (e : C ≌ D) [e.functor.Braided] :
    letI := e.inverseMonoidal; e.inverse.Braided := by
  letI := e.inverseMonoidal
  haveI : e.IsMonoidal := inferInstance
  let hGL : e.inverse.LaxBraided := by
    refine { toLaxMonoidal := inferInstance, braided := ?_ }
    intro A B
    apply e.functor.map_injective
    apply (cancel_mono (e.counitIso.hom.app (B ⊗ A))).mp
    have hL :
        e.functor.map (Functor.LaxMonoidal.μ e.inverse A B) ≫
          e.functor.map (e.inverse.map (β_ A B).hom) ≫ e.counitIso.hom.app (B ⊗ A) =
        Functor.OplaxMonoidal.δ e.functor (e.inverse.obj A) (e.inverse.obj B) ≫
          (e.counitIso.hom.app A ⊗ₘ e.counitIso.hom.app B) ≫ (β_ A B).hom := by
      calc
        _ = e.functor.map (Functor.LaxMonoidal.μ e.inverse A B) ≫
            (e.counitIso.hom.app (A ⊗ B) ≫ (β_ A B).hom) := by
          rw [← Functor.comp_map e.inverse e.functor,
            e.counitIso.hom.naturality (β_ A B).hom]
          simp
        _ = _ := by
          rw [← Category.assoc,
            e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor]
          simp [Category.assoc]
    have hR :
        Functor.OplaxMonoidal.δ e.functor (e.inverse.obj A) (e.inverse.obj B) ≫
            (β_ (e.functor.obj (e.inverse.obj A)) (e.functor.obj (e.inverse.obj B))).hom ≫
            Functor.LaxMonoidal.μ e.functor (e.inverse.obj B) (e.inverse.obj A) ≫
            e.functor.map (Functor.LaxMonoidal.μ e.inverse B A) ≫
            e.counitIso.hom.app (B ⊗ A) =
        Functor.OplaxMonoidal.δ e.functor (e.inverse.obj A) (e.inverse.obj B) ≫
            (β_ (e.functor.obj (e.inverse.obj A)) (e.functor.obj (e.inverse.obj B))).hom ≫
            (e.counitIso.hom.app B ⊗ₘ e.counitIso.hom.app A) := by
      calc
        _ = Functor.OplaxMonoidal.δ e.functor (e.inverse.obj A) (e.inverse.obj B) ≫
            (β_ (e.functor.obj (e.inverse.obj A)) (e.functor.obj (e.inverse.obj B))).hom ≫
            Functor.LaxMonoidal.μ e.functor (e.inverse.obj B) (e.inverse.obj A) ≫
            (e.functor.map (Functor.LaxMonoidal.μ e.inverse B A) ≫
              e.counitIso.hom.app (B ⊗ A)) := rfl
        _ = _ := by
          rw [e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor]
          simpa [Category.assoc]
    simp only [Functor.map_comp, Category.assoc]
    rw [hL, Functor.map_braiding]
    calc
      _ = Functor.OplaxMonoidal.δ e.functor (e.inverse.obj A) (e.inverse.obj B) ≫
          (β_ (e.functor.obj (e.inverse.obj A)) (e.functor.obj (e.inverse.obj B))).hom ≫
          (e.counitIso.hom.app B ⊗ₘ e.counitIso.hom.app A) := by
        congr 1
        exact BraidedCategory.braiding_naturality _ _
      _ = _ := by simpa [Category.assoc] using hR.symm
  exact { braided := hGL.braided }

/-- An additive morphism of Picard stack diagrams whose fibre functors are
equivalences of categories is an equivalence of Picard stack diagrams: the
inverse strong transformation has braided monoidal fibres and monoidal
naturality, and the unit and counit modifications are monoidal. -/
@[blueprint "picard_isEquivalence_of_app_isEquivalence"]
theorem isEquivalence_of_app_isEquivalence {P Q : PicardStackDiagram.{u, v, u', v'} B}
    {hP : P.Transition} {hQ : Q.Transition} (f : P.Hom Q hP hQ)
    (happ : ∀ X, ((f.toStrongTrans.app X).toFunctor).IsEquivalence) :
    PicardStackDiagram.IsEquivalence f := by
  classical
  let η := f.toStrongTrans
  letI : ∀ X, ((η.app X).toFunctor).IsEquivalence := happ
  let e := η.equivalenceOfIsEquivalence
  let hb : ∀ X, letI := P.monoidal X; letI := Q.monoidal X;
      letI := P.symmetric X; letI := Q.symmetric X; ((e.inv.app X).toFunctor).Braided := fun X => by
    letI := P.monoidal X
    letI := Q.monoidal X
    letI := P.symmetric X
    letI := Q.symmetric X
    letI : ((η.app X).toFunctor).IsEquivalence := happ X
    let eX := (η.app X).toFunctor.asEquivalence
    letI : eX.functor.Braided := f.braided X
    exact braided_inverseMonoidal eX
  let h : Q.Hom P hQ hP :=
    { toStrongTrans := e.inv
      braided := hb
      naturalityMonoidal := by
        intro X Y φ
        letI := P.monoidal X
        letI := P.monoidal Y
        letI := Q.monoidal X
        letI := Q.monoidal Y
        letI := P.monoidal X
        letI := P.monoidal Y
        letI := P.symmetric X
        letI := P.symmetric Y
        letI := Q.symmetric X
        letI := Q.symmetric Y
        letI := hP φ
        letI := hQ φ
        letI := hb X
        letI := hb Y
        letI := f.braided X
        letI := f.braided Y
        letI : ((η.app X).toFunctor).IsEquivalence := happ X
        letI : ((η.app Y).toFunctor).IsEquivalence := happ Y
        let eX := (η.app X).toFunctor.asEquivalence
        let eY := (η.app Y).toFunctor.asEquivalence
        have hα : NatTrans.IsMonoidal (show ((P.diagram.map φ).toFunctor ⋙ (η.app Y).toFunctor ⟶
            (η.app X).toFunctor ⋙ (Q.diagram.map φ).toFunctor) from
          (η.naturality φ).hom.toNatTrans) := f.naturalityMonoidal φ
        have hmap : ∀ Z, eY.functor.map (((e.inv.naturality φ).hom.toNatTrans).app Z) ≫
            ((η.naturality φ).hom.toNatTrans).app (eX.inverse.obj Z) ≫
            (Q.diagram.map φ).toFunctor.map (eX.counitIso.hom.app Z) =
          eY.counitIso.hom.app ((Q.diagram.map φ).toFunctor.obj Z) :=
          fun Z => η.map_equivalenceOfIsEquivalence_inv_naturality_hom_app_comp φ Z
        let α : (P.diagram.map φ).toFunctor ⋙ (η.app Y).toFunctor ⟶
            (η.app X).toFunctor ⋙ (Q.diagram.map φ).toFunctor :=
          (η.naturality φ).hom.toNatTrans
        let αinv : (Q.diagram.map φ).toFunctor ⋙ (e.inv.app Y).toFunctor ⟶
            (e.inv.app X).toFunctor ⋙ (P.diagram.map φ).toFunctor :=
          (e.inv.naturality φ).hom.toNatTrans
        have hα2 : NatTrans.IsMonoidal α := hα
        refine ⟨?_, ?_⟩
        · haveI : IsIso α :=
            inferInstanceAs (IsIso (Cat.Hom.toNatIso (η.naturality φ)).hom)
          apply (η.app Y).toFunctor.map_injective
          show (η.app Y).toFunctor.map
              (Functor.LaxMonoidal.ε
                ((Q.diagram.map φ).toFunctor ⋙ (e.inv.app Y).toFunctor) ≫
                αinv.app (𝟙_ _)) =
            (η.app Y).toFunctor.map
              (Functor.LaxMonoidal.ε
                ((e.inv.app X).toFunctor ⋙ (P.diagram.map φ).toFunctor))
          simp only [Functor.map_comp]
          haveI : Mono (α.app ((e.inv.app X).toFunctor.obj (𝟙_ _))) :=
            inferInstance
          haveI : Mono ((Q.diagram.map φ).toFunctor.map
              (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _))) :=
            inferInstance
          haveI : Mono (α.app ((e.inv.app X).toFunctor.obj (𝟙_ _)) ≫
              (Q.diagram.map φ).toFunctor.map
                (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _))) := by
            refine ⟨fun {W} g h eq => ?_⟩
            rw [← Category.assoc, ← Category.assoc] at eq
            have eq2 := (cancel_mono ((Q.diagram.map φ).toFunctor.map
              (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _)))).mp eq
            exact (cancel_mono (α.app ((e.inv.app X).toFunctor.obj (𝟙_ _)))).mp eq2
          apply (cancel_mono
            (α.app ((e.inv.app X).toFunctor.obj (𝟙_ _)) ≫
            (Q.diagram.map φ).toFunctor.map
              (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _)))).mp
          have hmap2 : ∀ Z : ↑(Q.diagram.obj X),
              (η.app Y).toFunctor.map (αinv.app Z) ≫
                α.app ((e.inv.app X).toFunctor.obj Z) ≫
                (Q.diagram.map φ).toFunctor.map
                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app Z) =
              ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                ((Q.diagram.map φ).toFunctor.obj Z) :=
            fun Z => η.map_equivalenceOfIsEquivalence_inv_naturality_hom_app_comp φ Z
          have hεX : (η.app X).toFunctor.map
                (Functor.LaxMonoidal.ε (e.inv.app X).toFunctor) ≫
              ((η.app X).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _) =
              Functor.OplaxMonoidal.η (η.app X).toFunctor := by
            letI : eX.functor.Monoidal := (f.braided X).toMonoidal
            letI : eX.inverse.Monoidal := eX.inverseMonoidal
            letI : eX.IsMonoidal := inferInstance
            exact eX.functor_map_ε_inverse_comp_counitIso_hom_app
          have hεY : (η.app Y).toFunctor.map
                (Functor.LaxMonoidal.ε (e.inv.app Y).toFunctor) ≫
              ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _) =
              Functor.OplaxMonoidal.η (η.app Y).toFunctor := by
            letI : eY.functor.Monoidal := (f.braided Y).toMonoidal
            letI : eY.inverse.Monoidal := eY.inverseMonoidal
            letI : eY.IsMonoidal := inferInstance
            exact eY.functor_map_ε_inverse_comp_counitIso_hom_app
          have hαunit : Functor.LaxMonoidal.ε
                ((P.diagram.map φ).toFunctor ⋙ (η.app Y).toFunctor) ≫
              α.app (𝟙_ _) =
              Functor.LaxMonoidal.ε
                ((η.app X).toFunctor ⋙ (Q.diagram.map φ).toFunctor) := by
            haveI := hα2
            exact NatTrans.IsMonoidal.unit (τ := α)
          haveI := hα2
          simp [hmap2 (𝟙_ _), hεX, hεY, hαunit, Functor.LaxMonoidal.comp_ε]
          have hcYnat : (η.app Y).toFunctor.map
                ((e.inv.app Y).toFunctor.map
                  (Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor)) ≫
              ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                ((Q.diagram.map φ).toFunctor.obj (𝟙_ _)) =
              ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _) ≫
                Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor := by
            rw [← Functor.comp_map]
            exact ((η.app Y).toFunctor.asEquivalence).counitIso.hom.naturality _
          have hαnat : (η.app Y).toFunctor.map
                ((P.diagram.map φ).toFunctor.map
                  (Functor.LaxMonoidal.ε (e.inv.app X).toFunctor)) ≫
              α.app ((e.inv.app X).toFunctor.obj (𝟙_ _)) =
              α.app (𝟙_ _) ≫ (Q.diagram.map φ).toFunctor.map
                ((η.app X).toFunctor.map
                  (Functor.LaxMonoidal.ε (e.inv.app X).toFunctor)) := by
            rw [← Functor.comp_map, ← Functor.comp_map]
            exact α.naturality _
          have hαunit2 : Functor.LaxMonoidal.ε (η.app Y).toFunctor ≫
              (η.app Y).toFunctor.map
                (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor) ≫
              α.app (𝟙_ _) =
              Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor ≫
                (Q.diagram.map φ).toFunctor.map
                  (Functor.LaxMonoidal.ε (η.app X).toFunctor) := by
            simpa [Functor.LaxMonoidal.comp_ε] using hαunit
          calc (η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app Y).toFunctor) ≫
                (η.app Y).toFunctor.map ((e.inv.app Y).toFunctor.map (Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor)) ≫
                ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app ((Q.diagram.map φ).toFunctor.obj (𝟙_ _))
              = ((η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app Y).toFunctor) ≫
                  ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _)) ≫
                  Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor := by
                calc (η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app Y).toFunctor) ≫
                      (η.app Y).toFunctor.map ((e.inv.app Y).toFunctor.map (Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor)) ≫
                      ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app ((Q.diagram.map φ).toFunctor.obj (𝟙_ _))
                    = (η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app Y).toFunctor) ≫
                      (((η.app Y).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _) ≫
                        Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor) := by
                      exact congrArg (fun k => (η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app Y).toFunctor) ≫ k) hcYnat
                  _ = ((η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app Y).toFunctor) ≫
                      ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _)) ≫
                      Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor :=
                      (Category.assoc _ _ _).symm
            _ = Functor.OplaxMonoidal.η (η.app Y).toFunctor ≫
                  Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor := by
                rw [hεY] <;> exact Eq.refl _
            _ = (η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor) ≫
                  (η.app Y).toFunctor.map ((P.diagram.map φ).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app X).toFunctor)) ≫
                  α.app ((e.inv.app X).toFunctor.obj (𝟙_ _)) ≫
                  (Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _)) := by
                symm
                calc (η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor) ≫
                      (η.app Y).toFunctor.map ((P.diagram.map φ).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app X).toFunctor)) ≫
                      α.app ((e.inv.app X).toFunctor.obj (𝟙_ _)) ≫
                      (Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _))
                    = (η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor) ≫
                      α.app (𝟙_ _) ≫ (Q.diagram.map φ).toFunctor.map ((η.app X).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app X).toFunctor)) ≫
                      (Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _)) := by
                      rw [← Category.assoc ((η.app Y).toFunctor.map ((P.diagram.map φ).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app X).toFunctor))) (α.app ((e.inv.app X).toFunctor.obj (𝟙_ _))) ((Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _))), hαnat, Category.assoc (α.app (𝟙_ _)) ((Q.diagram.map φ).toFunctor.map ((η.app X).toFunctor.map (Functor.LaxMonoidal.ε (e.inv.app X).toFunctor))) ((Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (𝟙_ _)))]
                  _ = (η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor) ≫
                      α.app (𝟙_ _) ≫ (Q.diagram.map φ).toFunctor.map (Functor.OplaxMonoidal.η (η.app X).toFunctor) := by
                      exact congrArg (fun k => (η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor) ≫ α.app (𝟙_ _) ≫ k) ((Functor.map_comp _ _ _).symm.trans (congrArg _ hεX))
                  _ = Functor.OplaxMonoidal.η (η.app Y).toFunctor ≫ Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor := by
                      calc (η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor) ≫
                            α.app (𝟙_ _) ≫ (Q.diagram.map φ).toFunctor.map (Functor.OplaxMonoidal.η (η.app X).toFunctor)
                          = (Functor.OplaxMonoidal.η (η.app Y).toFunctor ≫ Functor.LaxMonoidal.ε (η.app Y).toFunctor) ≫
                            ((η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor) ≫
                            α.app (𝟙_ _) ≫ (Q.diagram.map φ).toFunctor.map (Functor.OplaxMonoidal.η (η.app X).toFunctor)) := by
                            simp [Functor.Monoidal.η_ε]
                        _ = Functor.OplaxMonoidal.η (η.app Y).toFunctor ≫ Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor := by
                            rw [Category.assoc (Functor.OplaxMonoidal.η (η.app Y).toFunctor) (Functor.LaxMonoidal.ε (η.app Y).toFunctor) ((η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor) ≫ α.app (𝟙_ _) ≫ (Q.diagram.map φ).toFunctor.map (Functor.OplaxMonoidal.η (η.app X).toFunctor)), ← Category.assoc ((η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor)) (α.app (𝟙_ _)) ((Q.diagram.map φ).toFunctor.map (Functor.OplaxMonoidal.η (η.app X).toFunctor)), ← Category.assoc (Functor.LaxMonoidal.ε (η.app Y).toFunctor) ((η.app Y).toFunctor.map (Functor.LaxMonoidal.ε (P.diagram.map φ).toFunctor) ≫ α.app (𝟙_ _)) ((Q.diagram.map φ).toFunctor.map (Functor.OplaxMonoidal.η (η.app X).toFunctor)), hαunit2, Category.assoc (Functor.LaxMonoidal.ε (Q.diagram.map φ).toFunctor) ((Q.diagram.map φ).toFunctor.map (Functor.LaxMonoidal.ε (η.app X).toFunctor)) ((Q.diagram.map φ).toFunctor.map (Functor.OplaxMonoidal.η (η.app X).toFunctor)), ← Functor.map_comp, Functor.Monoidal.ε_η]
                            simp
        · intro A B
          haveI : IsIso α :=
            inferInstanceAs (IsIso (Cat.Hom.toNatIso (η.naturality φ)).hom)
          apply (η.app Y).toFunctor.map_injective
          show (η.app Y).toFunctor.map
              (Functor.LaxMonoidal.μ
                ((Q.diagram.map φ).toFunctor ⋙ (e.inv.app Y).toFunctor) A B ≫
                αinv.app (A ⊗ B)) =
            (η.app Y).toFunctor.map
              ((αinv.app A ⊗ₘ αinv.app B) ≫
                Functor.LaxMonoidal.μ
                  ((e.inv.app X).toFunctor ⋙ (P.diagram.map φ).toFunctor) A B)
          simp only [Functor.map_comp]
          haveI : Mono (α.app ((e.inv.app X).toFunctor.obj (A ⊗ B))) :=
            inferInstance
          haveI : Mono ((Q.diagram.map φ).toFunctor.map
              (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (A ⊗ B))) :=
            inferInstance
          haveI : Mono (α.app ((e.inv.app X).toFunctor.obj (A ⊗ B)) ≫
              (Q.diagram.map φ).toFunctor.map
                (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (A ⊗ B))) := by
            refine ⟨fun {W} g h eq => ?_⟩
            rw [← Category.assoc, ← Category.assoc] at eq
            have eq2 := (cancel_mono ((Q.diagram.map φ).toFunctor.map
              (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (A ⊗ B)))).mp eq
            exact (cancel_mono (α.app ((e.inv.app X).toFunctor.obj (A ⊗ B)))).mp eq2
          apply (cancel_mono
            (α.app ((e.inv.app X).toFunctor.obj (A ⊗ B)) ≫
            (Q.diagram.map φ).toFunctor.map
              (((η.app X).toFunctor.asEquivalence).counitIso.hom.app (A ⊗ B)))).mp
          have hmap2 : ∀ Z : ↑(Q.diagram.obj X),
              (η.app Y).toFunctor.map (αinv.app Z) ≫
                α.app ((e.inv.app X).toFunctor.obj Z) ≫
                (Q.diagram.map φ).toFunctor.map
                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app Z) =
              ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                ((Q.diagram.map φ).toFunctor.obj Z) :=
            fun Z => η.map_equivalenceOfIsEquivalence_inv_naturality_hom_app_comp φ Z
          have hμX : (η.app X).toFunctor.map
                (Functor.LaxMonoidal.μ (e.inv.app X).toFunctor A B) ≫
              ((η.app X).toFunctor.asEquivalence).counitIso.hom.app (A ⊗ B) =
              Functor.OplaxMonoidal.δ (η.app X).toFunctor
                ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) ≫
                ((((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)) := by
            letI : eX.functor.Monoidal := (f.braided X).toMonoidal
            letI : eX.inverse.Monoidal := eX.inverseMonoidal
            letI : eX.IsMonoidal := inferInstance
            exact eX.functor_map_μ_inverse_comp_counitIso_hom_app_tensor A B
          have hμY : (η.app Y).toFunctor.map
                (Functor.LaxMonoidal.μ (e.inv.app Y).toFunctor
                  ((Q.diagram.map φ).toFunctor.obj A) ((Q.diagram.map φ).toFunctor.obj B)) ≫
              ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                (((Q.diagram.map φ).toFunctor.obj A) ⊗
                  ((Q.diagram.map φ).toFunctor.obj B)) =
              Functor.OplaxMonoidal.δ (η.app Y).toFunctor
                ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj A))
                ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj B)) ≫
                ((((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                    ((Q.diagram.map φ).toFunctor.obj A)) ⊗ₘ
                  (((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                    ((Q.diagram.map φ).toFunctor.obj B))) := by
            letI : eY.functor.Monoidal := (f.braided Y).toMonoidal
            letI : eY.inverse.Monoidal := eY.inverseMonoidal
            letI : eY.IsMonoidal := inferInstance
            exact eY.functor_map_μ_inverse_comp_counitIso_hom_app_tensor _ _
          have hαtensor : Functor.LaxMonoidal.μ
                ((P.diagram.map φ).toFunctor ⋙ (η.app Y).toFunctor)
                ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) ≫
              α.app
                (((e.inv.app X).toFunctor.obj A) ⊗ ((e.inv.app X).toFunctor.obj B)) =
              (α.app ((e.inv.app X).toFunctor.obj A) ⊗ₘ
                α.app ((e.inv.app X).toFunctor.obj B)) ≫
              Functor.LaxMonoidal.μ
                ((η.app X).toFunctor ⋙ (Q.diagram.map φ).toFunctor)
                ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) := by
            haveI := hα2
            exact NatTrans.IsMonoidal.tensor _ _
          haveI := hα2
          simp [hmap2 (A ⊗ B), hmap2 A, hmap2 B, hμX, hμY, hαtensor,
            Functor.LaxMonoidal.comp_μ]
          have hcYnatμ : (η.app Y).toFunctor.map
                ((e.inv.app Y).toFunctor.map
                  (Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor A B)) ≫
              ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                ((Q.diagram.map φ).toFunctor.obj (A ⊗ B)) =
              ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                (((Q.diagram.map φ).toFunctor.obj A) ⊗
                  ((Q.diagram.map φ).toFunctor.obj B)) ≫
                Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor A B := by
            rw [← Functor.comp_map]
            exact ((η.app Y).toFunctor.asEquivalence).counitIso.hom.naturality _
          have hαnatμ : (η.app Y).toFunctor.map
                ((P.diagram.map φ).toFunctor.map
                  (Functor.LaxMonoidal.μ (e.inv.app X).toFunctor A B)) ≫
              α.app ((e.inv.app X).toFunctor.obj (A ⊗ B)) =
              α.app (((e.inv.app X).toFunctor.obj A) ⊗
                ((e.inv.app X).toFunctor.obj B)) ≫
                (Q.diagram.map φ).toFunctor.map
                  ((η.app X).toFunctor.map
                    (Functor.LaxMonoidal.μ (e.inv.app X).toFunctor A B)) := by
            rw [← Functor.comp_map, ← Functor.comp_map]
            exact α.naturality _
          have hαtensor2 : Functor.LaxMonoidal.μ (η.app Y).toFunctor
                ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj B)) ≫
              (η.app Y).toFunctor.map
                (Functor.LaxMonoidal.μ (P.diagram.map φ).toFunctor
                  ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B)) ≫
              α.app (((e.inv.app X).toFunctor.obj A) ⊗
                ((e.inv.app X).toFunctor.obj B)) =
              (α.app ((e.inv.app X).toFunctor.obj A) ⊗ₘ
                α.app ((e.inv.app X).toFunctor.obj B)) ≫
                Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor
                  ((η.app X).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                  ((η.app X).toFunctor.obj ((e.inv.app X).toFunctor.obj B)) ≫
                (Q.diagram.map φ).toFunctor.map
                  (Functor.LaxMonoidal.μ (η.app X).toFunctor
                    ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B)) := by
            simpa [Functor.LaxMonoidal.comp_μ] using hαtensor
          have htmap : (((η.app Y).toFunctor.map (αinv.app A) ⊗ₘ
                (η.app Y).toFunctor.map (αinv.app B)) ≫
              (α.app ((e.inv.app X).toFunctor.obj A) ⊗ₘ
                α.app ((e.inv.app X).toFunctor.obj B))) ≫
              ((Q.diagram.map φ).toFunctor.map
                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                (Q.diagram.map φ).toFunctor.map
                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)) =
              (((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                  ((Q.diagram.map φ).toFunctor.obj A)) ⊗ₘ
                (((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                  ((Q.diagram.map φ).toFunctor.obj B)) := by
            rw [MonoidalCategory.tensorHom_comp_tensorHom,
              MonoidalCategory.tensorHom_comp_tensorHom,
              Category.assoc ((η.app Y).toFunctor.map (αinv.app A))
                (α.app ((e.inv.app X).toFunctor.obj A))
                ((Q.diagram.map φ).toFunctor.map
                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app A)),
              Category.assoc ((η.app Y).toFunctor.map (αinv.app B))
                (α.app ((e.inv.app X).toFunctor.obj B))
                ((Q.diagram.map φ).toFunctor.map
                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)),
              hmap2 A, hmap2 B] <;> exact Eq.refl _
          have hμδstep : Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor
                ((η.app X).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                ((η.app X).toFunctor.obj ((e.inv.app X).toFunctor.obj B)) ≫
              (Q.diagram.map φ).toFunctor.map
                (Functor.LaxMonoidal.μ (η.app X).toFunctor
                  ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B)) ≫
                (Q.diagram.map φ).toFunctor.map
                  (Functor.OplaxMonoidal.δ (η.app X).toFunctor
                    ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) ≫
                    ((((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                      (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B))) =
              ((Q.diagram.map φ).toFunctor.map
                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                (Q.diagram.map φ).toFunctor.map
                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)) ≫
                Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor A B := by
            rw [← Functor.map_comp,
              ← Category.assoc
                (Functor.LaxMonoidal.μ (η.app X).toFunctor
                  ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B))
                (Functor.OplaxMonoidal.δ (η.app X).toFunctor
                  ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B))
                ((((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)),
              Functor.Monoidal.μ_δ, Category.id_comp]
            exact (Functor.LaxMonoidal.μ_natural _ _ _).symm
          have hδinsert : (η.app Y).toFunctor.map (αinv.app A ⊗ₘ αinv.app B) =
              Functor.OplaxMonoidal.δ (η.app Y).toFunctor
                ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj A))
                ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj B)) ≫
                ((η.app Y).toFunctor.map (αinv.app A) ⊗ₘ
                  (η.app Y).toFunctor.map (αinv.app B)) ≫
                Functor.LaxMonoidal.μ (η.app Y).toFunctor
                  ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                  ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj B)) := by
            simp [Functor.OplaxMonoidal.δ_natural]
          calc (η.app Y).toFunctor.map
                (Functor.LaxMonoidal.μ (e.inv.app Y).toFunctor ((Q.diagram.map φ).toFunctor.obj A)
                  ((Q.diagram.map φ).toFunctor.obj B)) ≫
              (η.app Y).toFunctor.map ((e.inv.app Y).toFunctor.map (Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor A B)) ≫
                ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app ((Q.diagram.map φ).toFunctor.obj (A ⊗ B))
            = ((η.app Y).toFunctor.map
                (Functor.LaxMonoidal.μ (e.inv.app Y).toFunctor ((Q.diagram.map φ).toFunctor.obj A)
                  ((Q.diagram.map φ).toFunctor.obj B)) ≫
                ((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                  (((Q.diagram.map φ).toFunctor.obj A) ⊗ ((Q.diagram.map φ).toFunctor.obj B))) ≫
                Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor A B :=
              (congrArg (fun k => (η.app Y).toFunctor.map
                  (Functor.LaxMonoidal.μ (e.inv.app Y).toFunctor ((Q.diagram.map φ).toFunctor.obj A)
                    ((Q.diagram.map φ).toFunctor.obj B)) ≫ k) hcYnatμ).trans
                (Category.assoc _ _ _).symm
          _ = (Functor.OplaxMonoidal.δ (η.app Y).toFunctor
                ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj A))
                ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj B)) ≫
                ((((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                    ((Q.diagram.map φ).toFunctor.obj A)) ⊗ₘ
                  (((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                    ((Q.diagram.map φ).toFunctor.obj B)))) ≫
                Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor A B := by
              rw [hμY] <;> exact Eq.refl _
          _ = (η.app Y).toFunctor.map (αinv.app A ⊗ₘ αinv.app B) ≫
              (η.app Y).toFunctor.map
                (Functor.LaxMonoidal.μ (P.diagram.map φ).toFunctor ((e.inv.app X).toFunctor.obj A)
                  ((e.inv.app X).toFunctor.obj B)) ≫
                (η.app Y).toFunctor.map ((P.diagram.map φ).toFunctor.map (Functor.LaxMonoidal.μ (e.inv.app X).toFunctor A B)) ≫
                  α.app ((e.inv.app X).toFunctor.obj (A ⊗ B)) ≫
                    (Q.diagram.map φ).toFunctor.map ((η.app X).toFunctor.asEquivalence.counitIso.hom.app (A ⊗ B)) := by
              symm
              calc (η.app Y).toFunctor.map (αinv.app A ⊗ₘ αinv.app B) ≫
                          (η.app Y).toFunctor.map
                            (Functor.LaxMonoidal.μ (P.diagram.map φ).toFunctor ((e.inv.app X).toFunctor.obj A)
                              ((e.inv.app X).toFunctor.obj B)) ≫
                            (η.app Y).toFunctor.map ((P.diagram.map φ).toFunctor.map (Functor.LaxMonoidal.μ (e.inv.app X).toFunctor A B)) ≫
                              α.app ((e.inv.app X).toFunctor.obj (A ⊗ B)) ≫
                                (Q.diagram.map φ).toFunctor.map ((η.app X).toFunctor.asEquivalence.counitIso.hom.app (A ⊗ B))
                  = (Functor.OplaxMonoidal.δ (η.app Y).toFunctor
                            ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj A))
                            ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj B)) ≫
                            ((η.app Y).toFunctor.map (αinv.app A) ⊗ₘ (η.app Y).toFunctor.map (αinv.app B)) ≫
                            Functor.LaxMonoidal.μ (η.app Y).toFunctor
                              ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                              ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj B))) ≫
                          (η.app Y).toFunctor.map
                            (Functor.LaxMonoidal.μ (P.diagram.map φ).toFunctor ((e.inv.app X).toFunctor.obj A)
                              ((e.inv.app X).toFunctor.obj B)) ≫
                            α.app (((e.inv.app X).toFunctor.obj A) ⊗ ((e.inv.app X).toFunctor.obj B)) ≫
                            (Q.diagram.map φ).toFunctor.map
                              (Functor.OplaxMonoidal.δ (η.app X).toFunctor
                                ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) ≫
                                ((((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                                  (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B))) := by
                          rw [hδinsert, ← Category.assoc ((η.app Y).toFunctor.map ((P.diagram.map φ).toFunctor.map (Functor.LaxMonoidal.μ (e.inv.app X).toFunctor A B))) (α.app ((e.inv.app X).toFunctor.obj (A ⊗ B))) ((Q.diagram.map φ).toFunctor.map ((η.app X).toFunctor.asEquivalence.counitIso.hom.app (A ⊗ B))), hαnatμ, Category.assoc (α.app (((e.inv.app X).toFunctor.obj A) ⊗ ((e.inv.app X).toFunctor.obj B))) ((Q.diagram.map φ).toFunctor.map ((η.app X).toFunctor.map (Functor.LaxMonoidal.μ (e.inv.app X).toFunctor A B))) ((Q.diagram.map φ).toFunctor.map ((η.app X).toFunctor.asEquivalence.counitIso.hom.app (A ⊗ B)))]
                          exact congrArg (fun k => (Functor.OplaxMonoidal.δ (η.app Y).toFunctor
                              ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj A))
                              ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj B)) ≫
                              ((η.app Y).toFunctor.map (αinv.app A) ⊗ₘ (η.app Y).toFunctor.map (αinv.app B)) ≫
                              Functor.LaxMonoidal.μ (η.app Y).toFunctor
                                ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                                ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj B))) ≫
                            (η.app Y).toFunctor.map
                              (Functor.LaxMonoidal.μ (P.diagram.map φ).toFunctor ((e.inv.app X).toFunctor.obj A)
                                ((e.inv.app X).toFunctor.obj B)) ≫
                              α.app (((e.inv.app X).toFunctor.obj A) ⊗ ((e.inv.app X).toFunctor.obj B)) ≫ k) ((Functor.map_comp _ _ _).symm.trans (congrArg _ hμX))
                  _ = Functor.OplaxMonoidal.δ (η.app Y).toFunctor
                            ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj A))
                            ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj B)) ≫
                          ((η.app Y).toFunctor.map (αinv.app A) ⊗ₘ (η.app Y).toFunctor.map (αinv.app B)) ≫
                          (α.app ((e.inv.app X).toFunctor.obj A) ⊗ₘ α.app ((e.inv.app X).toFunctor.obj B)) ≫
                          ((Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                            (Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)) ≫
                          Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor A B := by
                      rw [Category.assoc (Functor.OplaxMonoidal.δ (η.app Y).toFunctor
                              ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj A))
                              ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj B)))
                            (((η.app Y).toFunctor.map (αinv.app A) ⊗ₘ (η.app Y).toFunctor.map (αinv.app B)) ≫
                              Functor.LaxMonoidal.μ (η.app Y).toFunctor
                                ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                                ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj B)))
                            ((η.app Y).toFunctor.map
                              (Functor.LaxMonoidal.μ (P.diagram.map φ).toFunctor ((e.inv.app X).toFunctor.obj A)
                                ((e.inv.app X).toFunctor.obj B)) ≫
                              α.app (((e.inv.app X).toFunctor.obj A) ⊗ ((e.inv.app X).toFunctor.obj B)) ≫
                              (Q.diagram.map φ).toFunctor.map
                                (Functor.OplaxMonoidal.δ (η.app X).toFunctor
                                  ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) ≫
                                  ((((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                                    (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)))),
                            ← Category.assoc ((η.app Y).toFunctor.map
                              (Functor.LaxMonoidal.μ (P.diagram.map φ).toFunctor ((e.inv.app X).toFunctor.obj A)
                                ((e.inv.app X).toFunctor.obj B)))
                              (α.app (((e.inv.app X).toFunctor.obj A) ⊗ ((e.inv.app X).toFunctor.obj B)))
                              ((Q.diagram.map φ).toFunctor.map
                                (Functor.OplaxMonoidal.δ (η.app X).toFunctor
                                  ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) ≫
                                  ((((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                                    (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)))),
                            Category.assoc (((η.app Y).toFunctor.map (αinv.app A) ⊗ₘ (η.app Y).toFunctor.map (αinv.app B)))
                              (Functor.LaxMonoidal.μ (η.app Y).toFunctor
                                ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                                ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj B)))
                              (((η.app Y).toFunctor.map
                                (Functor.LaxMonoidal.μ (P.diagram.map φ).toFunctor ((e.inv.app X).toFunctor.obj A)
                                  ((e.inv.app X).toFunctor.obj B)) ≫
                                α.app (((e.inv.app X).toFunctor.obj A) ⊗ ((e.inv.app X).toFunctor.obj B))) ≫
                                (Q.diagram.map φ).toFunctor.map
                                  (Functor.OplaxMonoidal.δ (η.app X).toFunctor
                                    ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) ≫
                                    ((((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                                      (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)))),
                            ← Category.assoc (Functor.LaxMonoidal.μ (η.app Y).toFunctor
                              ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                              ((P.diagram.map φ).toFunctor.obj ((e.inv.app X).toFunctor.obj B)))
                              ((η.app Y).toFunctor.map
                                (Functor.LaxMonoidal.μ (P.diagram.map φ).toFunctor ((e.inv.app X).toFunctor.obj A)
                                  ((e.inv.app X).toFunctor.obj B)) ≫
                                α.app (((e.inv.app X).toFunctor.obj A) ⊗ ((e.inv.app X).toFunctor.obj B)))
                              ((Q.diagram.map φ).toFunctor.map
                                (Functor.OplaxMonoidal.δ (η.app X).toFunctor
                                  ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) ≫
                                  ((((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                                    (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)))),
                            hαtensor2,
                            Category.assoc (α.app ((e.inv.app X).toFunctor.obj A) ⊗ₘ α.app ((e.inv.app X).toFunctor.obj B))
                              (Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor
                                ((η.app X).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                                ((η.app X).toFunctor.obj ((e.inv.app X).toFunctor.obj B)) ≫
                                (Q.diagram.map φ).toFunctor.map
                                  (Functor.LaxMonoidal.μ (η.app X).toFunctor
                                    ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B)))
                              ((Q.diagram.map φ).toFunctor.map
                                (Functor.OplaxMonoidal.δ (η.app X).toFunctor
                                  ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) ≫
                                  ((((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                                    (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)))),
                            Category.assoc (Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor
                              ((η.app X).toFunctor.obj ((e.inv.app X).toFunctor.obj A))
                              ((η.app X).toFunctor.obj ((e.inv.app X).toFunctor.obj B)))
                              ((Q.diagram.map φ).toFunctor.map
                                (Functor.LaxMonoidal.μ (η.app X).toFunctor
                                  ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B)))
                              ((Q.diagram.map φ).toFunctor.map
                                (Functor.OplaxMonoidal.δ (η.app X).toFunctor
                                  ((e.inv.app X).toFunctor.obj A) ((e.inv.app X).toFunctor.obj B) ≫
                                  ((((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                                    (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)))),
                            hμδstep] <;> exact Eq.refl _
                  _ = (Functor.OplaxMonoidal.δ (η.app Y).toFunctor
                        ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj A))
                        ((e.inv.app Y).toFunctor.obj ((Q.diagram.map φ).toFunctor.obj B)) ≫
                        ((((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                            ((Q.diagram.map φ).toFunctor.obj A)) ⊗ₘ
                          (((η.app Y).toFunctor.asEquivalence).counitIso.hom.app
                            ((Q.diagram.map φ).toFunctor.obj B)))) ≫
                        Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor A B := by
                      rw [← Category.assoc ((η.app Y).toFunctor.map (αinv.app A) ⊗ₘ (η.app Y).toFunctor.map (αinv.app B))
                          ((α.app ((e.inv.app X).toFunctor.obj A) ⊗ₘ α.app ((e.inv.app X).toFunctor.obj B)))
                          (((Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                            (Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B)) ≫
                            Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor A B),
                        ← Category.assoc (((η.app Y).toFunctor.map (αinv.app A) ⊗ₘ (η.app Y).toFunctor.map (αinv.app B)) ≫
                            (α.app ((e.inv.app X).toFunctor.obj A) ⊗ₘ α.app ((e.inv.app X).toFunctor.obj B)))
                          ((Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app A) ⊗ₘ
                            (Q.diagram.map φ).toFunctor.map (((η.app X).toFunctor.asEquivalence).counitIso.hom.app B))
                          (Functor.LaxMonoidal.μ (Q.diagram.map φ).toFunctor A B),
                        htmap]
                      exact (Category.assoc _ _ _).symm }
  refine ⟨h, ?_, ?_⟩
  · refine ⟨e.unit.inv.as, ?_, ?_⟩
    · intro X
      rw [η.equivalenceOfIsEquivalence_unit_inv_as_app X]
      exact inferInstanceAs (IsIso (Cat.Hom.isoMk _).symm.hom)
    · intro X
      letI := P.monoidal X
      letI := Q.monoidal X
      letI := P.symmetric X
      letI := Q.symmetric X
      letI := (f.comp h).braided X
      letI := (@PicardStackMorphism.id _ _ P.diagram P.monoidal P.symmetric
        (fun f => hP f)).braided X
      let eX := (η.app X).toFunctor.asEquivalence
      letI : eX.functor.Monoidal := (f.braided X).toMonoidal
      letI : eX.inverse.Monoidal := eX.inverseMonoidal
      letI : eX.IsMonoidal := inferInstance
      haveI : NatTrans.IsMonoidal eX.unitIso.hom :=
        inferInstanceAs (NatTrans.IsMonoidal eX.unit)
      exact inferInstanceAs (NatTrans.IsMonoidal eX.unitIso.inv)
  · refine ⟨e.counit.hom.as, ?_, ?_⟩
    · intro X
      rw [η.equivalenceOfIsEquivalence_counit_hom_as_app X]
      exact inferInstanceAs (IsIso (Cat.Hom.isoMk _).hom)
    · intro X
      letI := Q.monoidal X
      letI := P.monoidal X
      letI := Q.symmetric X
      letI := P.symmetric X
      letI := (h.comp f).braided X
      letI := (@PicardStackMorphism.id _ _ Q.diagram Q.monoidal Q.symmetric
        (fun f => hQ f)).braided X
      let eX := (η.app X).toFunctor.asEquivalence
      letI : eX.functor.Monoidal := (f.braided X).toMonoidal
      letI : eX.inverse.Monoidal := eX.inverseMonoidal
      letI : eX.IsMonoidal := inferInstance
      haveI : NatTrans.IsMonoidal eX.counitIso.hom :=
        inferInstanceAs (NatTrans.IsMonoidal eX.counit)
      exact inferInstanceAs (NatTrans.IsMonoidal eX.counitIso.hom)

end PicardStackDiagram

end HodgeAtoms.Stack
