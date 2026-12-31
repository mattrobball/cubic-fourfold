module

public import Mathlib.CategoryTheory.Monoidal.Ring
public meta import HodgeAtoms.Blueprint.Attr

/-!
# Transport of commutative ring objects

Finite-product preservation is recorded by `[F.Braided]`, as in Mathlib's `mapCommGrp`.
Between cartesian monoidal categories this is equivalent to preservation of finite products:
`Functor.Braided.ofChosenFiniteProducts` supplies the structure from
`PreservesFiniteProducts F`, and the monoidal structure is unique.

The single declaration bundles the transport functors and their comparisons, using Mathlib's
ring-object categories throughout. Its adjunction component includes explicit agreement
properties for the hom-set bijection in both directions, the unit, and the counit.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CategoryTheory.Functor
open scoped Obj

/-- One bundle containing transport of commutative ring objects, the identity and composition
comparisons, transport of natural isomorphisms, and transport of adjunctions. The forgetful
functor equalities specify the underlying objects and morphisms. The last subtype specifies
agreement of both directions of the hom-set bijection, the unit, and the counit.
All categories are taken in arbitrary common ambient object and morphism universes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.finite_product_comm_ring_object_transport"]
def finiteProductCommRingObjectTransport :
    Σ' (T : ∀ (A B : Type u) [Category.{v} A] [CartesianMonoidalCategory A] [BraidedCategory A]
      [Category.{v} B] [CartesianMonoidalCategory B] [BraidedCategory B] (F : A ⥤ B) [F.Braided],
      {H : CommRingObjCat A ⥤ CommRingObjCat B //
        H ⋙ CommRingObjCat.forget B = CommRingObjCat.forget A ⋙ F}),
    (∀ (A : Type u) [Category.{v} A] [CartesianMonoidalCategory A] [BraidedCategory A],
      (T A A (𝟭 A)).1 ≅ 𝟭 (CommRingObjCat A)) ×'
    (∀ (A B E : Type u) [Category.{v} A] [CartesianMonoidalCategory A] [BraidedCategory A]
      [Category.{v} B] [CartesianMonoidalCategory B] [BraidedCategory B]
      [Category.{v} E] [CartesianMonoidalCategory E] [BraidedCategory E] (F : A ⥤ B) [F.Braided] (G : B ⥤ E) [G.Braided],
      (T A E (F ⋙ G)).1 ≅ (T A B F).1 ⋙ (T B E G).1) ×'
    (∀ (A B : Type u) [Category.{v} A] [CartesianMonoidalCategory A] [BraidedCategory A]
      [Category.{v} B] [CartesianMonoidalCategory B] [BraidedCategory B] (F F' : A ⥤ B) [F.Braided] [F'.Braided] (e : F ≅ F'),
      {i : (T A B F).1 ≅ (T A B F').1 //
        (∀ R, HEq (i.hom.app R).hom (e.hom.app R.X)) ∧
        (∀ R, HEq (i.inv.app R).hom (e.inv.app R.X))}) ×'
    (∀ (A B : Type u) [Category.{v} A] [CartesianMonoidalCategory A] [BraidedCategory A]
      [Category.{v} B] [CartesianMonoidalCategory B] [BraidedCategory B] (F : A ⥤ B) [F.Braided] (G : B ⥤ A) [G.Braided] (a : F ⊣ G),
      {b : (T A B F).1 ⊣ (T B A G).1 //
        (∀ R S (f : (T A B F).1.obj R ⟶ S),
          HEq (b.homEquiv R S f).hom
            (a.homEquiv R.X S.X
              (eqToHom (congrArg (fun H => H.obj R) (T A B F).2).symm ≫ f.hom))) ∧
        (∀ R S (g : R ⟶ (T B A G).1.obj S),
          HEq ((b.homEquiv R S).symm g).hom
            ((a.homEquiv R.X S.X).symm
              (g.hom ≫ eqToHom (congrArg (fun H => H.obj S) (T B A G).2)))) ∧
        (∀ R, HEq (b.unit.app R).hom (a.unit.app R.X)) ∧
        (∀ S, HEq (b.counit.app S).hom (a.counit.app S.X))}) := by
  let transport {C D : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
      [BraidedCategory C] [Category.{v} D] [CartesianMonoidalCategory D] [BraidedCategory D]
      (F : C ⥤ D) [F.Braided] : CommRingObjCat C ⥤ CommRingObjCat D := by
    let transportRing (R : C) [CommRingObj R] : CommRingObj (F.obj R) := by
      letI : AddGrpObj (F.obj R) := F.addGrpObjObj
      letI : MonObj (F.obj R) := F.monObjObj R
      exact {
        add_comm := by
          dsimp
          rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
            IsCommAddMonObj.add_comm]
        mul_comm := by
          dsimp
          rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
            IsCommMonObj.mul_comm]
        mul_add := by
          rw [← cancel_epi ((Monoidal.μIso F R (R ⊗ R)).inv ≫
            F.obj R ◁ (Monoidal.μIso F R R).inv)]
          simp only [obj.μ_def, obj.σ_def, Category.assoc, Monoidal.μIso_inv,
            MonoidalCategory.whiskerLeft_comp_assoc]
          simp only [comp_lift_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            δ_fst, δ_snd, δ_natural_right_assoc, Monoidal.δ_μ_assoc,
            ← Functor.map_comp, Monoidal.lift_μ_assoc]
          rw [RingObj.mul_add R]
        add_mul := by
          rw [← cancel_epi ((Monoidal.μIso F (R ⊗ R) R).inv ≫
            (Monoidal.μIso F R R).inv ▷ F.obj R)]
          simp only [obj.μ_def, obj.σ_def, Category.assoc, Monoidal.μIso_inv,
            MonoidalCategory.comp_whiskerRight_assoc]
          simp only [comp_lift_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
            δ_fst, δ_snd, δ_natural_left_assoc, Monoidal.δ_μ_assoc,
            ← Functor.map_comp, Monoidal.lift_μ_assoc]
          rw [RingObj.add_mul R] }
    exact {
      obj R := letI := transportRing R.X; ⟨F.obj R.X⟩
      map := fun {X Y} f => by
        letI := transportRing X.X
        letI := transportRing Y.X
        exact { hom := F.map f.hom, isRingHom := {} }
    }
  let T := fun (A B : Type u) [Category.{v} A] [CartesianMonoidalCategory A]
    [BraidedCategory A] [Category.{v} B] [CartesianMonoidalCategory B] [BraidedCategory B]
    (F : A ⥤ B) [F.Braided] =>
    (⟨transport F, rfl⟩ : {H : CommRingObjCat A ⥤ CommRingObjCat B //
      H ⋙ CommRingObjCat.forget B = CommRingObjCat.forget A ⋙ F})
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro A _ _ _
    refine NatIso.ofComponents (fun R => ?_) ?_
    · exact {
        hom := { hom := 𝟙 R.X, isRingHom := {
          toIsMonHom := ((mapMonIdIso (C := A)).hom.app ⟨R.X⟩).isMonHom_hom
          toIsAddMonHom := ((mapAddMonIdIso (C := A)).hom.app ⟨R.X⟩).isAddMonHom_hom } }
        inv := { hom := 𝟙 R.X, isRingHom := {
          toIsMonHom := ((mapMonIdIso (C := A)).inv.app ⟨R.X⟩).isMonHom_hom
          toIsAddMonHom := ((mapAddMonIdIso (C := A)).inv.app ⟨R.X⟩).isAddMonHom_hom } } }
    · intro R S f
      apply CommRingObjCat.hom_ext
      exact Category.comp_id _ |>.trans (Category.id_comp _).symm
  · intro A B E _ _ _ _ _ _ _ _ _ F _ G _
    refine NatIso.ofComponents (fun R => ?_) ?_
    · exact {
        hom := { hom := 𝟙 _, isRingHom := {
          toIsMonHom := ((mapMonCompIso (F := F) (G := G)).hom.app ⟨R.X⟩).isMonHom_hom
          toIsAddMonHom :=
            ((mapAddMonCompIso (F := F) (G := G)).hom.app ⟨R.X⟩).isAddMonHom_hom } }
        inv := { hom := 𝟙 _, isRingHom := {
          toIsMonHom := ((mapMonCompIso (F := F) (G := G)).inv.app ⟨R.X⟩).isMonHom_hom
          toIsAddMonHom :=
            ((mapAddMonCompIso (F := F) (G := G)).inv.app ⟨R.X⟩).isAddMonHom_hom } } }
    · intro R S f
      apply CommRingObjCat.hom_ext
      exact Category.comp_id _ |>.trans (Category.id_comp _).symm
  · intro A B _ _ _ _ _ _ F F' _ _ e
    let i : transport F ≅ transport F' := NatIso.ofComponents (fun R => {
      hom := { hom := e.hom.app R.X, isRingHom := {
        toIsMonHom := ((mapMonNatTrans e.hom).app ⟨R.X⟩).isMonHom_hom
        toIsAddMonHom := ((mapAddMonNatTrans e.hom).app ⟨R.X⟩).isAddMonHom_hom } }
      inv := { hom := e.inv.app R.X, isRingHom := {
        toIsMonHom := ((mapMonNatTrans e.inv).app ⟨R.X⟩).isMonHom_hom
        toIsAddMonHom := ((mapAddMonNatTrans e.inv).app ⟨R.X⟩).isAddMonHom_hom } }
      hom_inv_id := by apply CommRingObjCat.hom_ext; exact e.hom_inv_id_app R.X
      inv_hom_id := by apply CommRingObjCat.hom_ext; exact e.inv_hom_id_app R.X })
      (by intro R S f; apply CommRingObjCat.hom_ext; exact e.hom.naturality f.hom)
    exact ⟨i, ⟨fun _ => HEq.rfl, fun _ => HEq.rfl⟩⟩
  · intro A B _ _ _ _ _ _ F _ G _ a
    let b : transport F ⊣ transport G := {
      unit := {
        app R := { hom := a.unit.app R.X, isRingHom := {
          toIsMonHom := by
            have h := (((mapMonIdIso (C := A)).inv ≫ mapMonNatTrans a.unit ≫
              (mapMonCompIso (F := F) (G := G)).hom).app ⟨R.X⟩).isMonHom_hom
            change @IsMonHom A _ _ R.X (G.obj (F.obj R.X))
              R.commRingObj.toMonObj
              ((transport G).obj ((transport F).obj R)).commRingObj.toMonObj (𝟙 _ ≫ a.unit.app R.X ≫ 𝟙 _) at h
            rw [Category.id_comp, Category.comp_id] at h
            exact h
          toIsAddMonHom := by
            have h := (((mapAddMonIdIso (C := A)).inv ≫ mapAddMonNatTrans a.unit ≫
              (mapAddMonCompIso (F := F) (G := G)).hom).app ⟨R.X⟩).isAddMonHom_hom
            change @IsAddMonHom A _ _ R.X (G.obj (F.obj R.X))
              R.commRingObj.toAddMonObj
              ((transport G).obj ((transport F).obj R)).commRingObj.toAddMonObj (𝟙 _ ≫ a.unit.app R.X ≫ 𝟙 _) at h
            rw [Category.id_comp, Category.comp_id] at h
            exact h } }
        naturality := by
          intro R S f
          apply CommRingObjCat.hom_ext
          exact a.unit.naturality f.hom }
      counit := {
        app S := { hom := a.counit.app S.X, isRingHom := {
          toIsMonHom := by
            have h := (((mapMonCompIso (F := G) (G := F)).inv ≫ mapMonNatTrans a.counit ≫
              (mapMonIdIso (C := B)).hom).app ⟨S.X⟩).isMonHom_hom
            change @IsMonHom B _ _ (F.obj (G.obj S.X)) S.X
              ((transport F).obj ((transport G).obj S)).commRingObj.toMonObj
              S.commRingObj.toMonObj (𝟙 _ ≫ a.counit.app S.X ≫ 𝟙 _) at h
            rw [Category.id_comp, Category.comp_id] at h
            exact h
          toIsAddMonHom := by
            have h := (((mapAddMonCompIso (F := G) (G := F)).inv ≫
              mapAddMonNatTrans a.counit ≫
              (mapAddMonIdIso (C := B)).hom).app ⟨S.X⟩).isAddMonHom_hom
            change @IsAddMonHom B _ _ (F.obj (G.obj S.X)) S.X
              ((transport F).obj ((transport G).obj S)).commRingObj.toAddMonObj
              S.commRingObj.toAddMonObj (𝟙 _ ≫ a.counit.app S.X ≫ 𝟙 _) at h
            rw [Category.id_comp, Category.comp_id] at h
            exact h } }
        naturality := by
          intro R S f
          apply CommRingObjCat.hom_ext
          exact a.counit.naturality f.hom }
      left_triangle_components := by
        intro R
        apply CommRingObjCat.hom_ext
        exact a.left_triangle_components R.X
      right_triangle_components := by
        intro S
        apply CommRingObjCat.hom_ext
        exact a.right_triangle_components S.X }
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · intro R S f
      apply heq_of_eq
      change a.unit.app R.X ≫ G.map f.hom =
        a.unit.app R.X ≫ G.map (eqToHom (rfl : F.obj R.X = F.obj R.X) ≫ f.hom)
      rw [eqToHom_refl, Category.id_comp]
    · intro R S g
      apply heq_of_eq
      change F.map g.hom ≫ a.counit.app S.X =
        F.map (g.hom ≫ eqToHom (rfl : G.obj S.X = G.obj S.X)) ≫ a.counit.app S.X
      rw [eqToHom_refl, Category.comp_id]
    · intro R
      rfl
    · intro S
      rfl

end CategoryTheory
