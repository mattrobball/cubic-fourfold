module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

private theorem cat_heq_conj {A A' B B' : Cat} (hA : A' = A) (hB : B' = B) (f : A ⟶ B) :
    HEq (eqToHom hA ≫ f ≫ eqToHom hB.symm) f := by
  subst hA hB; simp

/-- A heterogeneous equality of functors whose source and target categories are equal identifies
one with the other transported along those equalities. -/
theorem cat_eq_of_heq {A A' B B' : Cat} (hA : A' = A) (hB : B' = B) {g : A' ⟶ B'}
    {f : A ⟶ B} (h : HEq g f) : g = eqToHom hA ≫ f ≫ eqToHom hB.symm := by
  subst hA hB; simp [eq_of_heq h]

private theorem shrink_functor_inverse (D : Type*) [Category D] [LocallySmall.{u} D] :
    (ShrinkHoms.equivalence.{u} D).functor ⋙ (ShrinkHoms.equivalence D).inverse = 𝟭 D :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    simp only [Functor.comp_map, ShrinkHoms.equivalence, ShrinkHoms.functor, ShrinkHoms.inverse,
      Functor.id_map]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Equiv.symm_apply_apply _ f)

/-- The shrunk restriction-and-change-of-group functor between fixed fibre categories. -/
private noncomputable def fixRes (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i j : TorusReparametrizations T) (σ : j.presheaf ⟶ i.presheaf)
    (h : σ ≫ i.overTarget = j.overTarget) {V U : Over S} (f : V ⟶ U) :
    torusFixedFiberCat X A i U ⟶ torusFixedFiberCat X A j V := by
  letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  letI : (HomotopyFixedFiber.evaluate j.overTarget A V).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
  letI : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A V) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
  exact ((ShrinkHoms.equivalence _).inverse ⋙
    HomotopyFixedFiber.restrict i.overTarget σ j.overTarget h A f ⋙
      (ShrinkHoms.equivalence _).functor).toCatHom

private theorem fixRes_congr (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i j : TorusReparametrizations T) {σ σ' : j.presheaf ⟶ i.presheaf}
    (h : σ ≫ i.overTarget = j.overTarget) (h' : σ' ≫ i.overTarget = j.overTarget)
    {V U : Over S} {f f' : V ⟶ U} (hσ : σ = σ') (hf : f = f') :
    fixRes X A i j σ h f = fixRes X A i j σ' h' f' := by
  subst hσ hf; rfl

private theorem fixRes_comp (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i j k : TorusReparametrizations T) (σ : j.presheaf ⟶ i.presheaf)
    (h : σ ≫ i.overTarget = j.overTarget) (σ' : k.presheaf ⟶ j.presheaf)
    (h' : σ' ≫ j.overTarget = k.overTarget) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V) :
    fixRes X A i j σ h f ≫ fixRes X A j k σ' h' g =
      fixRes X A i k (σ' ≫ σ) (by rw [Category.assoc, h, h']) (g ≫ f) := by
  unfold fixRes
  apply congrArg Functor.toCatHom
  have : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  have : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  have : (HomotopyFixedFiber.evaluate j.overTarget A V).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
  have : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A V) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
  have : (HomotopyFixedFiber.evaluate k.overTarget A W).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 W
  have : LocallySmall.{u} (HomotopyFixedFiber k.overTarget A W) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A W)
  change (ShrinkHoms.equivalence.{u} _).inverse ⋙
      HomotopyFixedFiber.restrict _ σ _ h A f ⋙
        ((ShrinkHoms.equivalence.{u} _).functor ⋙ (ShrinkHoms.equivalence.{u} _).inverse) ⋙
          HomotopyFixedFiber.restrict _ σ' _ h' A g ⋙ (ShrinkHoms.equivalence.{u} _).functor = _
  rw [shrink_functor_inverse, Functor.id_comp, ← Functor.assoc (HomotopyFixedFiber.restrict _ σ _ h A f),
    HomotopyFixedFiber.restrict_comp]

private theorem refine_nat (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((P i).map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    {i j : TorusReparametrizations T} (a : i ⟶ j) {V U : Over S} (f : V ⟶ U) :
    (P i).map ⟨f.op⟩ ≫ (eqToHom (hF i V) ≫ fixRes X A i j (TorusReparametrizations.refine a)
        (TorusReparametrizations.refine_overTarget a) (𝟙 V) ≫ eqToHom (hF j V).symm) =
      (eqToHom (hF i U) ≫ fixRes X A i j (TorusReparametrizations.refine a)
        (TorusReparametrizations.refine_overTarget a) (𝟙 U) ≫ eqToHom (hF j U).symm) ≫
        (P j).map ⟨f.op⟩ := by
  rw [cat_eq_of_heq (hF i U) (hF i V) (hR i f), cat_eq_of_heq (hF j U) (hF j V) (hR j f)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  rw [← Category.assoc, ← Category.assoc, fixRes_comp, fixRes_comp]
  congr 1

private noncomputable def refStrong (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((P i).map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    (hI : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((P i).mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ (i : TorusReparametrizations T) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((P i).mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h)
    {i j : TorusReparametrizations T} (a : i ⟶ j) :
    Pseudofunctor.StrongTrans (P i) (P j) where
  app b := eqToHom (hF i b.as.unop) ≫ fixRes X A i j (TorusReparametrizations.refine a)
    (TorusReparametrizations.refine_overTarget a) (𝟙 b.as.unop) ≫ eqToHom (hF j b.as.unop).symm
  naturality {b b'} f := eqToIso (refine_nat X A P hF hR a f.as.unop)
  naturality_naturality {b b'} f g η := by
    obtain rfl := CategoryTheory.obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    rw [(P i).map₂_id, (P j).map₂_id, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id]
    erw [Category.id_comp, Category.comp_id]
  naturality_id b := by
    obtain ⟨⟨U⟩⟩ := b
    obtain ⟨h1, e1⟩ := hI i U
    obtain ⟨h2, e2⟩ := hI j U
    rw [eqToIso.hom]
    erw [e1, e2]
    rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
  naturality_comp {b b' b''} f g := by
    obtain ⟨⟨U⟩⟩ := b
    obtain ⟨⟨V⟩⟩ := b'
    obtain ⟨⟨W⟩⟩ := b''
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    obtain ⟨h1, e1⟩ := hC i f.unop g.unop
    obtain ⟨h2, e2⟩ := hC j f.unop g.unop
    erw [e1, e2]
    simp only [eqToIso.hom, eqToIso.inv, Bicategory.Strict.associator_eqToIso,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]

private theorem shrink_inverse_functor (D : Type*) [Category D] [LocallySmall.{u} D] :
    (ShrinkHoms.equivalence.{u} D).inverse ⋙ (ShrinkHoms.equivalence D).functor = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    simp only [Functor.comp_map, ShrinkHoms.equivalence, ShrinkHoms.functor, ShrinkHoms.inverse,
      Functor.id_map]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Equiv.apply_symm_apply _ f)

private theorem fixRes_id (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i : TorusReparametrizations T) (U : Over S) :
    fixRes X A i i (𝟙 _) (Category.id_comp _) (𝟙 U) = 𝟙 _ := by
  unfold fixRes
  have : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  have : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  rw [HomotopyFixedFiber.restrict_id, Functor.id_comp, shrink_inverse_functor]
  rfl

private theorem refStrong_app_id (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (i : TorusReparametrizations T) (U : Over S) :
    eqToHom (hF i U) ≫ fixRes X A i i (TorusReparametrizations.refine (𝟙 i))
      (TorusReparametrizations.refine_overTarget (𝟙 i)) (𝟙 U) ≫ eqToHom (hF i U).symm = 𝟙 _ := by
  rw [fixRes_congr X A i i _ (Category.id_comp _) (TorusReparametrizations.refine_id i) rfl,
    fixRes_id]
  simp

private theorem refStrong_app_comp (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    {i j k : TorusReparametrizations T} (a : i ⟶ j) (b : j ⟶ k) (U : Over S) :
    eqToHom (hF i U) ≫ fixRes X A i k (TorusReparametrizations.refine (a ≫ b))
      (TorusReparametrizations.refine_overTarget (a ≫ b)) (𝟙 U) ≫ eqToHom (hF k U).symm =
    (eqToHom (hF i U) ≫ fixRes X A i j (TorusReparametrizations.refine a)
      (TorusReparametrizations.refine_overTarget a) (𝟙 U) ≫ eqToHom (hF j U).symm) ≫
    (eqToHom (hF j U) ≫ fixRes X A j k (TorusReparametrizations.refine b)
      (TorusReparametrizations.refine_overTarget b) (𝟙 U) ≫ eqToHom (hF k U).symm) := by
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (fixRes X A i j _ _ _), fixRes_comp]
  congr 2
  exact fixRes_congr X A i k _ _ (TorusReparametrizations.refine_comp a b) (by simp)

private noncomputable def refHom (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((P i).map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    (hI : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((P i).mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ (i : TorusReparametrizations T) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((P i).mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) {i j : TorusReparametrizations T} (a : i ⟶ j) :
    (P i) ⟶ (P j) :=
  refStrong X A P hF hR hI hC a

private theorem refHom_app_id (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((P i).map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    (hI : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((P i).mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ (i : TorusReparametrizations T) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((P i).mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) (i : TorusReparametrizations T)
    (c : LocallyDiscrete (Over S)ᵒᵖ) :
    (refHom X A P hF hR hI hC (𝟙 i)).app c = 𝟙 _ :=
  refStrong_app_id X A P hF i c.as.unop

private theorem refHom_app_comp (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((P i).map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    (hI : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((P i).mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ (i : TorusReparametrizations T) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((P i).mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) {i j k : TorusReparametrizations T}
    (a : i ⟶ j) (b : j ⟶ k) (c : LocallyDiscrete (Over S)ᵒᵖ) :
    (refHom X A P hF hR hI hC (a ≫ b)).app c = (refHom X A P hF hR hI hC a ≫ refHom X A P hF hR hI hC b).app c :=
  (refStrong_app_comp X A P hF a b c.as.unop).trans
    (Pseudofunctor.StrongTrans.comp_app (refHom X A P hF hR hI hC a) (refHom X A P hF hR hI hC b) c).symm

private theorem eqToIso_hom_whiskerRight {B : Type*} [Bicategory B]
    {a b c : B} {g h : a ⟶ b} (p : g = h) (f : b ⟶ c) :
    (eqToIso p).hom ▷ f = eqToHom (congrArg (· ≫ f) p) := by
  subst p; simp

private noncomputable def refIdIso (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((P i).map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    (hI : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((P i).mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ (i : TorusReparametrizations T) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((P i).mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) (i : TorusReparametrizations T) :
    refHom X A P hF hR hI hC (𝟙 i) ≅ 𝟙 (P i) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun b => eqToIso (refHom_app_id X A P hF hR hI hC i b)) (fun f => by
      dsimp only [refHom, refStrong]
      simp only [eqToIso.hom, Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
        Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        eqToHom_trans, eqToIso.inv]
      erw [Bicategory.whiskerLeft_eqToHom _ (refHom_app_id X A P hF hR hI hC i _),
        eqToIso_hom_whiskerRight]
      repeat (erw [eqToHom_trans]))

private noncomputable def refCompIso (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((P i).map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    (hI : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((P i).mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ (i : TorusReparametrizations T) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((P i).mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) {i j k : TorusReparametrizations T}
    (a : i ⟶ j) (b : j ⟶ k) :
    refHom X A P hF hR hI hC (a ≫ b) ≅ refHom X A P hF hR hI hC a ≫ refHom X A P hF hR hI hC b :=
  Pseudofunctor.StrongTrans.isoMk
    (fun c => eqToIso (refHom_app_comp X A P hF hR hI hC a b c)) (fun f => by
      simp only [eqToIso.hom, eqToIso.inv, Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        Bicategory.Strict.associator_eqToIso,
        Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]
      dsimp only [refHom, refStrong]
      simp only [eqToIso.hom, Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]
      repeat (first | erw [eqToHom_trans_assoc] | erw [eqToHom_trans]))

/-- Each component of the identification between equal strong transformations is the
identification between their components. -/
theorem modif_eqToHom_app {B C : Type*} [Bicategory B] [Bicategory C]
    {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (p : η = θ) (x : B) :
    (eqToHom p).as.app x = eqToHom (congrArg (fun t : F ⟶ G => t.app x) p) := by
  subst p; rfl

private theorem refLeftUnitor (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((P i).map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    (hI : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((P i).mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ (i : TorusReparametrizations T) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((P i).mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) {i j : TorusReparametrizations T} (a : i ⟶ j) :
    (refCompIso X A P hF hR hI hC (𝟙 i) a).hom ≫ (refIdIso X A P hF hR hI hC i).hom ▷ refHom X A P hF hR hI hC a ≫
      (λ_ (refHom X A P hF hR hI hC a)).hom =
    eqToHom (congrArg (fun t => refHom X A P hF hR hI hC t) (Category.id_comp a)) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro x
  rw [modif_eqToHom_app]
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
    refCompIso, refIdIso, Pseudofunctor.StrongTrans.isoMk_hom_as_app,
    Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom]
  erw [eqToIso_hom_whiskerRight]
  repeat (first | erw [eqToHom_trans_assoc] | erw [eqToHom_trans])

private theorem refRightUnitor (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((P i).map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    (hI : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((P i).mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ (i : TorusReparametrizations T) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((P i).mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) {i j : TorusReparametrizations T} (a : i ⟶ j) :
    (refCompIso X A P hF hR hI hC a (𝟙 j)).hom ≫ refHom X A P hF hR hI hC a ◁ (refIdIso X A P hF hR hI hC j).hom ≫
      (ρ_ (refHom X A P hF hR hI hC a)).hom =
    eqToHom (congrArg (fun t => refHom X A P hF hR hI hC t) (Category.comp_id a)) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro x
  rw [modif_eqToHom_app]
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.rightUnitor_hom_as_app,
    refCompIso, refIdIso, Pseudofunctor.StrongTrans.isoMk_hom_as_app,
    Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom]
  erw [Bicategory.whiskerLeft_eqToHom _ (refHom_app_id X A P hF hR hI hC j x)]
  repeat (first | erw [eqToHom_trans_assoc] | erw [eqToHom_trans])

private theorem refAssoc (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (P : TorusReparametrizations T → LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (P i).obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((P i).map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    (hI : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((P i).mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ (i : TorusReparametrizations T) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((P i).mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) {i j k l : TorusReparametrizations T}
    (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) :
    (refCompIso X A P hF hR hI hC (a ≫ b) c).hom ≫ (refCompIso X A P hF hR hI hC a b).hom ▷ refHom X A P hF hR hI hC c ≫
      (α_ (refHom X A P hF hR hI hC a) (refHom X A P hF hR hI hC b) (refHom X A P hF hR hI hC c)).hom ≫
        refHom X A P hF hR hI hC a ◁ (refCompIso X A P hF hR hI hC b c).inv ≫ (refCompIso X A P hF hR hI hC a (b ≫ c)).inv =
    eqToHom (congrArg (fun t => refHom X A P hF hR hI hC t) (Category.assoc a b c)) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro x
  rw [modif_eqToHom_app]
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    refCompIso, Pseudofunctor.StrongTrans.isoMk_hom_as_app,
    Pseudofunctor.StrongTrans.isoMk_inv_as_app,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]
  repeat (first | erw [eqToHom_trans_assoc] | erw [eqToHom_trans])

private theorem induced_eqToHom_hom {B C : Type*} [Bicategory C] {F : B → C}
    {X Y : Bicategory.InducedBicategory C F} {f g : X ⟶ Y} (p : f = g) :
    (eqToHom p).hom = eqToHom (congrArg Bicategory.InducedBicategory.Hom.hom p) := by
  subst p; rfl

private noncomputable def refDiagram (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (Y : TorusReparametrizations T → FppfSliceStack S)
    (hF : ∀ (i : TorusReparametrizations T) (U : Over S),
      (Y i).val.obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((Y i).val.map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f))
    (hI : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((Y i).val.mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ (i : TorusReparametrizations T) {W V U : Over S} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((Y i).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) :
    LocallyDiscrete (TorusReparametrizations T) ⥤ᵖ FppfSliceStack S :=
  LocallyDiscrete.mkPseudofunctor (B₀ := TorusReparametrizations T) Y
    (fun a => Bicategory.InducedBicategory.mkHom (refHom X A (fun i => (Y i).val) hF hR hI hC a))
    (fun i => Bicategory.InducedBicategory.isoMk (refIdIso X A (fun i => (Y i).val) hF hR hI hC i))
    (fun a b => Bicategory.InducedBicategory.isoMk (refCompIso X A (fun i => (Y i).val) hF hR hI hC a b))
    (by
      intro i j k l a b c
      apply Bicategory.InducedBicategory.hom₂_ext
      refine (refAssoc X A (fun i => (Y i).val) hF hR hI hC a b c).trans ?_
      rw [induced_eqToHom_hom])
    (by
      intro i j a
      apply Bicategory.InducedBicategory.hom₂_ext
      refine (refLeftUnitor X A (fun i => (Y i).val) hF hR hI hC a).trans ?_
      rw [induced_eqToHom_hom])
    (by
      intro i j a
      apply Bicategory.InducedBicategory.hom₂_ext
      refine (refRightUnitor X A (fun i => (Y i).val) hF hR hI hC a).trans ?_
      rw [induced_eqToHom_hom])

/-- The homotopy fixed stages of the reparametrizations, with the refinement maps given by
change of groups, form a strict diagram of stacks. -/
@[blueprint "torus_fixed_refinement_diagram"]
theorem torusFixedRefinementDiagram_exists (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (Y : TorusReparametrizations T → FppfSliceStack S)
    (h_fiber_eq : ∀ (i : TorusReparametrizations T) (U : Over S),
      (Y i).val.obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (h_restrict : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      letI : (HomotopyFixedFiber.evaluate i.overTarget A V).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A V) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
      HEq ((Y i).val.map ⟨f.op⟩)
        (((ShrinkHoms.equivalence _).inverse ⋙
          HomotopyFixedFiber.restrict i.overTarget (𝟙 _) i.overTarget
            (Category.id_comp _) A f ⋙ (ShrinkHoms.equivalence _).functor).toCatHom))
    (h_restrict_id : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((Y i).val.mapId ⟨op U⟩).hom = eqToHom h)
    (h_restrict_comp : ∀ (i : TorusReparametrizations T) {W V U : Over S}
      (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((Y i).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) :
    ∃ diagram : LocallyDiscrete (TorusReparametrizations T) ⥤ᵖ FppfSliceStack S,
    ∃ _ : ∀ (i : TorusReparametrizations T) (U : Over S),
      (diagram.obj ⟨i⟩).val.obj ⟨op U⟩ = torusFixedFiberCat X A i U,
    (∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      letI : (HomotopyFixedFiber.evaluate i.overTarget A V).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A V) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
      HEq ((diagram.obj ⟨i⟩).val.map ⟨f.op⟩)
        (((ShrinkHoms.equivalence _).inverse ⋙
          HomotopyFixedFiber.restrict i.overTarget (𝟙 _) i.overTarget
            (Category.id_comp _) A f ⋙ (ShrinkHoms.equivalence _).functor).toCatHom)) ∧
    (∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((diagram.obj ⟨i⟩).val.mapId ⟨op U⟩).hom = eqToHom h) ∧
    (∀ (i : TorusReparametrizations T) {W V U : Over S}
      (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((diagram.obj ⟨i⟩).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) ∧
    (∀ {i j : TorusReparametrizations T} (a : i ⟶ j) (U : Over S),
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      letI : (HomotopyFixedFiber.evaluate j.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      HEq ((diagram.map ⟨a⟩).hom.app ⟨op U⟩)
        (((ShrinkHoms.equivalence _).inverse ⋙
          HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a) j.overTarget
            (TorusReparametrizations.refine_overTarget a) A (𝟙 U) ⋙
              (ShrinkHoms.equivalence _).functor).toCatHom)) ∧
    (∀ {i j : TorusReparametrizations T} (a : i ⟶ j) {V U : Over S}
      (f : V ⟶ U),
      ∃ h, ((diagram.map ⟨a⟩).hom.naturality ⟨f.op⟩).hom = eqToHom h) ∧
    (∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((diagram.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩) = eqToHom h) ∧
    (∀ {i j k : TorusReparametrizations T} (a : i ⟶ j) (b : j ⟶ k)
      (U : Over S),
      ∃ h, ((diagram.mapComp ⟨a⟩ ⟨b⟩).hom.hom.as.app ⟨op U⟩) = eqToHom h) := by
  have hR : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      HEq ((Y i).val.map ⟨f.op⟩) (fixRes X A i i (𝟙 _) (Category.id_comp _) f) :=
    fun i _ _ f => h_restrict i f
  refine ⟨refDiagram X A Y h_fiber_eq hR h_restrict_id h_restrict_comp, h_fiber_eq, h_restrict,
    h_restrict_id, h_restrict_comp, ?_, ?_, ?_, ?_⟩
  · intro i j a U
    exact cat_heq_conj (h_fiber_eq i U) (h_fiber_eq j U) _
  · intro i j a V U f
    exact ⟨refine_nat X A (fun i => (Y i).val) h_fiber_eq hR a f, rfl⟩
  · intro i U
    exact ⟨refHom_app_id X A (fun i => (Y i).val) h_fiber_eq hR h_restrict_id h_restrict_comp i ⟨op U⟩, rfl⟩
  · intro i j k a b U
    exact ⟨refHom_app_comp X A (fun i => (Y i).val) h_fiber_eq hR h_restrict_id h_restrict_comp a b ⟨op U⟩, rfl⟩

end HodgeAtoms
