module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram

public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- A fibre-compatible monoidal stack morphism admits a zero target with constant unit
components and a zero modification with the selected slice unit components, without
specifying the monoidal structure on the zero target. -/
@[blueprint "zero_target_comparison_exists"]
theorem QuotientObject.MonoidalStackMorphism.zero_target_comparison_exists
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
    (F : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))))
    (_hF : QuotientObject.MonoidalStackMorphism.fiberCompatible d d' F) :
    ∃ (G : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
        (abelianQuotientStack J A' B' d'))
      (hGapp : ∀ U : C, letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        G.app ⟨op U⟩ =
          ((Functor.const (sliceQuotientObjects J A B d U)).obj
            (𝟙_ (sliceQuotientObjects J A' B' d' U))).toCatHom),
      ∃ (γ : Pseudofunctor.StrongTrans.Modification (F.trans 0 0 (by simp)) G),
        (∀ U : C,
          letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
          let z := Classical.choose (QuotientObject.pushforward_sum_unit (J := J) (d := d) (d' := d') U)
          ∃ (hl : (F.trans 0 0 (by simp)).app ⟨op U⟩ =
              ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (0 : A ⟶ A')) (restrict.map (0 : B ⟶ B')) (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A')) (h := (0 : B ⟶ B')) (i := d') (by simp))).w)).toCatHom)
            (hr : G.app ⟨op U⟩ =
              ((Functor.const (sliceQuotientObjects J A B d U)).obj
                (𝟙_ (sliceQuotientObjects J A' B' d' U))).toCatHom),
            γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk z).hom ≫ eqToHom hr.symm) := by
  classical
  let η := F.trans 0 0 (by simp)
  let push (U : C) :=
    let s := J.overPullback AddCommGrpCat U
    QuotientObject.pushforward (J := J.over U)
      (s.map (0 : A ⟶ A')) (s.map (0 : B ⟶ B'))
      (s.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A'))
        (h := (0 : B ⟶ B')) (i := d') (by simp))).w
  let unit (U : C) :=
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    (Functor.const (sliceQuotientObjects J A B d U)).obj
      (𝟙_ (sliceQuotientObjects J A' B' d' U))
  -- The transport works for any family of component isomorphisms. Specialize
  -- it to the family already specified by the conclusion.
  suffices transport : ∀ z : ∀ U : C, push U ≅ unit U,
      ∃ (G : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
          (abelianQuotientStack J A' B' d'))
        (_ : ∀ U : C, G.app ⟨op U⟩ = (unit U).toCatHom),
      ∃ γ : Pseudofunctor.StrongTrans.Modification η G,
        ∀ U : C, ∃ (hl : η.app ⟨op U⟩ = (push U).toCatHom)
          (hr : G.app ⟨op U⟩ = (unit U).toCatHom),
          γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk (z U)).hom ≫ eqToHom hr.symm by
    exact transport _
  intro z
  let θapp : ∀ a : LocallyDiscrete Cᵒᵖ,
      (abelianQuotientStack J A B d).obj a ⟶ (abelianQuotientStack J A' B' d').obj a :=
    fun a => (unit a.as.unop).toCatHom
  have hl (U : C) : η.app ⟨op U⟩ = (push U).toCatHom := _hF.1 0 0 (by simp) U
  let e : ∀ a : LocallyDiscrete Cᵒᵖ, η.app a ≅ θapp a := fun a =>
    eqToIso (hl a.as.unop) ≪≫ Cat.Hom.isoMk (z a.as.unop)
  refine ⟨⟨θapp, fun {a b} f =>
      Bicategory.whiskerLeftIso ((abelianQuotientStack J A B d).map f) (e b).symm ≪≫
        η.naturality f ≪≫
        Bicategory.whiskerRightIso (e a) ((abelianQuotientStack J A' B' d').map f),
      ?_, ?_, ?_⟩, fun _ => rfl, ⟨fun a => (e a).hom, ?_⟩, ?_⟩
  · intro a b f g τ
    simp [← Bicategory.whisker_exchange, ← Bicategory.whisker_exchange_assoc]
  · intro a
    simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
    calc (Bicategory.whiskerLeft ((abelianQuotientStack J A B d).map (𝟙 a)) (e a).symm.hom ≫
          (η.naturality (𝟙 a)).hom ≫
          Bicategory.whiskerRight (e a).hom ((abelianQuotientStack J A' B' d').map (𝟙 a))) ≫
        Bicategory.whiskerLeft (θapp a) ((abelianQuotientStack J A' B' d').mapId a).hom
        = Bicategory.whiskerLeft ((abelianQuotientStack J A B d).map (𝟙 a)) (e a).symm.hom ≫
          ((η.naturality (𝟙 a)).hom ≫
            Bicategory.whiskerRight (e a).hom ((abelianQuotientStack J A' B' d').map (𝟙 a)) ≫
            Bicategory.whiskerLeft (θapp a) ((abelianQuotientStack J A' B' d').mapId a).hom) := by
          rw [Category.assoc, Category.assoc]
      _ = Bicategory.whiskerLeft ((abelianQuotientStack J A B d).map (𝟙 a)) (e a).symm.hom ≫
          ((η.naturality (𝟙 a)).hom ≫
            (Bicategory.whiskerLeft (η.app a) ((abelianQuotientStack J A' B' d').mapId a).hom ≫
              Bicategory.whiskerRight (e a).hom (𝟙 ((abelianQuotientStack J A' B' d').obj a)))) := by
          rw [← Bicategory.whisker_exchange]
      _ = Bicategory.whiskerLeft ((abelianQuotientStack J A B d).map (𝟙 a)) (e a).symm.hom ≫
          (((Bicategory.whiskerRight ((abelianQuotientStack J A B d).mapId a).hom (η.app a) ≫
              (Bicategory.leftUnitor (η.app a)).hom ≫ (Bicategory.rightUnitor (η.app a)).inv) ≫
            Bicategory.whiskerRight (e a).hom (𝟙 ((abelianQuotientStack J A' B' d').obj a)))) := by
          congr 1
          rw [← Category.assoc, η.naturality_id]
      _ = Bicategory.whiskerRight ((abelianQuotientStack J A B d).mapId a).hom (θapp a) ≫
          (Bicategory.leftUnitor (θapp a)).hom ≫ (Bicategory.rightUnitor (θapp a)).inv := by
          simp only [Bicategory.whisker_exchange_assoc, Category.assoc]
          congr 1
          change (𝟙 (θapp a) ≫ (e a).inv) ≫ (e a).hom ≫ 𝟙 (θapp a) =
            𝟙 (θapp a) ≫ 𝟙 (θapp a)
          simp only [Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  · intro a b c f g
    simp [← Bicategory.whisker_exchange]
    simp [Bicategory.whisker_exchange_assoc]
  · intro a b f
    simp [- Bicategory.whiskerLeft_comp]
  · intro U
    refine ⟨hl U, rfl, ?_⟩
    exact congrArg (eqToHom (hl U) ≫ ·) (Category.comp_id (Cat.Hom.isoMk (z U)).hom).symm


end HodgeAtoms.Stack
