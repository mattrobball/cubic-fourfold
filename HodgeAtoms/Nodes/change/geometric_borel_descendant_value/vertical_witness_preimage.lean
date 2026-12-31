module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.twist

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open TauCeti.Stack.twoFiberProduct
open Pseudofunctor.CoGrothendieck (map ι)

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false

/-- A fibrewise equivalence normalizing the witness reaches every canonical
gluing, preserving both the test and the map to the marked torsor. -/
theorem mixedWitnessPreimage {S : Scheme.{0}} {X B Y : StackOver S}
    (q : StackOver.Hom X Y) (p : StackOver.Hom B Y)
    {D₁ T C : Type*} [Category* D₁] [Category* T] [Category* C]
    (s : X.X.toSchPseudofunctor.CoGrothendieck ⥤ D₁) (E : D₁ ⥤ T) (U : T ⥤ C) (t : C) :
    let D := TauCeti.Stack.twoFiberProduct.{1, 0} q.left p.left
    let c := Pseudofunctor.CoGrothendieck.map (fst.{1, 0} q.left p.left)
    let R := (c ⋙ s ⋙ E) ⋙ U
    let J := snd.{1, 0} q.left p.left ≫ p.left
    let L := fun e : J ≅ J =>
      lift.{1, 0} q.left p.left (fst.{1, 0} q.left p.left) (snd.{1, 0} q.left p.left)
        (iso.{1, 0} q.left p.left ≪≫ e)
    ∀ (ρ σ : R ⟶ (Functor.const _).obj t) (e : J ≅ J),
      (∀ (x : D.CoGrothendieck) (i : ((J.app ⟨op x.base⟩).toFunctor.obj x.fiber) ≅
          ((J.app ⟨op x.base⟩).toFunctor.obj x.fiber)),
        i.hom = (e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber →
        ρ.app ⟨x.base, ⟨x.fiber.fst, x.fiber.snd, x.fiber.iso ≪≫ i⟩⟩ = σ.app x) →
      ∀ (V : Scheme.{0}), ((L e).app ⟨op V⟩).toFunctor.EssSurj →
      ∀ x : D.obj ⟨op V⟩, ∃ y : D.obj ⟨op V⟩, Nonempty (y.snd ⟶ x.snd) ∧
        ∃ i : c.obj ⟨V,y⟩ ≅ c.obj ⟨V,x⟩, i.hom.base = 𝟙 V ∧
          U.map ((s ⋙ E).map i.hom) ≫ ρ.app ⟨V,x⟩ = σ.app ⟨V,y⟩ := by
  intro D c R J L ρ σ e he V hs x
  let K := ((L e).app ⟨op V⟩).toFunctor
  let y := K.objPreimage x
  let j := K.objObjPreimageIso x
  let f := (ι D V).mapIso j
  let i := c.mapIso f
  refine ⟨y,⟨j.hom.snd⟩,i,rfl,?_⟩
  have h := ρ.naturality f.hom
  simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.comp_id] at h
  let b := snd.{1,0} q.left p.left
  exact h.trans (he ⟨V,y⟩ (liftIso.{1,0} p.left p.left b b e ⟨op V⟩ y) rfl)

end HodgeAtoms.Stack
