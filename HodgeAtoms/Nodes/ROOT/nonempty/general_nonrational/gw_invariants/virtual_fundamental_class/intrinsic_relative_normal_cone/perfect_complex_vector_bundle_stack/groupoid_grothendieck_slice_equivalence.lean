module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Comma.Over.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The slice of the Grothendieck construction of a groupoid-valued pseudofunctor at a
point projects equivalently onto the slice of the base at the underlying object. -/
@[blueprint "groupoid_grothendieck_slice_equivalence"]
theorem groupoidGrothendieckSlice_isEquivalence
    {B : Type*} [Category* B] (F : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat)
    [hF : ∀ U : B, IsGroupoid (F.obj ⟨op U⟩)]
    (x : F.CoGrothendieck) : (Over.post (X := x) (forget F)).IsEquivalence := by
  let p := forget F
  have hCart {a b : F.CoGrothendieck} (f : a ⟶ b) :
      p.IsStronglyCartesian (p.map f) f := by
    constructor
    intro c g v _
    let i := (F.map g.op.toLoc).toFunctor.map f.fiber ≫
      (F.mapComp f.base.op.toLoc g.op.toLoc).inv.toNatTrans.app b.fiber
    let e := @asIso _ _ _ _ i ((hF c.base).all_isIso i)
    have hv : v.base = g ≫ f.base := by
      change p.map v = g ≫ p.map f
      simpa using IsHomLift.fac' p (g ≫ p.map f) v
    let β : (F.map v.base.op.toLoc).toFunctor.obj b.fiber ⟶
        (F.map (f.base.op.toLoc ≫ g.op.toLoc)).toFunctor.obj b.fiber :=
      eqToHom (by rw [hv]; rfl)
    let u : c ⟶ a := ⟨g, v.fiber ≫ β ≫ e.inv⟩
    have hu : u ≫ f = v := by
      apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ hv.symm
      change (v.fiber ≫ β ≫ e.inv) ≫ e.hom = v.fiber ≫ β
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ⟨u, ⟨IsHomLift.map p u, hu⟩, ?_⟩
    intro u' hu'
    let := hu'.1
    have hg : u'.base = g := by
      change p.map u' = g
      simpa using IsHomLift.fac' p g u'
    cases u' with
    | mk base fiber =>
      dsimp at hg
      subst base
      have h := Pseudofunctor.CoGrothendieck.Hom.congr (hu'.2.trans hu.symm)
      refine Pseudofunctor.CoGrothendieck.Hom.ext (a := c) (b := a) ⟨g, fiber⟩ u rfl ?_
      have heq : fiber ≫ i = u.fiber ≫ i := by
        change fiber ≫ i = (u.fiber ≫ i) ≫ eqToHom rfl at h
        rw [eqToHom_refl, Category.comp_id] at h
        exact h
      change fiber = u.fiber ≫ eqToHom rfl
      rw [eqToHom_refl, Category.comp_id]
      exact (cancel_mono e.hom).mp heq
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro a b f g h
    have hbase : p.map f.left = p.map g.left := congrArg (fun j => j.left) h
    let := hCart b.hom
    let : IsHomLift p (p.map f.left) g.left := hbase.symm ▸ IsHomLift.map p g.left
    apply Over.OverMorphism.ext
    exact IsStronglyCartesian.ext p (p.map b.hom) b.hom (p.map f.left)
      ((Over.w f).trans (Over.w g).symm)
  · intro a b f
    let f' : (Over.post (X := x) p).obj a ⟶ (Over.post (X := x) p).obj b := f
    let := hCart b.hom
    have hf : p.map a.hom = f'.left ≫ p.map b.hom := (Over.w f').symm
    let u := IsStronglyCartesian.map p (p.map b.hom) b.hom hf a.hom
    refine ⟨Over.homMk u (IsStronglyCartesian.fac _ _ _ _ _), ?_⟩
    apply Over.OverMorphism.ext
    change p.map u = f'.left
    simpa using IsHomLift.fac' p f'.left u
  · intro y
    exact ⟨Over.mk (cartesianLift x.fiber y.hom), ⟨Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ y.hom = y.hom; simp)⟩⟩

end HodgeAtoms
