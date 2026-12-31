module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe v w u t

set_option backward.isDefEq.respectTransparency false

/-- Factor through a Grothendieck arrow with invertible fibre component
using its inverse and the inverse compositor. The canonical lift is the
case of an identity fibre component. -/
@[blueprint "grothendieck_cocartesian_factor"]
def grothendieckCocartesianFactor {C : Type u} [Category.{v} C]
    {A : LocallyDiscrete C ⥤ᵖ Cat.{w,t}} {x y z : A.Grothendieck}
    (l : x ⟶ y) [IsIso l.fiber] (f : y.base ⟶ z.base) (d : x ⟶ z)
    (hd : d.base = l.base ≫ f) :
    {m : y ⟶ z // m.base = f ∧ l ≫ m = d ∧ ∀ k : y ⟶ z, k.base = f → l ≫ k = d → k = m} := by
  rcases d with ⟨base, fibre⟩
  change base = l.base ≫ f at hd
  subst base
  let comp := (Cat.Hom.toNatIso (A.mapComp l.base.toLoc f.toLoc)).app x.fiber
  let p := (A.map f.toLoc).toFunctor.mapIso (asIso l.fiber)
  let e := comp ≪≫ p
  let m : y ⟶ z := ⟨f, e.inv ≫ fibre⟩
  refine ⟨m, rfl, ?_, ?_⟩
  · refine Pseudofunctor.Grothendieck.Hom.ext (l ≫ m) ⟨l.base ≫ f, fibre⟩ rfl ?_
    change 𝟙 _ ≫ (comp.hom ≫ p.hom ≫ e.inv ≫ fibre) = fibre
    exact (Category.id_comp _).trans ((Category.assoc comp.hom p.hom _).symm.trans (e.hom_inv_id_assoc fibre))
  · rintro ⟨base, k⟩ hbase hk
    change base = f at hbase
    subst base
    have h := Pseudofunctor.Grothendieck.Hom.congr hk
    change comp.hom ≫ p.hom ≫ k = 𝟙 _ ≫ fibre at h
    refine Pseudofunctor.Grothendieck.Hom.ext ⟨f,k⟩ m rfl ?_
    change 𝟙 _ ≫ k = e.inv ≫ fibre
    rw [Category.id_comp]
    apply (Iso.eq_inv_comp e).mpr
    exact (Category.assoc comp.hom p.hom k).trans (h.trans (Category.id_comp fibre))

end HodgeAtoms
