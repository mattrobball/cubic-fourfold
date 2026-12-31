module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory
open Scheme.Modules

namespace HodgeAtoms

universe u
variable {E C U V : Scheme.{u}}

/-- Transport a restricted module between two pullbacks of the marking. -/
def contactAlongMark (s : E ⟶ C) (t : U ⟶ V) {a b : U ⟶ E}
    {p q : V ⟶ C} (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s)
    {A : C.Modules} (i : (pullback p).obj A ≅ (pullback q).obj A) :
    (pullback a).obj ((pullback s).obj A) ≅ (pullback b).obj ((pullback s).obj A) :=
  (pullbackComp a s ≪≫ pullbackCongr ha.symm ≪≫ (pullbackComp t p).symm).app A ≪≫
    (pullback t).mapIso i ≪≫
    (pullbackComp b s ≪≫ pullbackCongr hb.symm ≪≫ (pullbackComp t q).symm).symm.app A

/-- A factorization through a Cartier power commutes with change of chart
provided its inclusion stays monic and both equations transform compatibly. -/
theorem contact_jet_commutes (s : E ⟶ C) (t : U ⟶ V) {a b : U ⟶ E}
    {p q : V ⟶ C} (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s)
    {A B : C.Modules} (m : A ⟶ 𝟙_ C.Modules) (n : B ⟶ 𝟙_ C.Modules)
    (j : A ⟶ B) (hj : j ≫ n = m)
    (i : (pullback p).obj A ≅ (pullback q).obj A)
    (l : (pullback p).obj B ≅ (pullback q).obj B)
    (hi : i.hom ≫ (pullback q).map m ≫ (pullbackObjUnitIso q).hom =
      (pullback p).map m ≫ (pullbackObjUnitIso p).hom)
    (hl : l.hom ≫ (pullback q).map n ≫ (pullbackObjUnitIso q).hom =
      (pullback p).map n ≫ (pullbackObjUnitIso p).hom)
    (hn : Mono ((pullback q).map n)) :
    (pullback a).map ((pullback s).map j) ≫ (contactAlongMark s t ha hb l).hom =
      (contactAlongMark s t ha hb i).hom ≫ (pullback b).map ((pullback s).map j) := by
  have h : (pullback p).map j ≫ l.hom = i.hom ≫ (pullback q).map j := by
    rw [← cancel_mono ((pullback q).map n), ← cancel_mono (pullbackObjUnitIso q).hom]
    simp only [Category.assoc, hl, ← Functor.map_comp_assoc, hj, hi]
  let c := pullbackComp a s ≪≫ pullbackCongr ha.symm ≪≫ (pullbackComp t p).symm
  let d := pullbackComp b s ≪≫ pullbackCongr hb.symm ≪≫ (pullbackComp t q).symm
  have h₁ : (pullback a).map ((pullback s).map j) ≫ c.hom.app B =
      c.hom.app A ≫ (pullback t).map ((pullback p).map j) := c.hom.naturality j
  have h₂ : (pullback t).map ((pullback q).map j) ≫ d.inv.app B =
      d.inv.app A ≫ (pullback b).map ((pullback s).map j) := d.inv.naturality j
  change _ ≫ c.hom.app B ≫ (pullback t).map l.hom ≫ d.inv.app B =
    (c.hom.app A ≫ (pullback t).map i.hom ≫ d.inv.app A) ≫ _
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc ((pullback t).map _),
    ← Functor.map_comp, h, Functor.map_comp, Category.assoc, h₂, Category.assoc, Category.assoc]

end HodgeAtoms
