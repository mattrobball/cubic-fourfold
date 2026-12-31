module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

/-- A translation inserted into a chain of torsor maps acts by its pullback on the source. -/
theorem torsorTranslation_insert_total {S : Scheme.{0}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {a b c d t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : d ⟶ t)
    (φ : d ⟶ d) (u : d.base ⟶ G.X) (v : a.base ⟶ G.X)
    (he : φ = (Pseudofunctor.CoGrothendieck.ι _ d.base).map
      (torsorTranslationIso G d.fiber u).hom)
    (hb : (f ≫ g ≫ h).base ≫ u = v) :
    letI := t.fiber.act
    ((torsorTotalSpace G).map ((f ≫ g ≫ h) ≫ φ ≫ k)).hom =
      (a.fiber.π ≫ v) • (show a.fiber.E ⟶ t.fiber.E from
        ((torsorTotalSpace G).map (f ≫ g ≫ h ≫ k)).hom) := by
  let _ := a.fiber.act
  let _ := t.fiber.act
  let E := torsorTotalSpace G
  let m := f ≫ g ≫ h
  let z : a.fiber.E ⟶ t.fiber.E := (E.map (m ≫ k)).hom
  have : IsModHom G.X z := (E.map (m ≫ k)).isModHom
  let ψ := (Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) a.base).map
    (torsorTranslationIso G a.fiber v).hom
  have w : m ≫ φ ≫ k = ψ ≫ (m ≫ k) := by
    have hn : m ≫ φ = ψ ≫ m :=
      (congrArg (m ≫ ·) he).trans (torsorTranslationIso_total_nat G m v u hb).symm
    exact (Category.assoc m φ k).symm.trans
      ((congrArg (· ≫ k) hn).trans (Category.assoc ψ m k))
  have hm : f ≫ g ≫ h ≫ k = m ≫ k :=
    (congrArg (f ≫ ·) (Category.assoc g h k).symm).trans (Category.assoc f (g ≫ h) k).symm
  have hw : (E.map (m ≫ φ ≫ k)).hom = (E.map ψ).hom ≫ z :=
    congrArg (fun j => j.hom) ((congrArg E.map w).trans (E.map_comp ψ (m ≫ k)))
  refine hw.trans ?_
  rw [hm]
  change (E.map ψ).hom ≫ z = (a.fiber.π ≫ v) • z
  have ht : (E.map ψ).hom = (a.fiber.π ≫ v) • (𝟙 a.fiber.E) :=
    (torsorTotalSpace_map_iota G (torsorTranslationIso G a.fiber v).hom).trans
      (torsorTranslationIso_hom_u G a.fiber v)
  exact (congrArg (· ≫ z) ht).trans
    ((IsModHom.map_smul z (a.fiber.π ≫ v) (𝟙 a.fiber.E)).trans
      (congrArg ((a.fiber.π ≫ v) • ·) (Category.id_comp z)))

/-- Comparing two translating sections over the same test scheme. -/
theorem torsorTranslation_base_of_lifts {S V : Scheme.{0}} (G : Grp (Over S))
    {a b c d : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (u : d.base ⟶ G.X) (v : a.base ⟶ G.X)
    (ha : a.base.left = V) (hd : d.base.left = V)
    (hu : eqToHom ha.symm ≫ v.left = eqToHom hd.symm ≫ u.left)
    (hf : (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (𝟙 V) f)
    (hg : (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (𝟙 V) g)
    (hh : (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (𝟙 V) h) :
    (f ≫ g ≫ h).base ≫ u = v := by
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  have hgh : (totalProj H).IsHomLift (𝟙 V) (g ≫ h) :=
    IsHomLift.comp_lift_id_left (totalProj H) (𝟙 V) h g
  have hall : (totalProj H).IsHomLift (𝟙 V) (f ≫ g ≫ h) :=
    IsHomLift.comp_lift_id_left (totalProj H) (𝟙 V) (g ≫ h) f
  have he : (f ≫ g ≫ h).base.left = eqToHom ha ≫ eqToHom hd.symm := by
    change (totalProj H).map (f ≫ g ≫ h) = _
    rw [IsHomLift.fac' (totalProj H) (𝟙 V) (f ≫ g ≫ h), Category.id_comp, eqToHom_trans, eqToHom_trans]
    rfl
  apply Over.OverMorphism.ext
  change (f ≫ g ≫ h).base.left ≫ u.left = v.left
  rw [he, Category.assoc, ← hu, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end HodgeAtoms.Stack
