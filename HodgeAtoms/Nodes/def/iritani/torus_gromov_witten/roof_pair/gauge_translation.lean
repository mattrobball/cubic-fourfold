module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A constant gauge on total spaces is postcomposition by one vertical arrow. -/
theorem mixedTorsorGauge_translation {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) (c : 𝟙_ (Over S) ⟶ G.X) :
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    letI := t.fiber.act
    ∃ d : t ⟶ t, d.base = 𝟙 t.base ∧
      ∀ (x : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) (f g : x ⟶ t),
        f.base = g.base →
        (show E.obj x ⟶ G.X from x.fiber.π ≫ toUnit x.base ≫ c) •
          (show E.obj x ⟶ t.fiber.E from E.map g) = E.map f →
        g ≫ d = f := by
  intro E
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let e := torsorTranslationIso G t.fiber (toUnit t.base ≫ c)
  let d : t ⟶ t := (Pseudofunctor.CoGrothendieck.ι H t.base).map e.hom
  refine ⟨d, rfl, fun x f g hb hg => ?_⟩
  apply torsorTotalSpace_map_injective G
  · change g.base ≫ 𝟙 _ = f.base
    rw [Category.comp_id, hb]
  · let Em : x.fiber.E ⟶ t.fiber.E := ((torsorTotalSpace G).map g).hom
    rw [Functor.map_comp]
    change Em ≫
      ((torsorTotalSpace G).map ((Pseudofunctor.CoGrothendieck.ι H t.base).map e.hom)).hom =
        ((torsorTotalSpace G).map f).hom
    rw [torsorTotalSpace_map_iota, torsorTranslationIso_hom_u, ModObj.comp_smul,
      Category.comp_id Em, ← Category.assoc Em, torsorTotalSpace_map_π g, Category.assoc,
      ← Category.assoc g.base, show g.base ≫ toUnit t.base = toUnit x.base from Subsingleton.elim _ _]
    exact hg

end HodgeAtoms.Stack
