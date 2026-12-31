module

public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api

public section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory
open scoped MonObj Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The change of section between two pullbacks can be checked after mapping
to a common reference torsor. -/
theorem contact_orbit_sections {S : Scheme.{0}} (G : Grp (Over S))
    {x y z : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (k l : x ⟶ y) (ρ : y ⟶ z) (hρ : k ≫ ρ = l ≫ ρ) :
    let E := torsorTotalSpace G
    let π := torsorTotalProjection G
    let Sec := fun a : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck => {s : a.base ⟶ (E.obj a).X // s ≫ π.app a = 𝟙 _}
    ∀ (s : Sec y) (g : x.base ⟶ G.X),
      g • (k.base ≫ s.val ≫ (E.map ρ).hom) = l.base ≫ s.val ≫ (E.map ρ).hom →
      ∃ (u v : Sec x),
        u.val ≫ (E.map k).hom = k.base ≫ s.val ∧
        v.val ≫ (E.map l).hom = l.base ≫ s.val ∧ g • u.val = v.val := by
  intro E π Sec s g hg
  have liftSec (m : x ⟶ y) : ∃ u : Sec x, u.val ≫ (E.map m).hom = m.base ≫ s.val := by
    have w : (m.base ≫ s.val) ≫ π.app y = 𝟙 _ ≫ m.base := by
      rw [Category.assoc, s.property, Category.comp_id, Category.id_comp]
    have sq := torsorTotalSpaceCartesianSquare G m
    exact ⟨⟨sq.lift _ _ w, sq.lift_snd _ _ _⟩, sq.lift_fst _ _ _⟩
  obtain ⟨u, hu⟩ := liftSec k
  obtain ⟨v, hv⟩ := liftSec l
  refine ⟨u, v, hu, hv, ?_⟩
  have ht : @IsFppfGTorsor S G.X x.base (E.obj x).X _ (E.obj x).mod (π.app x) := x.fiber.isTorsor
  have w : (g • u.val) ≫ π.app x = v.val ≫ π.app x := by
    rw [Hom.smul_def, Category.assoc, ht.actOver, lift_snd_assoc, u.property, v.property]
  apply (torsorTotalSpaceCartesianSquare G (k ≫ ρ)).hom_ext _ w
  have he : (E.map (k ≫ ρ)).hom = (E.map k).hom ≫ (E.map ρ).hom := by
    rw [E.map_comp]; rfl
  have he' : (E.map (l ≫ ρ)).hom = (E.map l).hom ≫ (E.map ρ).hom := by
    rw [E.map_comp]; rfl
  change (g • u.val) ≫ (E.map (k ≫ ρ)).hom = v.val ≫ (E.map (k ≫ ρ)).hom
  have hh : g • (u.val ≫ (E.map (k ≫ ρ)).hom) = l.base ≫ s.val ≫ (E.map ρ).hom := by
    rw [he, ← Category.assoc, hu, Category.assoc, hg]
  rw [IsModHom.map_smul, hh]
  exact (show v.val ≫ (E.map (k ≫ ρ)).hom = l.base ≫ s.val ≫ (E.map ρ).hom from by
    rw [hρ, he', ← Category.assoc, hv, Category.assoc]).symm

end HodgeAtoms.Stack
