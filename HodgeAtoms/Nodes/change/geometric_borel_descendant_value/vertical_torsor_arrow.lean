module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_total_public.torsorTotalSpace
public import HodgeAtoms.Nodes.def.chow.edidin_graham_mixed_quotient
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.quotient_spans
import HodgeAtoms.Nodes.def.stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_scheme_total
import Mathlib.CategoryTheory.Monoidal.Mod

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}

/-- Section arrows with prescribed bases are unique: two arrows from `x` to `y` over the same
base map `b` carrying a section `s` of `x` to the same section `b ≫ v` of `y`, and compatible
with arrows `r : x ⟶ t` and `r' : y ⟶ t`, are equal.  Concretely, there is a unique
`m : x ⟶ y` over `b` carrying `s` to `b ≫ v` with `m ≫ r' = r`. -/
@[blueprint "HodgeAtoms.Stack.pointedTorsorArrowUnique"]
theorem pointedTorsorArrowUnique {S : Scheme.{u}} (G : Grp (Over S))
    {x y t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (s : x.base ⟶ x.fiber.E) (hs : s ≫ x.fiber.π = 𝟙 _)
    (v : y.base ⟶ y.fiber.E) (hv : v ≫ y.fiber.π = 𝟙 _)
    (b : x.base ⟶ y.base)
    (r : x ⟶ t) (r' : y ⟶ t)
    (hb : b ≫ r'.base = r.base)
    (he : s ≫ ((torsorTotalSpace G).map r).hom = b ≫ v ≫ ((torsorTotalSpace G).map r').hom) :
    ∃! m : x ⟶ y, m.base = b ∧ s ≫ ((torsorTotalSpace G).map m).hom = b ≫ v ∧ m ≫ r' = r := by
  have ht₁ : (b ≫ v) ≫ y.fiber.π = b := by
    rw [Category.assoc, hv, Category.comp_id]
  have he₁ : (b ≫ v) ≫ y.fiber.eps = s ≫ x.fiber.eps :=
    Over.mkIdTerminal.hom_ext _ _
  obtain ⟨m₀, ⟨hm₀_base, hm₀_sect⟩, hm₀_uniq⟩ :=
    quotientSlice_existsUnique_arrow_of_section (P := Over.mk (𝟙 S)) (G := G.X) x y s hs
      b (b ≫ v) ht₁ he₁
  have hsm₀ : s ≫ ((torsorTotalSpace G).map m₀).hom = b ≫ v := by
    rw [torsorTotalSpace_map_hom G m₀]; exact hm₀_sect
  have ht₂ : (s ≫ ((torsorTotalSpace G).map r).hom) ≫ t.fiber.π = r.base := by
    rw [Category.assoc, torsorTotalSpace_map_π, ← Category.assoc, hs, Category.id_comp]
  have he₂ : (s ≫ ((torsorTotalSpace G).map r).hom) ≫ t.fiber.eps = s ≫ x.fiber.eps :=
    Over.mkIdTerminal.hom_ext _ _
  obtain ⟨n₀, _hn₀, hn₀_uniq⟩ :=
    quotientSlice_existsUnique_arrow_of_section (P := Over.mk (𝟙 S)) (G := G.X) x t s hs r.base
      (s ≫ ((torsorTotalSpace G).map r).hom) ht₂ he₂
  have hrn₀ : r = n₀ :=
    hn₀_uniq r ⟨rfl, by rw [← torsorTotalSpace_map_hom G r]⟩
  have hcomp_base : (m₀ ≫ r').base = r.base := by
    change m₀.base ≫ r'.base = r.base
    rw [hm₀_base, hb]
  have hcomp_sect : s ≫ ((torsorTotalSpace G).map (m₀ ≫ r')).hom =
      s ≫ ((torsorTotalSpace G).map r).hom := by
    rw [Functor.map_comp, Mod.comp_hom', ← Category.assoc, hsm₀, Category.assoc, he]
  have hmn₀ : m₀ ≫ r' = n₀ :=
    hn₀_uniq (m₀ ≫ r') ⟨hcomp_base, by
      rw [(torsorTotalSpace_map_hom G (m₀ ≫ r')).symm]; exact hcomp_sect⟩
  have hmr : m₀ ≫ r' = r := hmn₀.trans hrn₀.symm
  refine ⟨m₀, ⟨hm₀_base, hsm₀, hmr⟩, ?_⟩
  intro m hm
  exact hm₀_uniq m ⟨hm.1, by
    rw [(torsorTotalSpace_map_hom G m).symm]; exact hm.2.1⟩

end HodgeAtoms.Stack
