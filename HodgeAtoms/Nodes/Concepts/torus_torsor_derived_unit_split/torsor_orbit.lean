module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.transport_smul

public section

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- After changing the presentation of a torsor, its fibres on test
points are still precisely the orbits for the transported action. -/
theorem torsor_orbit_of_presentation {S : Scheme.{u}} {G H W X U Y : Over S}
    [GrpObj G] [MonObj H] [ModObj G W] (π : W ⟶ U) [h : IsFppfGTorsor (G := G) π]
    (e : G ≅ H) [IsMonHom e.hom] (i : W ≅ X) (j : U ≅ Y)
    (p : X ⟶ Y) (hp : i.hom ≫ p ≫ j.inv = π) :
    letI : ModObj H X := ModObj.ofIso e i
    ∀ (D : Over S) (x y : D ⟶ X), x ≫ p = y ≫ p ↔ ∃ g : D ⟶ H, g • x = y := by
  letI : ModObj H X := ModObj.ofIso e i
  intro D x y
  have hh (a : D ⟶ X) : (a ≫ i.inv) ≫ π = (a ≫ p) ≫ j.inv := by
    rw [← hp, Category.assoc, i.inv_hom_id_assoc, Category.assoc]
  constructor
  · intro he
    obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) π (x ≫ i.inv) (y ≫ i.inv)
      (by rw [hh, hh, he])
    refine ⟨g ≫ e.hom, (cancel_mono i.inv).1 ?_⟩
    rw [ofIso_smul_point_inv e i, Category.assoc, e.hom_inv_id, Category.comp_id, hg]
  · rintro ⟨g, rfl⟩
    apply (cancel_mono j.inv).1
    rw [← hh, ← hh, ofIso_smul_point_inv e i, Hom.smul_def, Category.assoc (lift _ _),
      h.actOver, lift_snd_assoc]

end HodgeAtoms.Stack
