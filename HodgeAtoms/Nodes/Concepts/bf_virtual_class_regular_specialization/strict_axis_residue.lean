module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tame_pullback

public section

open AlgebraicGeometry CategoryTheory

open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

universe u

/-- A local unit representing the pullback of a rational function has
residue equal to the pullback on the corresponding branch closures. -/
theorem regularSpecialization_strictAxisResidue
    {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (p : X ⟶ Y) [IsDominant p] (x : X) (y : Y) (hy : p x = y)
    (π : cycleComponent X x ⟶ cycleComponent Y y) [IsDominant π]
    (hπ : π ≫ cycleComponentι Y y = cycleComponentι X x ≫ p)
    (g : Y.functionFieldˣ) (u : (X.presheaf.stalk x)ˣ)
    (hu : algebraMap _ X.functionField u.val = p.functionFieldMap g.val)
    (r : Y.presheaf.stalk y) (hr : algebraMap _ Y.functionField r = g.val)
    (t : (cycleComponent Y y).functionFieldˣ)
    (ht : t.val = cycleComponentFunctionFieldEquiv y (Y.residue y r)) :
    Units.map ((cycleComponentFunctionFieldEquiv x).toMonoidHom.comp
      (X.residue x).hom.toMonoidHom) u = Units.map π.functionFieldMap.hom.toMonoidHom t := by
  subst y
  have hv : u.val = p.stalkMap x r := by
    apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    rw [hu, ← p.functionFieldMap_algebraMap_stalk, hr]
  apply Units.ext
  change cycleComponentFunctionFieldEquiv x (X.residue x u.val) = π.functionFieldMap t.val
  rw [ht, regularSpecialization_branchFieldMap p x π hπ, hv]

end HodgeAtoms.Stack
