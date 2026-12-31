module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.SchemeEtaleZariski

universe u w

/-- The Zariski structure sheaf on the opens of a scheme in the larger coefficient universe,
using the equivalent category of opens and applying the ring universe lift sectionwise. -/
@[blueprint "zariski_lifted_structure_sheaf"]
def zariskiLiftedStructureSheaf (X : Scheme.{u}) :
    Sheaf ((AsSmall.equiv : X.Opens ≌ AsSmall.{w} X.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology X)) RingCat.{max u w} :=
  (presheafToSheaf _ _).obj
    ((AsSmall.equiv : X.Opens ≌ AsSmall.{w} X.Opens).inverse.op ⋙ X.ringCatSheaf.obj ⋙
      ({ obj := fun R => RingCat.of (ULift.{w} R)
         map := fun f => RingCat.ofHom
           (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
         map_id := by intro R; ext x; rfl
         map_comp := by intro R S T f g; ext x; rfl } : RingCat.{u} ⥤ RingCat.{max u w}))

end HodgeAtoms.SchemeEtaleZariski
