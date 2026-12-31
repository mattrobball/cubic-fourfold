module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.AlgebraicGeometry.Spaces.FlatGlobalSectionsRingHom

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Flatness is unchanged by transporting both stalk rings through the
canonical stalk isomorphisms of the universe lift. -/
private theorem flat_stalk_lift {Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ Z) (x : Y)
    (hf : (f.toHom.stalkMap x).hom.Flat) :
    ((locallyRingedSpaceULiftMap f).toHom.stalkMap (ULift.up x)).hom.Flat := by
  let l := (locallyRingedSpaceULiftMap f).toHom
  let F := HodgeAtoms.commRingUniverseLift.{u + 1, u}
  have square : l.stalkMap ⟨x⟩ ≫ (stalkULiftIso Y ⟨x⟩).hom =
      (stalkULiftIso Z (l.base ⟨x⟩)).hom ≫ F.map (f.toHom.stalkMap x) := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hx
    have sections : l.c.app (Opposite.op U) =
        F.map (f.toHom.c.app (Opposite.op ((uliftOpensFunctor ↥Z).obj U))) ≫
          F.map (Y.presheaf.map ((locallyRingedSpaceULiftMapOpensIso f).hom.app
            (Opposite.op U))) := rfl
    rw [← Category.assoc, PresheafedSpace.stalkMap_germ, Category.assoc,
      stalkULiftIso_germ, ← Category.assoc _ (stalkULiftIso Z _).hom,
      stalkULiftIso_germ, sections]
    change (F.map _ ≫ F.map _) ≫ F.map _ =
      F.map (Z.presheaf.germ ((uliftOpensFunctor ↥Z).obj U) (f.toHom.base x)
        ⟨l.base ⟨x⟩, hx, rfl⟩) ≫ F.map (f.toHom.stalkMap x)
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      PresheafedSpace.stalkMap_germ]
    congr 1
    congr 1
    exact TopCat.Presheaf.germ_res' _ _ _ _
  have lifted : (F.map (f.toHom.stalkMap x)).hom.Flat := by
    change ((ULift.ringEquiv (R := ↥(Y.presheaf.stalk x))).symm.toRingHom.comp
      ((f.toHom.stalkMap x).hom.comp
        (ULift.ringEquiv (R := ↥(Z.presheaf.stalk (f.toHom.base x)))).toRingHom)).Flat
    exact ((RingHom.Flat.of_bijective ULift.ringEquiv.bijective).comp hf).comp
      (RingHom.Flat.of_bijective ULift.ringEquiv.symm.bijective)
  exact Stacks.RingHom.Flat.of_bijective_comm_square
    (a := (stalkULiftIso Z (l.base ⟨x⟩)).hom.hom)
    (a' := (stalkULiftIso Y ⟨x⟩).hom.hom)
    (stalkULiftIso Z (l.base ⟨x⟩)).commRingCatIsoToRingEquiv.bijective
    (stalkULiftIso Y ⟨x⟩).commRingCatIsoToRingEquiv.bijective
    (congrArg (fun m => m.hom) square) lifted

/-- The universe lift of a flat morphism of schemes is flat. -/
theorem flat_schemeULiftMap {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] :
    Flat (schemeULiftMap f) := by
  apply Flat.of_stalkMap
  intro p
  change ULift.{u + 1} ↥X at p
  exact flat_stalk_lift f.toLRSHom p.down (Flat.stalkMap f p.down)

end HodgeAtoms.SchemeEtaleZariski
