module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The native Zariski module as a sheaf on the lifted site, with underlying
presheaf the native presheaf lift. -/
@[blueprint "native_zariski_sheaf_lift"]
noncomputable def nativeZariskiSheafLift (X : Scheme.{u}) :
    X.Modules ⥤ SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1) where
  obj M := ⟨(nativeZariskiPresheafLift X).obj M, by
    have h0 : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
        M.val.presheaf := M.isSheaf
    have h1 : CategoryTheory.Presheaf.IsSheaf
        (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X))
        ((AsSmall.equiv).inverse.op ⋙ M.val.presheaf) :=
      CategoryTheory.Functor.op_comp_isSheaf_of_isSheaf _ _ _ _ h0
    have h2 : CategoryTheory.Presheaf.IsSheaf
        (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X))
        (((AsSmall.equiv).inverse.op ⋙ M.val.presheaf) ⋙
          AddCommGrpCat.uliftFunctor) :=
      CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf _ _ _ h1
    exact h2⟩
  map {M N} h := ⟨(nativeZariskiPresheafLift X).map h⟩
  map_id M := by
    apply SheafOfModules.hom_ext
    simp
  map_comp {M N P} h k := by
    apply SheafOfModules.hom_ext
    simp

end HodgeAtoms.SchemeEtaleZariski
