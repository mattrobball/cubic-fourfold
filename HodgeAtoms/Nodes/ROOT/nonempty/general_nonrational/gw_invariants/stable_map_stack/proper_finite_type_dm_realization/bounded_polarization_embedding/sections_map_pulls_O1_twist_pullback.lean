module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.TwistingSheaf.Iso
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.api

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open ProjectiveBundles.projectiveBundle

namespace HodgeAtoms

/-- Pullback of O(1) along the base-change morphism of projective bundles. -/
@[blueprint "sections_map_pulls_O1_twist_pullback"]
theorem sectionsMapPullsO1_twist_pullback {X Y : Scheme.{u}} (c : X ⟶ Y)
    (F : QuasicoherentSheaf Y) :
    Nonempty
      ((Scheme.Modules.pullback (pullbackHom c F)).obj (twistingSheaf Y F.obj 1).obj ≅
        (twistingSheaf X ((QuasicoherentSheaf.pullback c).obj F).obj 1).obj) := by
  -- Factor `pullbackHom` through `relativeProjPullbackIso`.
  have hfactor : pullbackHom c F =
      (relativeProjPullbackIso c F).hom ≫
        GradedQuasicoherentAlgebra.relativeProjPullbackHom
          ((gradedSymmetricAlgebra Y).obj F) c := by
    have h := relativeProjPullbackIso_inv_pullbackHom c F
    exact (Iso.hom_inv_id_assoc (relativeProjPullbackIso c F) (pullbackHom c F)).symm.trans
      (congrArg (CategoryTheory.CategoryStruct.comp (relativeProjPullbackIso c F).hom) h)
  -- The last leg: pullback along `relativeProjPullbackIso.hom`.
  have leg3 : (Scheme.Modules.pullback (relativeProjPullbackIso c F).hom).obj
        (((GradedQuasicoherentAlgebra.pullback c).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjTwistingSheaf 1) ≅
      (((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback c).obj F)).obj
        |>.relativeProjTwistingSheaf 1) := by
    have hhom := relativeProjPullbackIso_hom c F
    rw [hhom]
    exact @CategoryTheory.asIso _ _ _ _ _
      (CommMon.isIso_relativeProjTwistingSheafMap_of_epi_one _ _ 1
        (isGeneratedInDegreeOne_gradedSymmetricAlgebra _))
  refine ⟨?_⟩
  rw [hfactor]
  exact ((Scheme.Modules.pullbackComp (relativeProjPullbackIso c F).hom
      (GradedQuasicoherentAlgebra.relativeProjPullbackHom
        ((gradedSymmetricAlgebra Y).obj F) c)).symm.app _)
    ≪≫ ((Scheme.Modules.pullback (relativeProjPullbackIso c F).hom).mapIso
      (@CategoryTheory.asIso _ _ _ _ _
        (GradedQuasicoherentAlgebra.isIso_relativeProjPullbackTwistingSheafHom _ _ _)))
    ≪≫ leg3

end HodgeAtoms
