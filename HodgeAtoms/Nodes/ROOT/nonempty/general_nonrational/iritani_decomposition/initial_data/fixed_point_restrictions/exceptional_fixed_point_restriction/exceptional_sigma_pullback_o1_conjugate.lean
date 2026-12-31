module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

/-- Auxiliary: the pullback of the tautological `𝒪(1)` along the conjugate of
TauCeti's `mapOfEpi` of an epimorphism `q` is the tautological `𝒪(1)` on the
target projective bundle. -/
@[blueprint "exceptional_sigma_pullback_o1_conjugate"]
theorem exceptionalSigmaPullbackO1Conjugate {Y : Scheme} (F G : QuasicoherentSheaf Y)
    (q : F.obj ⟶ G.obj) [Epi q] :
    Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (((Stack.projectiveBundleIsoRelativeProj G).hom ≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) ≫
          (Stack.projectiveBundleIsoRelativeProj F).inv)).obj
        (Stack.schemeTautologicalO1 F) ≅ Stack.schemeTautologicalO1 G) := by
  set TE : InvertibleSheaf
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle Y F.obj) :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf Y F.obj 1 with hTE
  set TD : InvertibleSheaf
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle Y G.obj) :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf Y G.obj 1 with hTD
  have stepC : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q)).obj TE ≅ TD :=
    ObjectProperty.isoMk _
      (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) TE) ≪≫
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpiTwistingSheafIso
          q 1)
  have stepB : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
      (Stack.projectiveBundleIsoRelativeProj F).inv).obj
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (Stack.projectiveBundleIsoRelativeProj F).hom).obj TE) ≅ TE :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp
      (Stack.projectiveBundleIsoRelativeProj F).inv
      (Stack.projectiveBundleIsoRelativeProj F).hom).app TE ≪≫
    eqToIso (congrArg (fun f =>
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj TE)
      (Stack.projectiveBundleIsoRelativeProj F).inv_hom_id) ≪≫
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId
      (((gradedSymmetricAlgebra Y).obj F).obj.relativeProj)).app TE
  exact ⟨(TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp
      ((Stack.projectiveBundleIsoRelativeProj G).hom ≫
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q)
      (Stack.projectiveBundleIsoRelativeProj F).inv).symm.app
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (Stack.projectiveBundleIsoRelativeProj F).hom).obj TE) ≪≫
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
      ((Stack.projectiveBundleIsoRelativeProj G).hom ≫
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q)).mapIso stepB ≪≫
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp
      (Stack.projectiveBundleIsoRelativeProj G).hom
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q)).symm.app TE ≪≫
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
      (Stack.projectiveBundleIsoRelativeProj G).hom).mapIso stepC⟩

end HodgeAtoms
