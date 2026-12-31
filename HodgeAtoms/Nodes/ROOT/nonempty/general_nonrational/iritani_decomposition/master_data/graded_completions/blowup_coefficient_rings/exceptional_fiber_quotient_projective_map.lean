module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- An epimorphism `q : E ⟶ D` of quasi-coherent sheaves on a scheme `T` induces a closed
immersion of projective bundles `P(D) ⟶ P(E)` lying over the identity of `T` and pulling the
tautological line bundle `𝒪(1)` on `P(E)` back to that on `P(D)`. The map is TauCeti's
`projectiveBundle.mapOfEpi`, conjugated by the canonical isomorphism of Hironaka's projective
bundle with the relative `Proj` of the graded symmetric algebra. -/
@[blueprint "exceptional_fiber_quotient_projective_map"]
theorem exceptionalFiberQuotientProjectiveMap {T : Scheme.{u}} (E D : QuasicoherentSheaf T)
    (q : E.obj ⟶ D.obj) [Epi q] :
    ∃ a2 : Scheme.Modules.projectiveBundle (D.obj : T.Modules) ⟶
        Scheme.Modules.projectiveBundle (E.obj : T.Modules),
      IsClosedImmersion a2 ∧
      a2 ≫ Scheme.Modules.projectiveBundleπ (E.obj : T.Modules) =
        Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ∧
      Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback a2).obj
          (HodgeAtoms.Stack.schemeTautologicalO1 E) ≅
        HodgeAtoms.Stack.schemeTautologicalO1 D) := by
  have hciDhom : IsClosedImmersion (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom :=
    inferInstance
  have hciEinv : IsClosedImmersion (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv :=
    inferInstance
  have hcim : IsClosedImmersion
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isClosedImmersion_mapOfEpi q
  have hci1 : IsClosedImmersion ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
      TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) :=
    @IsClosedImmersion.comp _ _ _ _ _ hciDhom hcim
  have hci2 : IsClosedImmersion (((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
      TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) ≫
      (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv) :=
    @IsClosedImmersion.comp _ _ _ _ _ hci1 hciEinv
  refine ⟨((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) ≫
    (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv, hci2, ?_, ⟨?_⟩⟩
  · -- Over the base, in term mode only: rewrite matching fails at implicit transparency here,
    -- since the middle schemes of the conjugate agree with the TauCeti ones only definitionally.
    have hE : (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv ≫
        Scheme.Modules.projectiveBundleπ (E.obj : T.Modules) =
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T E.obj :=
      (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv_comp_eq.mpr
        (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase E).symm
    calc (((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) ≫
          (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv) ≫
        Scheme.Modules.projectiveBundleπ (E.obj : T.Modules)
        = ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) ≫
          ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv ≫
            Scheme.Modules.projectiveBundleπ (E.obj : T.Modules)) :=
        Category.assoc _ _ _
      _ = ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) ≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection
            T E.obj :=
        congrArg (fun x => ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) ≫ x) hE
      _ = (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q ≫
            TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection
              T E.obj) :=
        Category.assoc _ _ _
      _ = (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection
            T D.obj :=
        congrArg (fun x => (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫ x)
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi_projection q)
      _ = Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) :=
        HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase D
  · -- The tautological pullback: `pullbackComp` cancellations along the two conjugating
    -- isomorphisms, with `mapOfEpiTwistingSheafIso q 1` in the middle.
    set TE : InvertibleSheaf
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle T E.obj) :=
      TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf T E.obj 1 with hTE
    set TD : InvertibleSheaf
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle T D.obj) :=
      TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf T D.obj 1 with hTD
    have stepC : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q)).obj TE ≅ TD :=
      ObjectProperty.isoMk _
        (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
            (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q) TE) ≪≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpiTwistingSheafIso
            q 1)
    have stepB : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).hom).obj TE) ≅ TE :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp
        (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv
        (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).hom).app TE ≪≫
      eqToIso (congrArg (fun f =>
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj TE)
        (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv_hom_id) ≪≫
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId
        (((gradedSymmetricAlgebra T).obj E).obj.relativeProj)).app TE
    exact (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp
        ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q)
        (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).inv).symm.app
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj E).hom).obj TE) ≪≫
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom ≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q)).mapIso stepB ≪≫
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp
        (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi q)).symm.app TE ≪≫
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D).hom).mapIso stepC

end HodgeAtoms.BlowupCoefficientRings
