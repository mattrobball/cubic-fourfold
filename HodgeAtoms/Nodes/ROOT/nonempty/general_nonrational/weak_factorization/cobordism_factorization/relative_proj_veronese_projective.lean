module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.AlgebraicGeometry.RelativeProj.Veronese
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- If some positive Veronese subalgebra of a graded quasi-coherent algebra is
generated in degree one and its degree-one piece is of finite type, then the
relative Proj structure morphism is Grothendieck-projective. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_proj_veronese_projective"]
theorem isGrothendieckProjective_relativeProjToBase_of_veronese_isGeneratedInDegreeOne
    {Y : Scheme} {B : CommMon (GradedObject ℕ Y.Modules)} [∀ n, (B.X n).IsQuasicoherent]
    {d : ℕ} (hd : 0 < d) (hgen : (B.veronese d).IsGeneratedInDegreeOne)
    [SheafOfModules.IsFiniteType ((B.veronese d).X 1)] :
    IsGrothendieckProjective B.relativeProjToBase := by
  haveI : NeZero d := ⟨by omega⟩
  have hproj := (B.veronese d).isProjective_relativeProjToBase_of_isGeneratedInDegreeOne hgen
  obtain ⟨F, hfin, i, hclosed, hi⟩ := hproj.exists_isClosedImmersion
  have hc_einv : IsClosedImmersion (Stack.projectiveBundleIsoRelativeProj F).inv :=
    IsClosedImmersion.instOfIsIsoScheme _
  have hc_ie : IsClosedImmersion (i ≫ (Stack.projectiveBundleIsoRelativeProj F).inv) :=
    @IsClosedImmersion.comp _ _ _ _ _ hclosed hc_einv
  have hc_vinv : IsClosedImmersion (B.relativeProjVeroneseIso d).inv :=
    IsClosedImmersion.instOfIsIsoScheme _
  have hc_j : IsClosedImmersion ((B.relativeProjVeroneseIso d).inv ≫
      (i ≫ (Stack.projectiveBundleIsoRelativeProj F).inv)) :=
    @IsClosedImmersion.comp _ _ _ _ _ hc_vinv hc_ie
  have hπ : (Stack.projectiveBundleIsoRelativeProj F).inv ≫
        Scheme.Modules.projectiveBundleπ F.obj =
      TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection Y F.obj :=
    (congrArg (fun g => (Stack.projectiveBundleIsoRelativeProj F).inv ≫ g)
      (Stack.projectiveBundleIsoRelativeProj_toBase F).symm).trans
      (((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Iso.inv_hom_id _)).trans (Category.id_comp _))).trans
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection_def Y F.obj).symm)
  refine ⟨F.obj, F.property, hfin,
    (B.relativeProjVeroneseIso d).inv ≫ (i ≫ (Stack.projectiveBundleIsoRelativeProj F).inv),
    hc_j, ?_⟩
  calc ((B.relativeProjVeroneseIso d).inv ≫
        (i ≫ (Stack.projectiveBundleIsoRelativeProj F).inv)) ≫
        Scheme.Modules.projectiveBundleπ F.obj
      = (B.relativeProjVeroneseIso d).inv ≫ (i ≫
          ((Stack.projectiveBundleIsoRelativeProj F).inv ≫
            Scheme.Modules.projectiveBundleπ F.obj)) :=
        (Category.assoc _ _ _).trans
          (congrArg (fun g => (B.relativeProjVeroneseIso d).inv ≫ g) (Category.assoc _ _ _))
    _ = (B.relativeProjVeroneseIso d).inv ≫
          (i ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection Y F.obj) :=
        congrArg (fun g => (B.relativeProjVeroneseIso d).inv ≫ (i ≫ g)) hπ
    _ = (B.relativeProjVeroneseIso d).inv ≫ (B.veronese d).relativeProjToBase :=
        congrArg (fun g => (B.relativeProjVeroneseIso d).inv ≫ g) hi
    _ = B.relativeProjToBase := CommMon.relativeProjVeroneseIso_inv_relativeProjToBase B d

end HodgeAtoms
