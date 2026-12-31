module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projective_quotient_comp
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.quotient_pullback_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

set_option profiler true in
/-- A projective-bundle quotient comparison composes with an epimorphism in the
relative-Proj presentation. -/
theorem relative_quotient_comp {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (F D' : QuasicoherentSheaf T')
    (b : projectiveBundle T' F.obj ⟶ projectiveBundle T D.obj)
    (hb : b ≫ projectiveBundle.projection T D.obj = projectiveBundle.projection T' F.obj ≫ g)
    (θ : (pullback g).obj D.obj ⟶ F.obj) (φ : F.obj ⟶ D'.obj) [Epi φ]
    (m : (pullback g).obj D.obj ⟶ D'.obj) (hm : θ ≫ φ = m)
    (tb : (pullback b).obj (projectiveBundle.twistingSheaf T D.obj 1).obj ⟶
      (projectiveBundle.twistingSheaf T' F.obj 1).obj)
    (hbase : (pullbackComp b (projectiveBundle.projection T D.obj)).inv.app D.obj ≫
        (pullback b).map (projectiveBundle.universalQuotient T D.obj) ≫ tb =
      (pullbackCongr hb).hom.app D.obj ≫
        (pullbackComp (projectiveBundle.projection T' F.obj) g).inv.app D.obj ≫
        (pullback (projectiveBundle.projection T' F.obj)).map θ ≫
        projectiveBundle.universalQuotient T' F.obj) :
    ∃ w : (projectiveBundle.mapOfEpi φ ≫ b) ≫
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase =
      ((gradedSymmetricAlgebra T').obj D').obj.relativeProjToBase ≫ g,
    ∃ ψ : (pullback (projectiveBundle.mapOfEpi φ ≫ b)).obj
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1) ⟶
        ((gradedSymmetricAlgebra T').obj D').obj.relativeProjTwistingSheaf 1,
      (pullbackComp (((gradedSymmetricAlgebra T').obj D').obj.relativeProjToBase) g).hom.app D.obj ≫
        (pullbackCongr w.symm).hom.app D.obj ≫
        (pullbackComp (projectiveBundle.mapOfEpi φ ≫ b)
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj ≫
        (pullback (projectiveBundle.mapOfEpi φ ≫ b)).map (relProjDegreeOneQuotient D) ≫ ψ =
      (pullback (((gradedSymmetricAlgebra T').obj D').obj.relativeProjToBase)).map m ≫
        relProjDegreeOneQuotient D' := by
  have hw : (projectiveBundle.mapOfEpi φ ≫ b) ≫
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase =
      ((gradedSymmetricAlgebra T').obj D').obj.relativeProjToBase ≫ g :=
    (congrArg ((projectiveBundle.mapOfEpi φ ≫ b) ≫ ·)
      (projectiveBundle.projection_def T D.obj).symm).trans
    ((Category.assoc _ _ _).trans
    ((congrArg (projectiveBundle.mapOfEpi φ ≫ ·) hb).trans
    ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) (projectiveBundle.mapOfEpi_projection φ)).trans
      (congrArg (· ≫ g) (projectiveBundle.projection_def T' D'.obj))))))
  have hproj := projective_quotient_comp g D F D' b hb θ φ m hm tb hbase
  refine ⟨hw, ?_⟩
  refine quotient_pullback_transport
    (L := ((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1)
    (LA := (projectiveBundle.twistingSheaf T D.obj 1).obj)
    (L₂ := ((gradedSymmetricAlgebra T').obj D').obj.relativeProjTwistingSheaf 1)
    (L₂A := (projectiveBundle.twistingSheaf T' D'.obj 1).obj)
    (projectiveBundle.mapOfEpi φ ≫ b) (projectiveBundle.mapOfEpi φ ≫ b) g (Eq.refl _)
    (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase)
    (projectiveBundle.projection T D.obj)
    (((gradedSymmetricAlgebra T').obj D').obj.relativeProjToBase)
    (projectiveBundle.projection T' D'.obj) ?_ ?_ hw m ?_ ?_
    (relProjDegreeOneQuotient D) (projectiveBundle.universalQuotient T D.obj) ?_
    (relProjDegreeOneQuotient D') (projectiveBundle.universalQuotient T' D'.obj) ?_ ?_
  · exact (projectiveBundle.projection_def T D.obj).symm
  · exact (projectiveBundle.projection_def T' D'.obj).symm
  · exact (projectiveBundle.twistingSheaf_obj T D.obj 1).symm
  · exact (projectiveBundle.twistingSheaf_obj T' D'.obj 1).symm
  · exact heq_of_eq (relProjDegreeOneQuotient_def D)
  · exact heq_of_eq (relProjDegreeOneQuotient_def D')
  · exact hproj

end HodgeAtoms.Stack
