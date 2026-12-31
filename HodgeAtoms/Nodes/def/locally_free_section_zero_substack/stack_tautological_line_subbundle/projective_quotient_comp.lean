module

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.quotient_pullback_comp
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

set_option profiler true in
/-- The quotient comparisons for a base change and a subsequent epimorphism compose. -/
theorem projective_quotient_comp {T' T : Scheme.{u}} (g : T' ⟶ T)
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
    ∃ w : (projectiveBundle.mapOfEpi φ ≫ b) ≫ projectiveBundle.projection T D.obj =
        projectiveBundle.projection T' D'.obj ≫ g,
    ∃ ψ : (pullback (projectiveBundle.mapOfEpi φ ≫ b)).obj
        (projectiveBundle.twistingSheaf T D.obj 1).obj ⟶
        (projectiveBundle.twistingSheaf T' D'.obj 1).obj,
      (pullbackComp (projectiveBundle.projection T' D'.obj) g).hom.app D.obj ≫
        (pullbackCongr w.symm).hom.app D.obj ≫
        (pullbackComp (projectiveBundle.mapOfEpi φ ≫ b)
          (projectiveBundle.projection T D.obj)).inv.app D.obj ≫
        (pullback (projectiveBundle.mapOfEpi φ ≫ b)).map
          (projectiveBundle.universalQuotient T D.obj) ≫ ψ =
      (pullback (projectiveBundle.projection T' D'.obj)).map m ≫
        projectiveBundle.universalQuotient T' D'.obj := by
  have hw : (projectiveBundle.mapOfEpi φ ≫ b) ≫ projectiveBundle.projection T D.obj =
      projectiveBundle.projection T' D'.obj ≫ g := by
    rw [Category.assoc, hb, ← Category.assoc, projectiveBundle.mapOfEpi_projection]
  refine ⟨hw, (pullbackComp (projectiveBundle.mapOfEpi φ) b).inv.app
      (projectiveBundle.twistingSheaf T D.obj 1).obj ≫
    (pullback (projectiveBundle.mapOfEpi φ)).map tb ≫
      projectiveBundle.mapOfEpiTwistingSheafHom φ 1, ?_⟩
  exact quotient_pullback_comp (projectiveBundle.mapOfEpi φ) b
    (projectiveBundle.projection T D.obj) (projectiveBundle.projection T' F.obj)
    (projectiveBundle.projection T' D'.obj) g hb (projectiveBundle.mapOfEpi_projection φ) hw.symm
    θ φ m hm (projectiveBundle.universalQuotient T D.obj)
    (projectiveBundle.universalQuotient T' F.obj) (projectiveBundle.universalQuotient T' D'.obj)
    tb (projectiveBundle.mapOfEpiTwistingSheafHom φ 1) hbase
    (projectiveBundle.mapOfEpi_pullback_universalQuotient φ)

end HodgeAtoms.Stack
