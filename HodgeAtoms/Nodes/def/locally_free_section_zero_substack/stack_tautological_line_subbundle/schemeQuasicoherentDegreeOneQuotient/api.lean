module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.gradedSymmetricAlgebra_isGeneratedInDegreeOne
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {T : Scheme.{u}}

/-- Pullback of modules along a morphism of schemes preserves epimorphisms, being a left
adjoint. -/
theorem schemeModulesPullback_map_epi {X Y : Scheme.{u}} (f : X ⟶ Y) {M N : Y.Modules}
    (φ : M ⟶ N) [Epi φ] : Epi ((Scheme.Modules.pullback f).map φ) := by
  haveI := Functor.preservesEpimorphisms_of_adjunction
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  infer_instance

/-- The composite defining the canonical degree-one quotient on the scheme projective bundle
is an epimorphism if the degree-one quotient on the relative Proj is: the factors are
isomorphisms, the pullback of the relative quotient, and an identification isomorphism. -/
theorem schemeQuasicoherentDegreeOneQuotient_epi_comp (D : QuasicoherentSheaf T)
    [Epi (relProjDegreeOneQuotient D)] :
    Epi ((Scheme.Modules.pullbackCongr
          (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj D).hom
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj ≫
        (Scheme.Modules.pullback (projectiveBundleIsoRelativeProj D).hom).map
          (relProjDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj (projectiveBundleIsoRelativeProj D).hom
          ⟨((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1,
            ((gradedSymmetricAlgebra T).obj D).obj.isInvertible_relativeProjTwistingSheaf
              (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩).symm) := by
  refine epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ ?_))
  · haveI : IsIso ((Scheme.Modules.pullbackCongr
        (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj) :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackCongr
        (projectiveBundleIsoRelativeProj_toBase D).symm).app D.obj).hom))
    infer_instance
  · haveI : IsIso ((Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj D).hom
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj) :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackComp
        (projectiveBundleIsoRelativeProj D).hom
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).app D.obj).inv))
    infer_instance
  · exact schemeModulesPullback_map_epi _ _
  · infer_instance

/-- First auxiliary step: unfolding the quotient definition. -/
private theorem schemeQuasicoherentDegreeOneQuotient_app_pullbackSections_aux1a
    (D : QuasicoherentSheaf T) (U : T.Opens) (m : Γ(D.obj, U)) :
    (schemeQuasicoherentDegreeOneQuotient D).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) ((Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)).pullbackSections D.obj U m) =
      ((Scheme.Modules.pullbackCongr
          (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj D).hom
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj ≫
        (Scheme.Modules.pullback (projectiveBundleIsoRelativeProj D).hom).map
          (relProjDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj (projectiveBundleIsoRelativeProj D).hom
          ⟨((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1,
            ((gradedSymmetricAlgebra T).obj D).obj.isInvertible_relativeProjTwistingSheaf
              (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩).symm).app
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U)
        ((Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)).pullbackSections D.obj U m) := by
  exact congrArg (fun φ => φ.app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) ((Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)).pullbackSections D.obj U m)) (schemeQuasicoherentDegreeOneQuotient_eq D)

/-- Second auxiliary step: splitting the composite application. -/
private theorem schemeQuasicoherentDegreeOneQuotient_app_pullbackSections_aux1b2
    (D : QuasicoherentSheaf T) (U : T.Opens) (m : Γ(D.obj, U)) :
    ((let A := ((gradedSymmetricAlgebra T).obj D); let e := (projectiveBundleIsoRelativeProj D); have he := projectiveBundleIsoRelativeProj_toBase D; let O1rel : InvertibleSheaf A.obj.relativeProj := ⟨A.obj.relativeProjTwistingSheaf 1, A.obj.isInvertible_relativeProjTwistingSheaf (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩; ((Scheme.Modules.pullbackCongr he.symm).hom.app D.obj ≫ (Scheme.Modules.pullbackComp e.hom A.obj.relativeProjToBase).inv.app D.obj ≫ (Scheme.Modules.pullback e.hom).map (relProjDegreeOneQuotient D) ≫ eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj e.hom O1rel).symm))).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) ((Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)).pullbackSections D.obj U m) =
      (let A := ((gradedSymmetricAlgebra T).obj D); let e := (projectiveBundleIsoRelativeProj D); have he := projectiveBundleIsoRelativeProj_toBase D; let O1rel : InvertibleSheaf A.obj.relativeProj := ⟨A.obj.relativeProjTwistingSheaf 1, A.obj.isInvertible_relativeProjTwistingSheaf (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩; (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj e.hom O1rel).symm).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) (((Scheme.Modules.pullback e.hom).map (relProjDegreeOneQuotient D)).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) (((Scheme.Modules.pullbackComp e.hom A.obj.relativeProjToBase).inv.app D.obj).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) (((Scheme.Modules.pullbackCongr he.symm).hom.app D.obj).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) ((Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)).pullbackSections D.obj U m))))) := by
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]

/-- Second auxiliary step: transporting the pulled-back section through the three
pullback comparisons. -/
private theorem schemeQuasicoherentDegreeOneQuotient_app_pullbackSections_aux2
    (D : QuasicoherentSheaf T) (U : T.Opens) (m : Γ(D.obj, U)) :
    (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj (projectiveBundleIsoRelativeProj D).hom ⟨((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1, ((gradedSymmetricAlgebra T).obj D).obj.isInvertible_relativeProjTwistingSheaf (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩).symm).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) ((((Scheme.Modules.pullback (projectiveBundleIsoRelativeProj D).hom).map (relProjDegreeOneQuotient D))).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) ((((Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj D).hom ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj)).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) ((((Scheme.Modules.pullbackCongr (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj)).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) ((Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)).pullbackSections D.obj U m)))) =
      (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj (projectiveBundleIsoRelativeProj D).hom ⟨((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1, ((gradedSymmetricAlgebra T).obj D).obj.isInvertible_relativeProjTwistingSheaf (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩).symm).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) ((projectiveBundleIsoRelativeProj D).hom.pullbackSectionsLE (((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1) (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U) (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U) (projectiveBundleIsoRelativeProj_toBase D)).symm) ((((gradedSymmetricAlgebra T).obj D).obj.relativeProjToTwistingSheaf Nat.cast_one).app U ((gradedSymmetricAlgebraXOneIso D).inv.app U m))) := by
  haveI := D.property
  have h1 : ((Scheme.Modules.pullbackCongr
        (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj).app
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U)
        ((Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)).pullbackSections D.obj U m) =
      ((projectiveBundleIsoRelativeProj D).hom ≫
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).pullbackSectionsLE D.obj U
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U)
          (projectiveBundleIsoRelativeProj_toBase D)).symm) m := by
    erw [← Scheme.Hom.pullbackSectionsLE_self]
    exact Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _
      (projectiveBundleIsoRelativeProj_toBase D).symm m
  have h2 : ((Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj D).hom
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj).app
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U)
        (((projectiveBundleIsoRelativeProj D).hom ≫
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).pullbackSectionsLE D.obj U
          (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U)
          (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U)
            (projectiveBundleIsoRelativeProj_toBase D)).symm) m) =
      (projectiveBundleIsoRelativeProj D).hom.pullbackSectionsLE
        ((Scheme.Modules.pullback
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).obj D.obj)
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U)
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U)
          (projectiveBundleIsoRelativeProj_toBase D)).symm)
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase.pullbackSectionsLE D.obj U
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U) le_rfl m) :=
    Scheme.Hom.pullbackSectionsLE_comp _ _ _ _ _ le_rfl
      (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U)
        (projectiveBundleIsoRelativeProj_toBase D)).symm) m
  have h3 : ((Scheme.Modules.pullback (projectiveBundleIsoRelativeProj D).hom).map
        (relProjDegreeOneQuotient D)).app
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U)
        ((projectiveBundleIsoRelativeProj D).hom.pullbackSectionsLE
          ((Scheme.Modules.pullback
            ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).obj D.obj)
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U)
          (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U)
          (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U)
            (projectiveBundleIsoRelativeProj_toBase D)).symm)
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase.pullbackSectionsLE D.obj U
            (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U) le_rfl m)) =
      (projectiveBundleIsoRelativeProj D).hom.pullbackSectionsLE
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1)
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U)
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U)
          (projectiveBundleIsoRelativeProj_toBase D)).symm)
        ((relProjDegreeOneQuotient D).app
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U)
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase.pullbackSectionsLE D.obj U
            (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U) le_rfl m)) :=
    Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _
  have h3b : (relProjDegreeOneQuotient D).app
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U)
        (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase.pullbackSectionsLE D.obj U
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U) le_rfl m) =
      (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToTwistingSheaf
        Nat.cast_one).app U
        ((gradedSymmetricAlgebraXOneIso D).inv.app U m) := by
    erw [Scheme.Hom.pullbackSectionsLE_self, relProjDegreeOneQuotient_def]
    exact TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient_app_pullbackSections T D.obj U m
  exact congrArg (fun s => (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj (projectiveBundleIsoRelativeProj D).hom ⟨((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1, ((gradedSymmetricAlgebra T).obj D).obj.isInvertible_relativeProjTwistingSheaf (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩).symm).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) s)
    (((congrArg (fun s => (((Scheme.Modules.pullback (projectiveBundleIsoRelativeProj D).hom).map (relProjDegreeOneQuotient D))).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) ((((Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj D).hom ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj)).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) s)) h1).trans
      ((congrArg (fun s => (((Scheme.Modules.pullback (projectiveBundleIsoRelativeProj D).hom).map (relProjDegreeOneQuotient D))).app (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) s) h2).trans
        (h3.trans (congrArg (fun t => (projectiveBundleIsoRelativeProj D).hom.pullbackSectionsLE (((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1) (((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase ⁻¹ᵁ U) (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) ⁻¹ᵁ U) (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U) (projectiveBundleIsoRelativeProj_toBase D)).symm) t) h3b)))))


/-- The comparison of the two twisting lines intertwines their degree-one quotients. -/
@[blueprint "HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient_comparison"]
theorem schemeQuasicoherentDegreeOneQuotient_comparison {T : Scheme.{u}}
    (D : QuasicoherentSheaf T) :
    let A := (gradedSymmetricAlgebra T).obj D
    let a := (projectiveBundleIsoRelativeProj D).hom
    ∃ i : (schemeTautologicalO1 D).obj ≅
        (Scheme.Modules.pullback a).obj (A.obj.relativeProjTwistingSheaf 1),
      schemeQuasicoherentDegreeOneQuotient D =
        (Scheme.Modules.pullbackCongr (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp a A.obj.relativeProjToBase).inv.app D.obj ≫
        (Scheme.Modules.pullback a).map (relProjDegreeOneQuotient D) ≫ i.inv := by
  let A := (gradedSymmetricAlgebra T).obj D
  let e := projectiveBundleIsoRelativeProj D
  let O1rel : InvertibleSheaf A.obj.relativeProj :=
    ⟨A.obj.relativeProjTwistingSheaf 1,
      A.obj.isInvertible_relativeProjTwistingSheaf
        (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩
  let p := InvertibleSheaf.pullback_obj_obj e.hom O1rel
  have hcat : ∀ {C : Type (u + 1)} [Category C] {X Y Z W W' : C}
      (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (p : W' = W) (q : X ⟶ W'),
      q = f ≫ g ≫ h ≫ eqToHom p.symm →
      ∃ i : W' ≅ W, q = f ≫ g ≫ h ≫ i.inv := by
    intro C inst X Y Z W W' f g h p q hq
    exact ⟨eqToIso p, by simpa only [eqToIso.inv] using hq⟩
  exact hcat _ _ _ p _ (schemeQuasicoherentDegreeOneQuotient_eq D)

end HodgeAtoms.Stack
