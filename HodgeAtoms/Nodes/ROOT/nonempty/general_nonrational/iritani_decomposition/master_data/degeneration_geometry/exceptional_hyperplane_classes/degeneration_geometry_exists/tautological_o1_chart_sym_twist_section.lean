module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleChartToRelProj
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Identify `HomInv (DirectSum.of 1 a)` with the Hironaka generator on the degree-one iso. -/
@[blueprint "tautological_o1_chart_sym_twist_homInv_of"]
theorem tautologicalO1_chart_sym_twist_homInv_of
    {T : Scheme.{u}} (D : QuasicoherentSheaf T) (U : T.affineOpens)
    (a : Γ(((gradedSymmetricAlgebra T).obj D).obj.X 1, U.1)) :
    HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv D U.1 U.2
        (DirectSum.of (fun n => Γ(((gradedSymmetricAlgebra T).obj D).obj.X n, U.1)) 1 a) =
      SymmetricAlgebra.ι Γ(T, U.1) ((Scheme.Modules.sectionsFunctor U.1).obj (D.obj : T.Modules))
        ((gradedSymmetricAlgebraXOneIso D).hom.app U.1 a) := by
  change (gradedSymmetricAlgebraSectionsEquiv D U.2).symm (DirectSum.of _ 1 a) = _
  have ha' :
      (gradedSymmetricAlgebraXOneIso D).inv.app U.1
          ((gradedSymmetricAlgebraXOneIso D).hom.app U.1 a) = a := by
    have hid := congrArg (Scheme.Modules.Hom.app · U.1)
      (gradedSymmetricAlgebraXOneIso D).hom_inv_id
    have happ := DFunLike.congr_fun (congrArg ConcreteCategory.hom hid) a
    rw [← ConcreteCategory.comp_apply]
    have hkey :
        Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso D).hom U.1 ≫
            Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso D).inv U.1 =
          Scheme.Modules.Hom.app
            ((gradedSymmetricAlgebraXOneIso D).hom ≫
              (gradedSymmetricAlgebraXOneIso D).inv) U.1 :=
      (Scheme.Modules.Hom.comp_app
        (gradedSymmetricAlgebraXOneIso D).hom
        (gradedSymmetricAlgebraXOneIso D).inv).symm
    rw [hkey]
    simpa [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using happ
  rw (occs := [1]) [← ha']
  exact HodgeAtoms.Stack.gradedSymmetricAlgebraSectionsEquiv_symm_of_one D U
    ((gradedSymmetricAlgebraXOneIso D).hom.app U.1 a)

/-- Along the chart comparison `Proj.map HomInv`, the pullback of a degree-one twisting
section is the twisting section of the corresponding Hironaka generator. -/
@[blueprint "tautological_o1_chart_sym_twist_section"]
theorem tautologicalO1_chart_sym_twist_section
    {T : Scheme.{u}} (D : QuasicoherentSheaf T) (U : T.affineOpens)
    (a : Γ(((gradedSymmetricAlgebra T).obj D).obj.X 1, U.1)) :
    let A := (gradedSymmetricAlgebra T).obj D
    let F : T.Modules := D.obj
    let f := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv D U.1 U.2
    let hf := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D U.1 U.2
    let r : A.obj.gradedSectionsGrading U.1 1 :=
      ⟨DirectSum.of _ 1 a, CategoryTheory.CommMon.of_mem_gradedSectionsGrading A.obj 1 a⟩
    let s := Proj.toTwistingSheaf (A.obj.gradedSectionsGrading U.1) (j := 1) rfl ⊤ r
    (Proj.pullbackTwistingSheafMap f hf (1 : ℤ)).app ((Proj.map f hf) ⁻¹ᵁ ⊤)
        ((Proj.map f hf).pullbackSections
          (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.1) 1) ⊤ s) =
      Proj.toTwistingSheaf (SymmetricAlgebra.grading Γ(T, U.1) Γ(F, U.1))
        (j := 1) rfl ⊤
        ⟨SymmetricAlgebra.ι Γ(T, U.1) Γ(F, U.1)
          ((gradedSymmetricAlgebraXOneIso D).hom.app U.1 a), by
            simp [SymmetricAlgebra.grading]⟩ := by
  let A := (gradedSymmetricAlgebra T).obj D
  let F : T.Modules := D.obj
  let f := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv D U.1 U.2
  let hf := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D U.1 U.2
  let r : A.obj.gradedSectionsGrading U.1 1 :=
    ⟨DirectSum.of _ 1 a, CategoryTheory.CommMon.of_mem_gradedSectionsGrading A.obj 1 a⟩
  let s := Proj.toTwistingSheaf (A.obj.gradedSectionsGrading U.1) (j := 1) rfl ⊤ r
  have hcmp :=
    Proj.pullbackTwistingSheafMap_app_pullbackSections f hf (1 : ℤ) ⊤ s
  refine hcmp.trans ?_
  have h0 :=
    Proj.comap_toTwistingSheaf (n := 1) f hf (U := ⊤) (V := ⊤) Set.Subset.rfl (j := 1) rfl r
  -- s unfolds to toTwistingSheaf r
  change Proj.twistingSheaf.comap f hf _ (Proj.toTwistingSheaf _ _ ⊤ r) = _
  refine Eq.trans h0 ?_
  have hι := tautologicalO1_chart_sym_twist_homInv_of D U a
  congr 1
  exact Subtype.ext (by
    change (f : _ →+* _)
        (DirectSum.of (fun n => Γ(A.obj.X n, U.1)) 1 a) =
      SymmetricAlgebra.ι Γ(T, U.1) ((Scheme.Modules.sectionsFunctor U.1).obj (D.obj : T.Modules))
        ((gradedSymmetricAlgebraXOneIso D).hom.app U.1 a)
    exact hι)

end HodgeAtoms
