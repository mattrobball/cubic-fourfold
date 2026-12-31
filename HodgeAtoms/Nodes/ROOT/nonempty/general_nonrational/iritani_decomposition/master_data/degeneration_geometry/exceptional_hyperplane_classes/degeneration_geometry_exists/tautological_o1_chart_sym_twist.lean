module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleChartToRelProj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_sym_twist_isIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_sym_twist_section
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Along `p = HodgeAtoms.Stack.projectiveBundleChartToRelProj D U`, the affine
projective-bundle chart comparison induced by the inverse of the canonical affine graded
symmetric-algebra sections equivalence, the pullback of the chart twist is identified with the
symmetric-algebra twist, sending each degree-one direct-sum section to the corresponding
symmetric-algebra generator. -/
@[blueprint "tautological_o1_chart_sym_twist"]
theorem tautologicalO1_chart_sym_twist {T : Scheme.{u}} (D : QuasicoherentSheaf T)
    (U : T.affineOpens) :
    let A := (gradedSymmetricAlgebra T).obj D
    let F : T.Modules := D.obj
    let p := HodgeAtoms.Stack.projectiveBundleChartToRelProj D U
    ∃ i : (Scheme.Modules.pullback p).obj
          (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.1) 1) ≅
        Proj.twistingSheaf (SymmetricAlgebra.grading Γ(T, U.1) Γ(F, U.1)) 1,
      ∀ a : Γ(A.obj.X 1, U.1),
        i.hom.app ⊤ (p.pullbackSectionsLE
          (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.1) 1) ⊤ ⊤
          (by rw [Scheme.Hom.preimage_top])
          (Proj.toTwistingSheaf (A.obj.gradedSectionsGrading U.1) (j := 1) rfl ⊤
            ⟨DirectSum.of _ 1 a, CategoryTheory.CommMon.of_mem_gradedSectionsGrading A.obj 1 a⟩)) =
        Proj.toTwistingSheaf (SymmetricAlgebra.grading Γ(T, U.1) Γ(F, U.1))
          (j := 1) rfl ⊤
          ⟨SymmetricAlgebra.ι Γ(T, U.1) Γ(F, U.1)
              ((gradedSymmetricAlgebraXOneIso D).hom.app U.1 a), by
                simp [SymmetricAlgebra.grading]⟩ := by
  let A := (gradedSymmetricAlgebra T).obj D
  let f := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv D U.1 U.2
  let hf := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D U.1 U.2
  let p := HodgeAtoms.Stack.projectiveBundleChartToRelProj D U
  have hIso : IsIso (Proj.pullbackTwistingSheafMap f hf (1 : ℤ)) :=
    tautologicalO1_chart_sym_twist_isIso D U 1
  refine ⟨@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap f hf (1 : ℤ)) hIso, ?_⟩
  intro a
  let O1 := Proj.twistingSheaf (A.obj.gradedSectionsGrading U.1) 1
  let r : A.obj.gradedSectionsGrading U.1 1 :=
    ⟨DirectSum.of _ 1 a, CategoryTheory.CommMon.of_mem_gradedSectionsGrading A.obj 1 a⟩
  let s := Proj.toTwistingSheaf (A.obj.gradedSectionsGrading U.1) (j := 1) rfl ⊤ r
  have hLE :
      p.pullbackSectionsLE O1 ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) s =
        (Proj.map f hf).pullbackSections O1 ⊤ s := by
    change p.pullbackSectionsLE O1 ⊤ ⊤ _ s = p.pullbackSections O1 ⊤ s
    convert Scheme.Hom.pullbackSectionsLE_top (g := p) (M := O1) s
  -- Goal uses LE; section lemma uses pullbackSections along Proj.map (= p).
  refine (congrArg ((asIso (Proj.pullbackTwistingSheafMap f hf (1 : ℤ))).hom.app ⊤) hLE).trans ?_
  -- asIso.hom is the pullback comparison; opens p ⁻¹ᵁ ⊤ and ⊤ agree by rfl.
  exact tautologicalO1_chart_sym_twist_section D U a

end HodgeAtoms
