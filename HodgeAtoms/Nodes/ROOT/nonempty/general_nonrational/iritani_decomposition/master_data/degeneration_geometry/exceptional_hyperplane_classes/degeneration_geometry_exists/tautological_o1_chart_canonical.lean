module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_universal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_relProj_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_sym_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_pullback_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_section_square

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Stack

universe u

/-- The transported canonical degree-one quotient on `Y` has a single chart isomorphism over
every affine base chart identifying its pullback with the symmetric-algebra twisting sheaf and
sending all pulled-back sections of `D` to the corresponding symmetric-algebra generators. -/
@[blueprint "tautological_o1_chart_canonical"]
theorem tautologicalO1_chart_canonical
    {T Y : Scheme.{u}} (D : QuasicoherentSheaf T)
    (πY : Y ⟶ T)
    (e : Y ≅ @Scheme.Modules.projectiveBundle T D.obj D.property)
    (he : e.hom ≫ @Scheme.Modules.projectiveBundleπ T D.obj D.property = πY)
    (U : T.affineOpens)
    (h : ⊤ ≤ (colimit.ι (projectiveBundleGluingData (D.obj : T.Modules)).functor U ≫ e.inv) ⁻¹ᵁ
      (πY ⁻¹ᵁ U.1)) :
    let F : T.Modules := D.obj
    let πP := @Scheme.Modules.projectiveBundleπ T D.obj D.property
    let O1 := schemeTautologicalO1 D
    let qCan : (Scheme.Modules.pullback πY).obj D.obj ⟶
        ((InvertibleSheaf.pullback e.hom).obj O1).obj :=
      (Scheme.Modules.pullbackCongr he).inv.app D.obj ≫
        (Scheme.Modules.pullbackComp e.hom πP).inv.app D.obj ≫
        (Scheme.Modules.pullback e.hom).map (schemeQuasicoherentDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj e.hom O1).symm
    let f := colimit.ι (projectiveBundleGluingData F).functor U ≫ e.inv
    ∃ cU : (Scheme.Modules.pullback f).obj
          ((InvertibleSheaf.pullback e.hom).obj O1).obj ≅
        Proj.twistingSheaf (SymmetricAlgebra.grading Γ(T, U.1) Γ(F, U.1)) 1,
      ∀ m : Γ(F, U.1),
        cU.hom.app ⊤ (((Scheme.Modules.pullback f).map qCan).app ⊤
          (f.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj D.obj) (πY ⁻¹ᵁ U.1) ⊤ h
            (πY.pullbackSections F U.1 m))) =
        Proj.toTwistingSheaf (SymmetricAlgebra.grading Γ(T, U.1) Γ(F, U.1))
          (j := 1) rfl ⊤
          ⟨SymmetricAlgebra.ι Γ(T, U.1) Γ(F, U.1) m, by
            simp [SymmetricAlgebra.grading]⟩ := by
  intro F πP O1 qCan f
  set A := ((gradedSymmetricAlgebra T).obj D).obj with hAdef
  set a := projectiveBundleIsoRelativeProj D with hadef
  set ιP := colimit.ι (projectiveBundleGluingData (D.obj : T.Modules)).functor U with hιPdef
  have hQC : ∀ n, (A.X n).IsQuasicoherent :=
    fun n => (TauCeti.AlgebraicGeometry.isGradedQuasicoherentAlgebra_iff A).mp
      (((gradedSymmetricAlgebra T).obj D).property) n
  haveI := hQC
  set ιR := A.relativeProjCover.f ⟨U.1, U.2⟩ with hιRdef
  haveI : IsOpenImmersion ιR :=
    CommMon.isOpenImmersion_relativeProjCover_f A ⟨U.1, U.2⟩
  set p := HodgeAtoms.Stack.projectiveBundleChartToRelProj D U with hpdef
  have hsq : ιP ≫ a.hom = p ≫ ιR := colimit.ι_desc _ _
  obtain ⟨iR, hiR⟩ := tautologicalO1_chart_relProj_twist D U
  obtain ⟨iS, hiS⟩ := tautologicalO1_chart_sym_twist D U
  have hfχ : f ≫ e.hom = ιP :=
    (CategoryTheory.Category.assoc ιP e.inv e.hom).trans
      ((congrArg (ιP ≫ ·) (Iso.inv_hom_id e)).trans (CategoryTheory.Category.comp_id ιP))
  have hleA : πP ⁻¹ᵁ U.1 ≤ a.hom ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1) :=
    le_of_eq (congrArg (fun g => g ⁻¹ᵁ U.1) (projectiveBundleIsoRelativeProj_toBase D).symm)
  have hleP : ⊤ ≤ ιP ⁻¹ᵁ (πP ⁻¹ᵁ U.1) := by
    have heq : ιP ⁻¹ᵁ (πP ⁻¹ᵁ U.1) = f ⁻¹ᵁ (πY ⁻¹ᵁ U.1) :=
      congrArg (fun g => g ⁻¹ᵁ U.1)
        ((congrArg (· ≫ πP) hfχ.symm).trans
          ((CategoryTheory.Category.assoc f e.hom πP).trans (congrArg (f ≫ ·) he)))
    rw [heq]; exact h
  have htop : ιR ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1) = ⊤ := by
    rw [show A.relativeProjToBase ⁻¹ᵁ U.1 = ιR.opensRange from
        @CategoryTheory.CommMon.relativeProjToBase_preimage _ A hQC ⟨U.1, U.2⟩,
      Scheme.Hom.preimage_opensRange]

  obtain ⟨τ, hτ⟩ := tautologicalO1_chart_pullback_section πP F O1.obj
    (schemeQuasicoherentDegreeOneQuotient D) e.hom πY he
    ((InvertibleSheaf.pullback e.hom).obj O1).obj
    (InvertibleSheaf.pullback_obj_obj e.hom O1) f ιP hfχ U.1 h hleP
  obtain ⟨i, hi⟩ := schemeQuasicoherentDegreeOneQuotient_comparison D
  have hq : schemeQuasicoherentDegreeOneQuotient D ≫ i.hom =
      (Scheme.Modules.pullbackCongr (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp a.hom A.relativeProjToBase).inv.app D.obj ≫
        (Scheme.Modules.pullback a.hom).map (relProjDegreeOneQuotient D) := by
    rw [hi, Category.assoc, Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id]
  obtain ⟨c, hc⟩ := tautologicalO1_chart_section_square a.hom ιP p ιR hsq
    (A.relativeProjToBase ⁻¹ᵁ U.1) (πP ⁻¹ᵁ U.1) hleA hleP (le_of_eq htop.symm) i iR iS
  refine ⟨τ ≪≫ c, ?_⟩
  intro m
  let a1 : Γ(A.X 1, U.1) := (gradedSymmetricAlgebraXOneIso D).inv.app U.1 m
  let t := (A.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a1
  let s := (schemeQuasicoherentDegreeOneQuotient D).app (πP ⁻¹ᵁ U.1)
    (πP.pullbackSections F U.1 m)
  have hsec : i.hom.app (πP ⁻¹ᵁ U.1) s =
      a.hom.pullbackSectionsLE (A.relativeProjTwistingSheaf 1) (A.relativeProjToBase ⁻¹ᵁ U.1)
        (πP ⁻¹ᵁ U.1) hleA t := by
    have hv := congrArg (fun φ => φ.app (πP ⁻¹ᵁ U.1) (πP.pullbackSections F U.1 m)) hq
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hv
    exact hv.trans (schemeQuasicoherentDegreeOneQuotient_chart_section D U m)
  have hmi : (gradedSymmetricAlgebraXOneIso D).hom.app U.1 a1 = m := by
    exact congrArg (fun φ => φ.app U.1 m) (Iso.inv_hom_id (gradedSymmetricAlgebraXOneIso D))
  have hlast := (hiS a1).trans (congrArg (fun x : Γ(F, U.1) =>
    Proj.toTwistingSheaf (SymmetricAlgebra.grading Γ(T, U.1) Γ(F, U.1))
      (j := 1) rfl ⊤ ⟨SymmetricAlgebra.ι Γ(T, U.1) Γ(F, U.1) x,
        by simp [SymmetricAlgebra.grading]⟩) hmi)
  refine (congrArg (fun x => c.hom.app ⊤ x) (hτ m)).trans ?_
  refine (hc s t hsec).trans ?_
  exact (congrArg (fun x => iS.hom.app ⊤ (p.pullbackSectionsLE
    (Proj.twistingSheaf (A.gradedSectionsGrading U.1) 1) ⊤ ⊤
    (by rw [Scheme.Hom.preimage_top]) x)) (hiR a1)).trans hlast

end HodgeAtoms
