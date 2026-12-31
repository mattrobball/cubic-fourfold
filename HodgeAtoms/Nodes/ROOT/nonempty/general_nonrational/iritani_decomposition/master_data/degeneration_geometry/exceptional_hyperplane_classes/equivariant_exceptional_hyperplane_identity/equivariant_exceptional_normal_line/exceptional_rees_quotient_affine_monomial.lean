module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.rees_monomial_degree_one_cover
import Oka.AlgebraicGeometry.Modules.CocycleTwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.proj_degree_one_chart_scalar

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

/-- Under the identification of the affine exceptional ideal with the
degree-one Rees twist, the homogeneous degree-one section `mt/1` maps under
the exceptional inclusion to the pullback of `m`. -/
@[blueprint "exceptional_rees_quotient_affine_monomial"]
theorem exceptional_rees_quotient_affine_monomial {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens)
    (isoE : (affineBlowUp.exceptionalIdeal (I.ideal U)).sheaf ≅
      Proj.twistingSheaf (reesAlgebra.grading (I.ideal U)) 1)
    (hchart : ∀ (a : I.ideal U)
      (ha : reesAlgebra.monomialDegreeOne a.property ∈
        reesAlgebra.grading (I.ideal U) 1)
      (Ua : (Proj (reesAlgebra.grading (I.ideal U))).Opens)
      (hUa : Ua ≤ Proj.basicOpen (reesAlgebra.grading (I.ideal U))
        (reesAlgebra.monomialDegreeOne a.property)),
      (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι.app Ua
        (isoE.inv.app Ua (Proj.twistingSheaf.chartGenerator 1 _ ha Ua hUa)) =
      (Proj.toSpecCoeff (reesAlgebra.grading (I.ideal U))).appLE ⊤ Ua le_top
        ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv (a : Γ(X, U.1))))
    (m : I.ideal U) :
    (isoE.inv ≫ (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι).app ⊤
      (Proj.toTwistingSheaf (reesAlgebra.grading (I.ideal U)) (j := 1) rfl ⊤
        ⟨reesAlgebra.degreeOne (I := I.ideal U) m, reesAlgebra.degreeOne_mem m⟩) =
      (Proj.toSpecCoeff (reesAlgebra.grading (I.ideal U))).appTop
        ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv (m : Γ(X, U.1))) := by
  set α : Proj.twistingSheaf (reesAlgebra.grading (I.ideal U)) 1 ⟶
      𝟙_ (affineBlowUp (I.ideal U)).Modules :=
    isoE.inv ≫ (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι with hαdef
  have hmem : ∀ a : I.ideal U, reesAlgebra.monomialDegreeOne a.property ∈
      reesAlgebra.grading (I.ideal U) 1 := by
    intro a
    have hgrade : reesAlgebra.grade (I.ideal U) =
        reesAlgebra.grading (I.ideal U) := by
      funext n
      ext f
      constructor
      · intro hf
        rw [reesAlgebra.mem_grade_iff] at hf
        obtain ⟨r, -, hfr⟩ := hf
        rw [reesAlgebra.mem_grading_iff]
        intro j hj
        rw [← hfr]
        simp [Polynomial.coeff_monomial, hj]
      · intro hf
        rw [reesAlgebra.mem_grade_iff]
        obtain ⟨hmon, hmem'⟩ := reesAlgebra.eq_monomial_of_mem_grading hf
        exact ⟨_, hmem', hmon.symm⟩
    rw [← hgrade]
    exact reesAlgebra.monomialDegreeOne_mem_grade a.property
  have hdeg : ∀ a : I.ideal U,
      (⟨reesAlgebra.degreeOne (I := I.ideal U) a, reesAlgebra.degreeOne_mem a⟩ :
        reesAlgebra.grading (I.ideal U) 1) =
      ⟨reesAlgebra.monomialDegreeOne a.property, hmem a⟩ := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    simp [reesAlgebra.coe_degreeOne, reesAlgebra.coe_monomialDegreeOne]
  have ht_eq : Proj.toTwistingSheaf (reesAlgebra.grading (I.ideal U)) (j := 1) rfl ⊤
      ⟨reesAlgebra.degreeOne (I := I.ideal U) m, reesAlgebra.degreeOne_mem m⟩ =
    Proj.toTwistingSheaf (reesAlgebra.grading (I.ideal U)) (j := 1) rfl ⊤
      ⟨reesAlgebra.monomialDegreeOne m.property, hmem m⟩ := by
    rw [hdeg m]
  rw [ht_eq]
  apply TopCat.Presheaf.IsSheaf.section_ext
    (𝟙_ (affineBlowUp (I.ideal U)).Modules).isSheaf
  intro x _
  have hcover := rees_monomial_degree_one_cover (I.ideal U)
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (hcover.ge (TopologicalSpace.Opens.mem_top x))
  refine ⟨Proj.basicOpen (reesAlgebra.grading (I.ideal U))
    (reesAlgebra.monomialDegreeOne a.property), le_top, ha, ?_⟩
  · set V := Proj.basicOpen (reesAlgebra.grading (I.ideal U))
      (reesAlgebra.monomialDegreeOne a.property) with hVdef
    let xelt : reesAlgebra (I.ideal U) := reesAlgebra.monomialDegreeOne m.property
    let yelt : reesAlgebra (I.ideal U) := reesAlgebra.monomialDegreeOne a.property
    let xdeg : reesAlgebra.grading (I.ideal U) 1 := ⟨xelt, hmem m⟩
    let ydeg : reesAlgebra.grading (I.ideal U) 1 := ⟨yelt, hmem a⟩
    have hnat := α.mapPresheaf.naturality_apply
      (homOfLE (le_top : V ≤ ⊤)).op
      (Proj.toTwistingSheaf (reesAlgebra.grading (I.ideal U)) (j := 1) rfl ⊤ xdeg)
    have hstep : (𝟙_ (affineBlowUp (I.ideal U)).Modules).presheaf.map
        (homOfLE (le_top : V ≤ ⊤)).op
        (α.app ⊤
          (Proj.toTwistingSheaf (reesAlgebra.grading (I.ideal U)) (j := 1) rfl ⊤ xdeg)) =
      α.app V
        (Proj.toTwistingSheaf (reesAlgebra.grading (I.ideal U)) (j := 1) rfl V xdeg) :=
      hnat.symm.trans (congrArg (α.app V)
        (Proj.res_toTwistingSheaf (n := 1) (j := 1) rfl (homOfLE (le_top : V ≤ ⊤)) xdeg))
    rw [hstep]
    have hxy : (a : Γ(X, U.1)) • xdeg = (m : Γ(X, U.1)) • ydeg := by
      unfold xdeg ydeg xelt yelt
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_smul]
      rw [Algebra.smul_def, Algebra.smul_def]
      rw [Subtype.coe_mk (reesAlgebra.monomialDegreeOne m.property) (hmem m)]
      rw [Subtype.coe_mk (reesAlgebra.monomialDegreeOne a.property) (hmem a)]
      exact reesAlgebra.algebraMap_mul_monomialDegreeOne_eq m.property a.property
    have hUa : V ≤ Proj.basicOpen (reesAlgebra.grading (I.ideal U)) yelt :=
      le_of_eq hVdef
    let gen : Γ(Proj.twistingSheaf (reesAlgebra.grading (I.ideal U)) 1, V) :=
      Proj.twistingSheaf.chartGenerator 1 yelt (hmem a) V hUa
    have hframe : α.app V gen =
        (Proj.toSpecCoeff (reesAlgebra.grading (I.ideal U))).appLE ⊤ V le_top
          ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv (a : Γ(X, U.1))) :=
      (congrArg
          (fun φ : Proj.twistingSheaf (reesAlgebra.grading (I.ideal U)) 1 ⟶
              𝟙_ (affineBlowUp (I.ideal U)).Modules => φ.app V gen)
          hαdef).trans
        ((AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply isoE.inv
            ((affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι) V gen).trans
          (hchart a (hmem a) V hUa))
    exact proj_degree_one_chart_scalar (reesAlgebra.grading (I.ideal U)) α xdeg ydeg
      (a : Γ(X, U.1)) (m : Γ(X, U.1)) hxy V hUa hframe

end HodgeAtoms
