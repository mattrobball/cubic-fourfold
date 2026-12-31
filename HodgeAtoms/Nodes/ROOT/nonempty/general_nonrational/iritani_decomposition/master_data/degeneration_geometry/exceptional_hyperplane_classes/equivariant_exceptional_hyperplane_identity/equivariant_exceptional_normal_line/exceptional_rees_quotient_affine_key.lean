module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Oka.AlgebraicGeometry.Modules.CocycleTwist

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

/-- The coefficient exceptional ideal of the affine blowup is the degree-one Rees
twist, with the chart formula. -/
@[blueprint "exceptional_rees_quotient_affine_key"]
theorem exceptional_rees_quotient_affine_key {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    ∃ iso : (affineBlowUp.exceptionalIdeal (I.ideal U)).sheaf ≅
        Proj.twistingSheaf (reesAlgebra.grading (I.ideal U)) 1,
      ∀ (a : I.ideal U)
        (ha : reesAlgebra.monomialDegreeOne a.property ∈
          reesAlgebra.grading (I.ideal U) 1)
        (Ua : (Proj (reesAlgebra.grading (I.ideal U))).Opens)
        (hUa : Ua ≤ Proj.basicOpen (reesAlgebra.grading (I.ideal U))
          (reesAlgebra.monomialDegreeOne a.property)),
        (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι.app Ua
          (iso.inv.app Ua (Proj.twistingSheaf.chartGenerator 1 _ ha Ua hUa)) =
        (Proj.toSpecCoeff (reesAlgebra.grading (I.ideal U))).appLE ⊤ Ua le_top
          ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv (a : Γ(X, U.1))) := by
  -- The two gradings of the Rees algebra agree.
  have hgrade : reesAlgebra.grade (I.ideal U) = reesAlgebra.grading (I.ideal U) := by
    funext n
    ext f
    rw [reesAlgebra.mem_grade_iff, reesAlgebra.mem_grading_iff_exists]
    constructor
    · rintro ⟨r, hr, hfr⟩
      exact ⟨r, hr, hfr.symm⟩
    · rintro ⟨c, hc, hfc⟩
      exact ⟨c, hc, hfc.symm⟩
  -- Any two graded-algebra instances on a family agree.
  have hinst_eq : ∀ (𝒜 : ℕ → Submodule Γ(X, U.1) (reesAlgebra (I.ideal U)))
      (i1 i2 : GradedAlgebra 𝒜), i1 = i2 := by
    intro 𝒜 i1 i2
    have hdecomp : ∀ d1 d2 : DirectSum.Decomposition 𝒜, d1 = d2 := by
      intro d1 d2
      cases d1 with | mk f1 l1 r1 =>
      cases d2 with | mk f2 l2 r2 =>
      congr 1
      funext x
      exact ((congrArg f2 (l1 x).symm).trans (r2 (f1 x))).symm
    cases i1
    cases i2
    rename_i g1 d1 g2 d2
    congr 1
    exact hdecomp d1 d2
  -- The coefficient exceptional ideal for a family, abbreviated, and the package
  -- transported in the family.
  let E : ∀ (𝒜 : ℕ → Submodule Γ(X, U.1) (reesAlgebra (I.ideal U)))
      [GradedAlgebra 𝒜], (Proj 𝒜).IdealSheafData :=
    fun 𝒜 _ => (Scheme.IdealSheafData.ofIdealTop
      ((I.ideal U).map (Scheme.ΓSpecIso (.of Γ(X, U.1))).inv.hom)).comap
        (Proj.toSpecCoeff 𝒜)
  let P : (ℕ → Submodule Γ(X, U.1) (reesAlgebra (I.ideal U))) → Prop :=
    fun 𝒜 => ∃ inst : GradedAlgebra 𝒜, letI := inst;
      ∃ iso : (E 𝒜).sheaf ≅ Proj.twistingSheaf 𝒜 1,
        ∀ (a : I.ideal U) (ha : reesAlgebra.monomialDegreeOne a.property ∈ 𝒜 1)
          (Ua : (Proj 𝒜).Opens)
          (hUa : Ua ≤ Proj.basicOpen 𝒜 (reesAlgebra.monomialDegreeOne a.property)),
          (E 𝒜).sheafι.app Ua
            (iso.inv.app Ua (Proj.twistingSheaf.chartGenerator 1 _ ha Ua hUa)) =
          (Proj.toSpecCoeff 𝒜).appLE ⊤ Ua le_top
            ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv (a : Γ(X, U.1)))
  have hτ : P (reesAlgebra.grade (I.ideal U)) := by
    have hdef := TauCeti.AlgebraicGeometry.affineBlowupExceptionalIdeal_def
      (I := I.ideal U)
    set Bc := ((Scheme.IdealSheafData.ofIdealTop
      ((I.ideal U).map (Scheme.ΓSpecIso (.of Γ(X, U.1))).inv.hom)).comap
        (Proj.toSpecCoeff (reesAlgebra.grade (I.ideal U)))) with hBc_def
    have hdefB : TauCeti.AlgebraicGeometry.affineBlowupExceptionalIdeal (I.ideal U) = Bc :=
      hdef
    set τ : (TauCeti.AlgebraicGeometry.affineBlowupExceptionalIdeal (I.ideal U)).sheaf ≅
        Proj.twistingSheaf (reesAlgebra.grade (I.ideal U)) 1 :=
      TauCeti.AlgebraicGeometry.affineBlowupExceptionalIdealIsoTwistingSheaf
        Γ(X, U.1) (I.ideal U) with hτ_def
    set isoB : Bc.sheaf ≅
        Proj.twistingSheaf (reesAlgebra.grade (I.ideal U)) 1 :=
      (eqToIso (congrArg Scheme.IdealSheafData.sheaf hdefB)).symm ≪≫ τ with hiso_def
    refine ⟨reesAlgebra.gradedAlgebra (I := I.ideal U), isoB, ?_⟩
    intro a ha Ua hUa
    have hmem : reesAlgebra.monomialDegreeOne a.property ∈
        reesAlgebra.grade (I.ideal U) 1 :=
      reesAlgebra.monomialDegreeOne_mem_grade a.property
    have hιgen : ∀ {S : Scheme} {A B : S.IdealSheafData} (h : A = B),
        (eqToIso (congrArg Scheme.IdealSheafData.sheaf h)).hom ≫ B.sheafι = A.sheafι := by
      intro S A B h
      cases h
      exact Category.id_comp _
    have h2 := hιgen hdefB
    -- α : A.sheaf ≅ Bc.sheaf along hdefB : A = Bc; isoB.inv = τ.inv ≫ α.hom.
    set α := eqToIso (congrArg Scheme.IdealSheafData.sheaf hdefB)
    have hinv : isoB.inv = τ.inv ≫ α.hom := by
      rw [hiso_def, Iso.trans_inv, Iso.symm_inv]
    -- Prove the chart identity using TauCeti's membership proof, then match ha.
    have key :
        Bc.sheafι.app Ua
          (isoB.inv.app Ua (Proj.twistingSheaf.chartGenerator 1
            (reesAlgebra.monomialDegreeOne a.property) hmem Ua hUa)) =
        (Proj.toSpecCoeff (reesAlgebra.grade (I.ideal U))).appLE ⊤ Ua le_top
          ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv (a : Γ(X, U.1))) := by
      set gen := Proj.twistingSheaf.chartGenerator 1
        (reesAlgebra.monomialDegreeOne a.property) hmem Ua hUa
      -- Rewrite isoB.inv, expand composites, cancel α.hom, apply TauCeti.
      rw [hinv]
      refine Eq.trans (congrArg (Bc.sheafι.app Ua)
        (AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply τ.inv α.hom Ua gen)) ?_
      refine Eq.trans
        (AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply α.hom Bc.sheafι Ua (τ.inv.app Ua gen)).symm ?_
      rw [h2]
      exact TauCeti.AlgebraicGeometry.affineBlowupExceptionalIdealIsoTwistingSheaf_inv_app_chartGenerator
        a Ua hUa
    cases Subsingleton.elim ha hmem
    exact key
  have hτ2 : P (reesAlgebra.grading (I.ideal U)) := by
    rw [← hgrade]
    exact hτ
  obtain ⟨inst', isoE, hchart⟩ := hτ2
  obtain rfl : inst' = reesAlgebra.hironakaGradedAlgebra (I.ideal U) :=
    hinst_eq _ _ _
  -- The affine blowup map is the coefficient structure morphism.
  have hπ : affineBlowUp.π (I.ideal U) =
      Proj.toSpecCoeff (reesAlgebra.grading (I.ideal U)) := by
    rw [Proj.toSpecCoeff_def]
    unfold affineBlowUp.π
    congr 1
  have hE : E (reesAlgebra.grading (I.ideal U)) =
      affineBlowUp.exceptionalIdeal (I.ideal U) :=
    (congrArg (fun f => (Scheme.IdealSheafData.ofIdealTop
      ((I.ideal U).map (Scheme.ΓSpecIso (.of Γ(X, U.1))).inv.hom)).comap f) hπ).symm
  rw [← hE]
  exact ⟨isoE, hchart⟩

end HodgeAtoms
