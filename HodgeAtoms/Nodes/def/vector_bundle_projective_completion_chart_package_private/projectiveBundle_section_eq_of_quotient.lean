module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.RingTheory.GradedAlgebra.HomogeneousAnnihilator
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.proj_basicOpen_and_chartHomEquiv_of_twistIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.relativeProj_chart_section_twist_eval

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Uniqueness of a section of TauCeti's projective bundle `P(F) ⟶ T` classifying a split
globally trivial invertible quotient `q₀ : F ⟶ L` (with `L ≅ 𝒪_T` and a splitting `p : L ⟶ F`
satisfying `p ≫ q₀ = 𝟙 L`): any two sections `s₁, s₂ : T ⟶ P(F)` pulling back the universal
quotient `π^* F ⟶ 𝒪(1)` to `q₀` (up to isomorphisms `sᵢ^* 𝒪(1) ≅ L`) are equal. -/
@[blueprint "HodgeAtoms.Stack.projectiveBundle_section_eq_of_quotient"]
theorem projectiveBundle_section_eq_of_quotient
    {T : Scheme.{u}} (F : QuasicoherentSheaf T) (L : InvertibleSheaf T)
    (e : L.obj ≅ 𝟙_ T.Modules)
    (q₀ : F.obj ⟶ L.obj) (p : L.obj ⟶ F.obj) (hpq : p ≫ q₀ = 𝟙 L.obj)
    (s₁ s₂ : T ⟶ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle T F.obj)
    (hs₁ : s₁ ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T F.obj = 𝟙 T)
    (hs₂ : s₂ ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T F.obj = 𝟙 T)
    (α₁ : (Scheme.Modules.pullback s₁).obj
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf T F.obj 1).obj ≅ L.obj)
    (α₂ : (Scheme.Modules.pullback s₂).obj
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf T F.obj 1).obj ≅ L.obj)
    (hα₁ : (Scheme.Modules.pullbackCompIsoId hs₁).inv.app F.obj ≫
        (Scheme.Modules.pullback s₁).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T F.obj) ≫
        α₁.hom = q₀)
    (hα₂ : (Scheme.Modules.pullbackCompIsoId hs₂).inv.app F.obj ≫
        (Scheme.Modules.pullback s₂).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T F.obj) ≫
        α₂.hom = q₀) :
    s₁ = s₂ := by
  let A : CommMon (GradedObject ℕ T.Modules) := ((gradedSymmetricAlgebra T).obj F).obj
  suffices hloc : ∀ U : T.AffineZariskiSite, U.toOpens.ι ≫ s₁ = U.toOpens.ι ≫ s₂ by
    apply T.affineCover.hom_ext
    intro i
    let U : T.AffineZariskiSite :=
      ⟨(T.affineCover.f i).opensRange, isAffineOpen_opensRange (T.affineCover.f i)⟩
    have hfac : (T.affineCover.f i).isoOpensRange.hom ≫ U.toOpens.ι = T.affineCover.f i := by
      rw [← (T.affineCover.f i).isoOpensRange_inv_comp, Iso.hom_inv_id_assoc]
    rw [← hfac, Category.assoc, Category.assoc, hloc U]
  intro U
  let 𝒜 := A.gradedSectionsGrading U.toOpens
  have hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set (⨁ n, Γ(A.X n, U.toOpens))) = ⊤ :=
    CommMon.isGeneratedInDegreeOne_iff.mp (isGeneratedInDegreeOne_gradedSymmetricAlgebra F)
      U.toOpens U.property
  let oneU : Γ(𝟙_ T.Modules, U.toOpens) := (1 : Γ(T, U.toOpens))
  let m₀ : Γ(F.obj, U.toOpens) :=
    Scheme.Modules.Hom.app p U.toOpens (Scheme.Modules.Hom.app e.inv U.toOpens oneU)
  have hm₀ : Scheme.Modules.Hom.app e.hom U.toOpens (Scheme.Modules.Hom.app q₀ U.toOpens m₀) =
      oneU := by
    have hpq' : Scheme.Modules.Hom.app q₀ U.toOpens
          (Scheme.Modules.Hom.app p U.toOpens (Scheme.Modules.Hom.app e.inv U.toOpens oneU)) =
        Scheme.Modules.Hom.app e.inv U.toOpens oneU := by
      have h := congrArg (fun k : L.obj ⟶ L.obj =>
        Scheme.Modules.Hom.app k U.toOpens (Scheme.Modules.Hom.app e.inv U.toOpens oneU)) hpq
      simp only [Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply,
        Scheme.Modules.Hom.id_app, ModuleCat.id_apply] at h
      exact h
    change Scheme.Modules.Hom.app e.hom U.toOpens
        (Scheme.Modules.Hom.app q₀ U.toOpens
          (Scheme.Modules.Hom.app p U.toOpens (Scheme.Modules.Hom.app e.inv U.toOpens oneU))) = oneU
    rw [hpq']
    have h := congrArg (fun k : 𝟙_ T.Modules ⟶ 𝟙_ T.Modules =>
      Scheme.Modules.Hom.app k U.toOpens oneU) e.inv_hom_id
    simp only [Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply,
      Scheme.Modules.Hom.id_app, ModuleCat.id_apply] at h
    exact h
  have hone_pull : Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso U.toOpens.ι).hom ⊤
        (U.toOpens.ι.pullbackSectionsLE (𝟙_ T.Modules) U.toOpens ⊤ U.toOpens.ι_preimage_self.ge
          oneU) =
      (1 : Γ(U.toOpens.toScheme, ⊤)) := by
    have h1 : Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso U.toOpens.ι).hom
          (U.toOpens.ι ⁻¹ᵁ U.toOpens)
          (U.toOpens.ι.pullbackSections (𝟙_ T.Modules) U.toOpens oneU) =
        (1 : Γ(U.toOpens.toScheme, U.toOpens.ι ⁻¹ᵁ U.toOpens)) := by
      have h := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε U.toOpens.ι U.toOpens 1
      simp only [Scheme.Modules.sectionsFunctor_ε, map_one] at h
      exact h
    have h2 := Scheme.Modules.Hom.naturality_apply
      (Scheme.Modules.pullbackObjUnitIso U.toOpens.ι).hom
      (homOfLE U.toOpens.ι_preimage_self.ge)
      (U.toOpens.ι.pullbackSections (𝟙_ T.Modules) U.toOpens oneU)
    have h3 : Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso U.toOpens.ι).hom ⊤
          (U.toOpens.ι.pullbackSectionsLE (𝟙_ T.Modules) U.toOpens ⊤ U.toOpens.ι_preimage_self.ge
            oneU) =
        (𝟙_ U.toOpens.toScheme.Modules).presheaf.map (homOfLE U.toOpens.ι_preimage_self.ge).op
          (Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso U.toOpens.ι).hom
            (U.toOpens.ι ⁻¹ᵁ U.toOpens)
            (U.toOpens.ι.pullbackSections (𝟙_ T.Modules) U.toOpens oneU)) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply]
      exact h2
    rw [h3, h1]
    exact map_one (U.toOpens.toScheme.presheaf.map (homOfLE U.toOpens.ι_preimage_self.ge).op).hom
  let b (m : Γ(F.obj, U.toOpens)) : ⨁ n, Γ(A.X n, U.toOpens) :=
    DirectSum.of (fun n => Γ(A.X n, U.toOpens)) 1
      (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens m)
  have hb (m : Γ(F.obj, U.toOpens)) : b m ∈ 𝒜 1 :=
    A.of_mem_gradedSectionsGrading 1
      (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens m)
  let uQ : (Scheme.Modules.pullback A.relativeProjToBase).obj F.obj ⟶ A.relativeProjTwistingSheaf 1 :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T F.obj
  have huQ : ∀ m : Γ(F.obj, U.toOpens),
      Scheme.Modules.Hom.app uQ (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
        (A.relativeProjToBase.pullbackSections F.obj U.toOpens m) =
      (A.relativeProjToTwistingSheaf Nat.cast_one).app U.toOpens
        (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens m) :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient_app_pullbackSections
      T F.obj U.toOpens
  obtain ⟨s₁U, hs₁U_fac, γ₁, hγ₁⟩ := relativeProj_chart_section_twist_eval A F.obj L.obj e q₀ uQ
    s₁ hs₁ α₁ hα₁ U (gradedSymmetricAlgebraXOneIso F).inv huQ
  obtain ⟨s₂U, hs₂U_fac, γ₂, hγ₂⟩ := relativeProj_chart_section_twist_eval A F.obj L.obj e q₀ uQ
    s₂ hs₂ α₂ hα₂ U (gradedSymmetricAlgebraXOneIso F).inv huQ
  obtain ⟨hs₁U_open, hchart₁⟩ := proj_basicOpen_and_chartHomEquiv_of_twistIso 𝒜 hgen (hb m₀) s₁U γ₁
    ((hγ₁ m₀).trans (by rw [hm₀]; exact hone_pull))
  obtain ⟨hs₂U_open, hchart₂⟩ := proj_basicOpen_and_chartHomEquiv_of_twistIso 𝒜 hgen (hb m₀) s₂U γ₂
    ((hγ₂ m₀).trans (by rw [hm₀]; exact hone_pull))
  have hchart_eq :
      Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.chartHomEquiv 𝒜 (hb m₀) Nat.one_pos
          U.toOpens.toScheme ⟨s₁U, hs₁U_open⟩ =
        Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.chartHomEquiv 𝒜 (hb m₀) Nat.one_pos
          U.toOpens.toScheme ⟨s₂U, hs₂U_open⟩ := by
    apply CommRingCat.hom_ext
    apply Stacks.HomogeneousLocalization.Away.ringHom_ext_of_adjoin_degreeOne (hb m₀) hgen
    intro z hz
    have hz' : z ∈ DirectSum.summand Γ(T, U.toOpens) (fun n => Γ(A.X n, U.toOpens)) 1 := by
      simpa [𝒜, CommMon.gradedSectionsGrading] using hz
    rw [DirectSum.summand_def] at hz'
    obtain ⟨y, hy⟩ := hz'
    let m : Γ(F.obj, U.toOpens) :=
      Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).hom U.toOpens y
    have hbm : b m = z := by
      dsimp only [b, m]
      have hinv : Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens
            (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).hom U.toOpens y) = y := by
        calc
          Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens
              (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).hom U.toOpens y) =
            ConcreteCategory.hom
              (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).hom U.toOpens ≫
                Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens) y :=
            (ModuleCat.comp_apply _ _ _).symm
          _ = Scheme.Modules.Hom.app
              ((gradedSymmetricAlgebraXOneIso F).hom ≫ (gradedSymmetricAlgebraXOneIso F).inv)
              U.toOpens y :=
            (congrArg (fun k : Γ(((gradedSymmetricAlgebra T).obj F).obj.X 1, U.toOpens) ⟶
                Γ(((gradedSymmetricAlgebra T).obj F).obj.X 1, U.toOpens) => ConcreteCategory.hom k y)
              (Scheme.Modules.Hom.comp_app _ _)).symm
          _ = Scheme.Modules.Hom.app
              (𝟙 (((gradedSymmetricAlgebra T).obj F).obj.X 1)) U.toOpens y :=
            congrArg (fun k => Scheme.Modules.Hom.app k U.toOpens y)
              (gradedSymmetricAlgebraXOneIso F).hom_inv_id
          _ = y :=
            (congrArg (fun k : Γ(((gradedSymmetricAlgebra T).obj F).obj.X 1, U.toOpens) ⟶
                Γ(((gradedSymmetricAlgebra T).obj F).obj.X 1, U.toOpens) =>
              ConcreteCategory.hom k y)
              (Scheme.Modules.Hom.id_app _)).trans (ModuleCat.id_apply _ _)
      rw [hinv]
      exact hy
    subst hbm
    have e1 := hchart₁ (b m) (hb m)
    have e2 := hγ₁ m
    have e3 := hγ₂ m
    have e4 := hchart₂ (b m) (hb m)
    convert e1.trans (e2.trans (e3.symm.trans e4.symm)) using 1
  have hsU_eq : s₁U = s₂U :=
    Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.eq_of_chartHomEquiv_eq 𝒜 (hb m₀) Nat.one_pos
      hs₁U_open hs₂U_open hchart_eq
  exact hs₁U_fac.symm.trans ((congrArg (· ≫ A.relativeProjCover.f U) hsU_eq).trans hs₂U_fac)

end HodgeAtoms.Stack
