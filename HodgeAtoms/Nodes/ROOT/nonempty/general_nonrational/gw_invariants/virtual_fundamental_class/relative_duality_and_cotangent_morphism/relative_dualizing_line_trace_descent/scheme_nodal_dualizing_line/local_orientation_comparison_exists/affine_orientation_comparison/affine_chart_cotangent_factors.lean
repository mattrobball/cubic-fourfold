module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_ambient_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_conormal_factor
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Algebra.Homology.ComplexShape

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- The identifications of the actual restricted cotangent terms, characterized on
ambient differentials and ideal classes. -/
@[blueprint "affine_chart_cotangent_factors"]
theorem HodgeAtoms.affineChartCotangentFactors
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i]
    (p : P ⟶ S) (aS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion aS]
    (A : Algebra.Extension.{u} R B)
    (a : Spec (CommRingCat.of A.Ring) ⟶ P) [IsOpenImmersion a]
    (v : Spec (CommRingCat.of B) ⟶ W)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) i a) :
    let U := a ''ᵁ (⊤ : (Spec (CommRingCat.of A.Ring)).Opens)
    let g := v ≫ i
    let hU : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤ g ⁻¹ᵁ U := by
      dsimp only [g, U]
      rw [hA.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) ⁻¹ᵁ
        (a ⁻¹ᵁ (a ''ᵁ ⊤))
      rw [a.preimage_image_eq, Scheme.Hom.preimage_top]
    let eA := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).commRingCatIsoToRingEquiv
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj
        S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ωpre := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom
    let sh := PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)
    let Ω := sh.obj Ωpre
    let dΩ := (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α.hom).postcomp
      ((PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app Ωpre)
    let pull (M : P.Modules) (x : Γ(M, U)) :
        Γ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj M), ⊤) :=
      let y := ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U x
      let z := ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE hU).op y
      ((Scheme.Modules.pullbackComp v i).inv.app M).app ⊤ z
    let A₀ := ModuleCat.of B A.CotangentSpace
    let A₁ := ModuleCat.of B A.Cotangent
    (∃! e₀ : (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj Ω) ≅ tilde A₀,
      ∀ x : A.Ring,
        e₀.hom.app ⊤ (pull Ω (dΩ.d (X := op U) (eA.symm x))) =
          tilde.toOpen (R := CommRingCat.of B) A₀ ⊤ ((1 : B) ⊗ₜ[A.Ring] (KaehlerDifferential.D R A.Ring x))) ∧
    ∃ hI : ∀ x : A.ker, eA.symm x.1 ∈ i.ker.sections U,
      ∃! e₁ : (Scheme.Modules.pullback v).obj i.conormal.obj ≅ tilde A₁,
        ∀ x : A.ker,
          e₁.hom.app ⊤ (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app ⊤
            (pull i.ker.sheaf (i.ker.sectionMk (eA.symm x.1) (hI x)))) =
            tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (Algebra.Extension.Cotangent.mk x) := by
  have h0 := HodgeAtoms.affineChartCotangentAmbientFactor p aS A a v ha hA
  simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply] at h0
  exact ⟨h0, HodgeAtoms.affineChartCotangentConormalFactor p aS A a v ha hA⟩
