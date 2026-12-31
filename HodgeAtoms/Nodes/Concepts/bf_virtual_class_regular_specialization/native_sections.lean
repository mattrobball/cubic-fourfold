module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.realized_comparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_model_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.liftQC
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

/-- Étale realization of a quasi-coherent chart module is quasi-coherent. -/
theorem regularSpecialization_nativeQC (U : Scheme.{0}) (M : U.Modules) (hM : M.IsQuasicoherent) :
    ((normalChartEtaleModule U).obj M).IsQuasicoherent := by
  have h : ((nativeZariskiModuleLift U).obj M).IsQuasicoherent := nativeZariskiLift_qc_of_qc U M hM
  exact HodgeAtoms.modulePullback_isQuasicoherent _ _ (etaleZariskiRingedToposMorphism U)
    ((nativeZariskiModuleLift U).obj M)

set_option backward.isDefEq.respectTransparency false in
/-- On an affine chart the strict comparison induces the same comparison
on sections with the given scheme differential in the lower row. -/
theorem regularSpecialization_nativeSections {U : Scheme.{0}} [IsAffine U]
    {A B : DifferentialStackModules (schemeStack U)}
    (ha : A.IsQuasicoherent) (hb : B.IsQuasicoherent)
    (A₁ B₁ M₁ N₁ : U.Modules) (hm : M₁.IsQuasicoherent) (hn : N₁.IsQuasicoherent)
    (f : M₁ ⟶ N₁) :
    let F := normalChartEtaleModule U
    let M := F.obj M₁
    let N := F.obj N₁
    let d := F.map f
    ∀ {δ : A ⟶ B} {u : A ⟶ M} {v : B ⟶ N} (w : u ≫ d = δ ≫ v)
    (_ : IsIso (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) u v w) 0))
    (_ : Epi (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) u v w) (-1)))
    (bA : uliftModulePresheaf.{1} U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf U A)
    (bB : uliftModulePresheaf.{1} U.ringCatSheaf.obj B₁.val ≅ schemeEtaleZariskiModulePresheaf U B)
    (bM : uliftModulePresheaf.{1} U.ringCatSheaf.obj M₁.val ≅ schemeEtaleZariskiModulePresheaf U M)
    (_ : isChartEtaleModuleComparison U M₁ M bM (𝟙 M)),
    let d' := (f.val.app (op ⊤)).hom
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    ∃ (δ' : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(B₁, ⊤))
      (u' : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(M₁, ⊤)) (v' : Γ(B₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(N₁, ⊤)),
      (∀ x y, (G.map δ).val.app V (bA.hom.app (op ⊤) (ULift.up x)) =
        bB.hom.app (op ⊤) (ULift.up y) → δ' x = y) ∧
      (∀ x y, (G.map u).val.app V (bA.hom.app (op ⊤) (ULift.up x)) =
        bM.hom.app (op ⊤) (ULift.up y) → u' x = y) ∧
      (∀ x, v' (δ' x) = d' (u' x)) ∧
      (∀ y, d' y = 0 → ∃ x, δ' x = 0 ∧ u' x = y) ∧
      (∀ z, v' z ∈ LinearMap.range d' → z ∈ LinearMap.range δ') ∧
      (∀ y, ∃ z, v' z - y ∈ LinearMap.range d') := by
  intro F M N d δ u v w h₀ h₁ bA bB bM hM d' G V
  obtain ⟨bN, hN⟩ := exists_chartEtaleModel U N₁ hn N (Iso.refl _)
  obtain ⟨a, b, c, e, ha', hb', hc, _, he⟩ := regularSpecialization_realizedComparison ha hb
    (regularSpecialization_nativeQC U M₁ hm) (regularSpecialization_nativeQC U N₁ hn)
    w h₀ h₁ A₁ B₁ M₁ N₁ bA bB bM bN
  have eq : b = d' := by
    apply LinearMap.ext
    intro x
    apply hb'
    apply regularSpecialization_pointArrow
    exact chartEtaleModel_map_section U f bM bN (𝟙 M) (𝟙 N) hM hN d
      (by rw [Category.id_comp, Category.comp_id]) ⊤ x
  exact ⟨a, c, e, ha', hc, eq ▸ he⟩

end HodgeAtoms.Stack
