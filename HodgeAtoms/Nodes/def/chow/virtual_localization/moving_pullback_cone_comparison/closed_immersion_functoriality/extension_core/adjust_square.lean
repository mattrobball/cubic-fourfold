module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_image
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.minimal_ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_condition
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_chart_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.basic_epi
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.qc_model
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.qc_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adjust_linear
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.affine_hom
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.native_sections
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.RegularImmersion
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_adjustSquare {U : Scheme.{0}} [IsAffine U] (x : U)
    {A B : DifferentialStackModules (schemeStack U)}
    (ha : A.IsQuasicoherent) (hb : B.IsQuasicoherent)
    (A₁ B₁ C D : U.Modules) (ha' : A₁.IsQuasicoherent) (hb' : B₁.IsQuasicoherent)
    (hc : C.IsQuasicoherent) (hd : D.IsQuasicoherent)
    [Module.Finite Γ(U, ⊤) Γ(B₁, ⊤)] [Module.Projective Γ(U, ⊤) Γ(B₁, ⊤)]
    [Module.Finite Γ(U, ⊤) Γ(D, ⊤)] [Module.Projective Γ(U, ⊤) Γ(D, ⊤)]
    (hr : ∀ q : PrimeSpectrum Γ(U, ⊤), Module.rankAtStalk Γ(B₁, ⊤) q = Module.rankAtStalk Γ(D, ⊤) q)
    (bA : uliftModulePresheaf.{1} U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf U A)
    (bB : uliftModulePresheaf.{1} U.ringCatSheaf.obj B₁.val ≅ schemeEtaleZariskiModulePresheaf U B)
    (f : C ⟶ D) :
    let F := normalChartEtaleModule U
    ∀ {δ : A ⟶ B} {u : A ⟶ F.obj C} {v : B ⟶ F.obj D} (w : u ≫ F.map f = δ ≫ v)
      (_ : IsIso (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
        (by decide) u v w) 0))
      (_ : Epi (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
        (by decide) u v w) (-1))),
    let RU := structureSheafCommRing (schemeStack U).toSchPseudofunctor
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    ∃ (t : B ⟶ F.obj C) (O : U.Opens), x ∈ O ∧
      ∀ {V : Scheme.{0}} (g : V ⟶ U) [IsAffine V] [Etale g], Set.range g ⊆ O →
      let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
      Epi ((Sheaf.modulePullback RU (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap g) hU hV)).map (u + δ ≫ t)) := by
  intro F δ u v w h₀ h₁ RU hU
  obtain ⟨a⟩ := coneSpecialization_qcModel ha bA
  obtain ⟨b⟩ := coneSpecialization_qcModel hb bB
  obtain ⟨a',ha₁⟩ := exists_chartEtaleModel U A₁ ha' A a
  obtain ⟨b',hb₁⟩ := exists_chartEtaleModel U B₁ hb' B b
  obtain ⟨c',hc₁⟩ := exists_chartEtaleModel U C hc (F.obj C) (Iso.refl _)
  obtain ⟨δ',u',v',hδ,hu,hw,hk,hi,hs⟩ := regularSpecialization_nativeSections ha hb
    A₁ B₁ C D hc hd f w h₀ h₁ a' b' c' hc₁
  obtain ⟨d,hd'⟩ := coneSpecialization_qcArrow hb' a b δ
  obtain ⟨l,hl⟩ := coneSpecialization_qcArrow hc a (Iso.refl (F.obj C)) u
  have hd₁ (z : Γ(A₁, ⊤)) : δ' z = d.app ⊤ z := by
    apply hδ
    apply regularSpecialization_pointArrow
    exact chartEtaleModel_map_section U d a' b' a.hom b.hom ha₁ hb₁ δ hd' ⊤ z
  have hl₁ (z : Γ(A₁, ⊤)) : u' z = l.app ⊤ z := by
    apply hu
    apply regularSpecialization_pointArrow
    exact chartEtaleModel_map_section U l a' c' a.hom (𝟙 _) ha₁ hc₁ u hl ⊤ z
  let q : (⊤ : U.Opens) := ⟨x,trivial⟩
  obtain ⟨t,r,hr',ht⟩ := coneSpecialization_adjustLinear δ' u' v' (f.val.app (op ⊤)).hom
    hw hk hi hs hr ((isAffineOpen_top U).primeIdealOf q)
  obtain ⟨e,he⟩ := coneSpecialization_affineHom B₁ C
  let T := e.symm t
  have hT (z : Γ(B₁, ⊤)) : t z = T.app ⊤ z := by
    simpa only [T, Equiv.apply_symm_apply] using he (e.symm t) z
  have hsur (y : Γ(C, ⊤)) : ∃ z : Γ(A₁, ⊤), (l + d ≫ T).app ⊤ z = r • y := by
    obtain ⟨z,hz⟩ := ht y
    rw [hl₁,hT,hd₁] at hz
    exact ⟨z,hz⟩
  have := SchemeEtaleZariski.nativeZariskiModuleLift_additive U
  have : (Sheaf.modulePullback.{1} _ _ (SchemeEtaleZariski.etaleZariskiRingedToposMorphism U)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (SchemeEtaleZariski.etaleZariskiRingedToposMorphism U)).choose
  have : F.Additive := by unfold F normalChartEtaleModule; infer_instance
  have eq : u + δ ≫ b.inv ≫ F.map T = a.inv ≫ F.map (l + d ≫ T) := by
    apply (cancel_epi a.hom).mp
    rw [Preadditive.comp_add,hl,← Category.assoc a.hom δ,hd',Category.assoc,
      Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc,Functor.map_add,Functor.map_comp]
    exact congrArg (· + F.map d ≫ F.map T) (Category.comp_id _)
  refine ⟨b.inv ≫ F.map T,U.basicOpen r,
    (Stacks.AlgebraicGeometry.mem_basicOpen_iff_notMem_primeIdealOf (isAffineOpen_top U) r q).mpr hr',?_⟩
  intro V g _ _ hg hV
  have := coneSpecialization_basicEpi ha' hc (l + d ≫ T) r hsur g hg
  rw [eq,Functor.map_comp]
  infer_instance

end HodgeAtoms.Stack
