module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_gysin
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.gysin_from_tower
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.cone_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.marked_cone_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.base_witness

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- **Functoriality for an extension of resolutions.** Let `w : W ⟶ M` be a closed immersion over `B` with
obstruction theories `E` of `M` and `E''` of `W`. Suppose the resolution of `E''` has the same
term in degree `0` as the restriction of `E`, and in degree `-1` an extension of the dual of a
bundle `N` by the term of `E`, compatibly with the arrows to the cotangent complex. Then some
surjection from the dual of `N` to the conormal sheaf of `w` induces an embedding of the normal
cone in `N` whose pullback takes the virtual class of `M` to the virtual class of `W`. -/
theorem exists_embedding_virtualPullback_eq_of_extension
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    (closed : HodgeAtoms.Stack.IsClosedImmersion w.left)
    (e : (w.left ≫ p.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      q.left ≫ 𝟙 B.X.toSchPseudofunctor)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
    (N : StackFiniteLocallyFreeModule W.X)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (P : DifferentialStackModules W.X)
    («ε» : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
    letI : (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose
    ∀ (f : ((Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ⟶ E''.resolution)
      (g : E''.resolution.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0)
      (_ : IsIso (f.f 0)) (_ : (ShortComplex.mk (f.f (-1)) g zero).ShortExact)
      (_ : ((Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution ≫
          DerivedCategory.Q.map f) ≫ E''.morphism ≫
            (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
        (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫
          (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
            (𝟙 B.X.toSchPseudofunctor) e E.presentation E''.presentation).val ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _),
      ∃ (ν : StackConormalSurjection w.left N)
        (G : NormalConeEmbeddingInBundle w hW c
          (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N)),
        G.IsInducedBy (𝟙 M.X.toSchPseudofunctor)
          (λ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≪≫
            (ρ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left)).symm) ν ∧
        rationalChowReindex (X := W.X)
            (show b + (r₀ : ℤ) - r₁ - c = b + r₀ - ((r₁ + c : ℕ) : ℤ) by push_cast; ring)
            (normalConeBundleVirtualPullback G hM _ (behrendFantechiVirtualClass hM hB p E hE)) =
          behrendFantechiVirtualClass hW hB q E'' hE'' := by
  intro f g zero iso ses compat
  obtain ⟨ν, G, hG, H⟩ := exists_coneSpecialization_comparison hW hM hB w p q closed e E hE E'' hE'' N hN
    P «ε» f g zero iso ses compat
  refine ⟨ν, G, hG, ?_⟩
  let cone : ClosedSubstack (bundleTotalSpace hM.1 hE.V₁).X :=
    cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) hE.bundleEq)
      (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)
  -- the pullback of the class of `M`, from the specialized cone of `E`
  obtain ⟨z, hV, hC, pj, hz, u, D, hD, ht, ho, hd, h₀, hcart⟩ :=
    mixedConeSpecializationGysin_baseWitness hE G
  obtain ⟨L, n, n₀, pr, i, I, a, pa, ⟨hLn, hprojn, hn₀sq, hsqembed, hnflat, hndim, hprflat, hprd,
    hprojpr⟩, ⟨hi, hi', ha, ha'⟩, hcomp⟩ := H z hz
  obtain ⟨m, m₀, hm, -, hpar, hprojm, hm₀sq, -, pm⟩ :=
    exists_coneDeformationMap hW hV hC cone.isClosedImmersion hcart D hD h₀ L
  obtain ⟨x, hx⟩ := exists_chowProperPushforward_eq_closedSubstackFundamentalChowClass
    (bundleTotalSpace hM.1 hE.V₁) hV cone hC pj (b + (r₀ : ℤ) - r₁ + (r₁ : ℤ))
  have hM' := zeroSectionGysin_push_eq_virtualPullback hW hM hV hC G L (bundleProj hM.1 hE.V₁)
    hE.bundle_geometry.2.1 hE.bundle_geometry.2.2.1 u D hD ht ho hd h₀ _ pj m hm hpar hprojm
    m₀ pm hm₀sq n hLn hprojn hnflat hndim n₀ hn₀sq pr hprflat hprd rfl hprojpr hsqembed
    (b + (r₀ : ℤ) - r₁) (behrendFantechiVirtualClass hM hB p E hE) x
    (hx.trans (markedCone_eq_flatPullback hM hB p E hE).symm)
  rw [← specialization_push_of_openProduct hW hV hC L u D hD ht ho hd h₀ _ pj m hm hpar hprojm
    m₀ pm hm₀sq _ x, hx] at hM'
  -- the class of `W`, from the specialized cone of `E''`
  have hW' := zeroSectionGysin_specialization_subbundle hW rfl G.bundle G.bundleFinite hE''.V₁
    hE''.bundle_geometry.1 hE''.bundle_geometry.2.1 hE''.bundle_geometry.2.2.1 L.bundle
    L.bundleFinite L.bundleFlat L.bundleDim i hi hi' I a pa ha ha'
    (b + (r₀ : ℤ) - ((r₁ + c : ℕ) : ℤ))
    (closedSubstackFundamentalChowClass (bundleTotalSpace hW.1 hE''.V₁) hE''.bundle_geometry.1
      (cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) hE''.bundleEq)
        (hE''.presentation.cone.subcone.inverseImage hE''.presentation.quotient.left)) _)
  rw [← hcomp _ (by ring), ← markedCone_eq_flatPullback hW hB q E'' hE''] at hW'
  erw [rationalChowZeroSectionGysin_rationalChowFlatPullback] at hW'
  rw [← hW', ← hM']
  -- the two sides differ by the degree in which they are written
  have key : ∀ (d₁ d₂ e₁ e₂ : ℤ) (h₁ : e₁ = d₁ + ((r₁ + c : ℕ) : ℤ)) (h₂ : d₁ = d₂)
      (h₃ : e₂ = d₂ + ((r₁ + c : ℕ) : ℤ))
      (y : ∀ e, rationalChowGroup (bundleTotalSpace hW.1 L.bundle).X e),
      rationalChowReindex (X := W.X) h₂ (rationalChowZeroSectionGysin W hW (r₁ + c) _ L.bundle
        L.bundleFinite L.bundleFlat L.bundleDim d₁ (rationalChowReindex h₁ (y e₁))) =
      rationalChowZeroSectionGysin W hW (r₁ + c) _ L.bundle
        L.bundleFinite L.bundleFlat L.bundleDim d₂ (rationalChowReindex h₃ (y e₂)) := by
    intro d₁ d₂ e₁ e₂ h₁ h₂ h₃ y
    subst h₂ h₁ h₃
    simp only [rationalChowReindex_rfl]
  refine (key _ _ _ _ _ _ rfl fun d =>
    chowProperPushforward k d L.coneFinite L.bundleFinite L.embed L.embedProper
      (stackDeformationSpecialization L.deformation hE.bundle_geometry.1
        L.deformationFinite L.parameterFlat L.openFlat L.openDim d
        (closedSubstackFundamentalChowClass (bundleTotalSpace hM.1 hE.V₁) hE.bundle_geometry.1
          (cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) hE.bundleEq)
            (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)) d))).trans ?_
  rw [rationalChowReindex_rfl]

end HodgeAtoms
