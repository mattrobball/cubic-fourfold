module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_product_class
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_image
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_flat_closure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_nested_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_diagrams

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- **The two specialized cones have the same class.** Let `w : W ⟶ M` be a closed immersion over `B`, `E` an
obstruction theory of `M` and `E''` one of `W` whose resolution extends the dual of a bundle `N` by
the restriction of the resolution of `E`. The cone of `E` specialized along the zero section over
`W`, and the cone of `E''` specialized along the subbundle `N` of the bundle of `E''`, are both
cycles in the sum of `N` and the restricted bundle of `E`. Their classes there agree. -/
theorem exists_coneSpecialization_comparison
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
        let V := bundleTotalSpace hM.1 hE.V₁
        let V'' := bundleTotalSpace hW.1 hE''.V₁
        let cone : ClosedSubstack V.X := cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y))
          hE.bundleEq) (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)
        let cone'' : ClosedSubstack V''.X := cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y))
          hE''.bundleEq)
          (hE''.presentation.cone.subcone.inverseImage hE''.presentation.quotient.left)
        let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left hE.M₁)
          (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N)
        ∀ (z : StackOver.Hom W V), z.left = w.left.vcomp hE.V₁.zero →
        ∃ (L : NormalConeEmbeddingInBundle z hW (r₁ + c) total)
          -- the deformation of `z` lies over the deformation of `w`
          (n : StackOver.Hom L.deformation.total G.deformation.total)
          (n₀ : StackOver.Hom (L.deformation.zero.toStackOver L.deformation.total)
            (G.deformation.zero.toStackOver G.deformation.total))
          (pr : StackOver.Hom (bundleTotalSpace hW.1 L.bundle) (bundleTotalSpace hW.1 G.bundle))
          -- the subbundle `N` of the bundle of `E''`, its normal cone, and the total space of the sum
          (i : StackOver.Hom (bundleTotalSpace hW.1 G.bundle) V'')
          (I : NormalConeEmbeddingInBundle i G.bundleFinite r₁
            (stackFiniteLocallyFree_pullback (bundleProj hW.1 G.bundle).left
              (stackFiniteLocallyFree_pullback w.left hE.M₁)))
          (a : StackOver.Hom (bundleTotalSpace G.bundleFinite.1 I.bundle)
            (bundleTotalSpace hW.1 L.bundle))
          (pa : IsProperMorphismDMStacks I.bundleFinite L.bundleFinite a),
          (n.left.vcomp G.deformation.parameter = L.deformation.parameter ∧
            Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
              (F := L.deformation.total.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
              (n.left.vcomp G.deformation.projection.left)
              (L.deformation.projection.left.vcomp (bundleProj hM.1 hE.V₁).left)) ∧
            IsTwoCartesian n₀.left
              (L.deformation.zero.inclusionOver L.deformation.total).left
              (G.deformation.zero.inclusionOver G.deformation.total).left n.left ∧
            IsTwoCartesian n₀.left L.embed.left G.embed.left pr.left ∧
            IsFlatMorphismDMStacks n.left ∧
            IsPureRelativeDimensionDMStacks n.left r₁ ∧
            IsFlatMorphismDMStacks pr.left ∧
            IsPureRelativeDimensionDMStacks pr.left r₁ ∧
            Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
              (F := (bundleTotalSpace hW.1 L.bundle).X.toSchPseudofunctor)
              (G := W.X.toSchPseudofunctor))
              (pr.left.vcomp (bundleProj hW.1 G.bundle).left)
              (bundleProj hW.1 L.bundle).left)) ∧
          (HodgeAtoms.Stack.IsClosedImmersion i.left ∧
            Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
              (F := (bundleTotalSpace hW.1 G.bundle).X.toSchPseudofunctor)
              (G := W.X.toSchPseudofunctor))
              (i.left.vcomp (bundleProj hW.1 hE''.V₁).left) (bundleProj hW.1 G.bundle).left) ∧
            a.left.IsFiberwiseEquiv ∧
            Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
              (F := (bundleTotalSpace G.bundleFinite.1 I.bundle).X.toSchPseudofunctor)
              (G := W.X.toSchPseudofunctor))
              (a.left.vcomp (bundleProj hW.1 L.bundle).left)
              ((bundleProj G.bundleFinite.1 I.bundle).left.vcomp (bundleProj hW.1 G.bundle).left))) ∧
          ∀ d : ℤ, d = b + (r₀ : ℤ) →
            chowProperPushforward k d L.coneFinite L.bundleFinite L.embed L.embedProper
                (stackDeformationSpecialization L.deformation hE.bundle_geometry.1
                  L.deformationFinite L.parameterFlat L.openFlat L.openDim d
                  (closedSubstackFundamentalChowClass V hE.bundle_geometry.1 cone d)) =
              chowProperPushforward k d I.bundleFinite L.bundleFinite a pa
                (chowProperPushforward k d I.coneFinite I.bundleFinite I.embed I.embedProper
                  (stackDeformationSpecialization I.deformation hE''.bundle_geometry.1
                    I.deformationFinite I.parameterFlat I.openFlat I.openDim d
                    (closedSubstackFundamentalChowClass V'' hE''.bundle_geometry.1 cone'' d))) := by
  intro f g zero iso ses compat
  obtain ⟨κ, k₀, k₁, A₀, e₀, h₀, crit⟩ := coneSpecialization_normalizedInput hM hB p E hE
  obtain ⟨κ', k₀', k₁', A₁, e₁, h₁, crit'⟩ := coneSpecialization_normalizedInput hW hB q E'' hE''
  obtain ⟨ν, G, hG, H⟩ := coneSpecialization_nestedFamily hW hM hB w p q closed e E hE E'' hE''
    κ k₀ k₁ A₀ crit κ' k₀' k₁' A₁ crit' N hN P «ε» f g zero iso ses compat
  refine ⟨ν, G, hG, ?_⟩
  intro V V'' orig orig' total z hz
  obtain ⟨L, n, n₀, pr, i, I, a, pa, hL, hi, charts⟩ := H z hz
  refine ⟨L, n, n₀, pr, i, I, a, pa, hL, hi, ?_⟩
  intro d hd
  have hleft : closedSubstackFundamentalChowClass V hE.bundle_geometry.1 orig d =
      closedSubstackFundamentalChowClass V hE.bundle_geometry.1 A₀ d := e₀ d hd
  have hright : closedSubstackFundamentalChowClass V'' hE''.bundle_geometry.1 orig' d =
      closedSubstackFundamentalChowClass V'' hE''.bundle_geometry.1 A₁ d := e₁ d hd
  rw [hleft, hright]
  by_cases hn : 0 ≤ d
  · have pure : ∀ x : GeometricPoint (A₀.toStackOver V).X, HasDimensionAt (A₀.toStackOver V) x d :=
      hd.symm ▸ h₀
    have pure' : ∀ x : GeometricPoint (A₁.toStackOver V'').X, HasDimensionAt (A₁.toStackOver V'') x d :=
      hd.symm ▸ h₁
    obtain ⟨F, hF, dimF, flatF⟩ := coneSpecialization_flatClosure L.deformation hE.bundle_geometry.1
      L.deformationFinite L.parameterFlat L.openFlat L.openDim A₀ d hn pure
    obtain ⟨J, hJ, dimJ, flatJ⟩ := coneSpecialization_flatClosure I.deformation hE''.bundle_geometry.1
      I.deformationFinite I.parameterFlat I.openFlat I.openDim A₁ d hn pure'
    obtain ⟨B₀, hpre, him, hclass⟩ := coneSpecialization_imageClass I.coneFinite I.bundleFinite L.bundleFinite
      I.embed I.embedClosed I.embedProper a hi.2.2.1 pa
      (J.inverseImage (I.deformation.zero.inclusionOver I.deformation.total).left)
    let N' := bundleTotalSpace hW.1 L.bundle
    let z' : StackOver.Hom (I.deformation.zero.toStackOver I.deformation.total) N' :=
      @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of k)))) _
        (I.deformation.zero.toStackOver I.deformation.total).toOver
        (bundleTotalSpace G.bundleFinite.1 I.bundle).toOver N'.toOver I.embed a
    have hac : HodgeAtoms.Stack.IsClosedImmersion a.left :=
      (isClosedImmersion_iff_isRepresentableWith _).mpr
        (isRepresentableWith_of_iso (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) a.left)
          ((isClosedImmersion_iff_isRepresentableWith _).mp
            (HodgeAtoms.Stack.IsClosedImmersion.precomp_fiberwiseEquiv a.left hi.2.2.1 _ (isClosedImmersion_id N'.X))))
    have hzc : HodgeAtoms.Stack.IsClosedImmersion z'.left :=
      closedImmersionCompositionOnStacks _ _ I.embedClosed hac
    obtain ⟨M', hM', U, hU, τ, het, cover, R, dom, alg, ft, I', J', le, σ, δ, fs, fd,
      α, β, ha, hb, A, A', π, π', sur, sur', ker, ker', q', hV, sm, gi, ou, ov, fu, fv, hq, r, hr, hR, diag, changeBase⟩ := charts d hd hn
    have both := fun m => coneSpecialization_polynomialDiagrams L.deformation I.deformation
      A₀ A₁ L.embed.left z'.left (I' m) (J' m) (le m) (α m) (β m) (ha m) (hb m)
      (π m) (π' m) (sur m) (sur' m) (ker m) (ker' m) ((schemeStackMap (q' m)).vcomp (τ m))
      (diag m).1 (diag m).2
    obtain ⟨str, hstr, t, ht, Z, sat, lft, rgt, ovlp⟩ :=
      coneSpecialization_localFamily L.deformation I.deformation A₀ A₁ L.embed.left z'.left
        U τ R I' J' le σ δ α β ha hb A A' π π' sur sur' ker ker' q' (fun m => (both m).1) (fun m => (both m).2) changeBase
    have atlas := coneSpecialization_pointAtlas L.deformation I.deformation L.deformationFinite
      I.deformationFinite A₀ A₁ F J hF flatF hJ flatJ N' L.bundleFinite L.embed z'
      L.embedClosed hzc L.coneFinite L.embedProper B₀ hpre him d hn U _ τ het cover q' r R hR
      I' J' le A A' π π' sur sur' ker ker' str t Z sat lft rgt ovlp
    rw [stackDeformationSpecialization_closedSubstack_of_flat L.deformation hE.bundle_geometry.1
          L.deformationFinite L.coneFinite L.parameterFlat L.openFlat L.openDim d hn A₀ F hF dimF flatF,
        stackDeformationSpecialization_closedSubstack_of_flat I.deformation hE''.bundle_geometry.1
          I.deformationFinite I.coneFinite I.parameterFlat I.openFlat I.openDim d hn A₁ J hJ dimJ flatJ]
    exact (regularSpecialization_markedProductClass (L.deformation.zero.toStackOver L.deformation.total) _ L.coneFinite L.bundleFinite L.embed
      L.embedClosed L.embedProper _ B₀ d hn atlas).trans (hclass d)
  · have := rationalChowGroup_subsingleton_of_neg (bundleTotalSpace hW.1 L.bundle).X d (lt_of_not_ge hn)
    exact Subsingleton.elim _ _

end HodgeAtoms
