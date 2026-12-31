module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adapted_frames
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.ready_overlap
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.point_axes
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data
public import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding
import HodgeAtoms.Nodes.def.chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api
public import HodgeAtoms.Nodes.Concepts.normal_cone_embedding_in_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.def.chow.deformation_special_fibre.affine
public import HodgeAtoms.Nodes.def.chow.extended_rees_algebra
public import HodgeAtoms.Nodes.def.chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.def.chow.stack_deformation_space
public import HodgeAtoms.Nodes.def.stack_layer.stack_points_map
public import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import TauCeti.RingTheory.ReesAlgebra.Extended
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_bundle
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_polynomial
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_cut
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.sum_basis
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.ambient_quotients
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.point_cover
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.ambient_ring
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.normalized_input
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.vertical_conormal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.framed_atlas
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_tower
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.standard_embedding
import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open TauCeti.SheafOfModules (ringCatSheaf)


set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
set_option cleanup.letToHave false

open Opposite TopologicalSpace Order

open scoped Classical

open scoped AlgebraicGeometry
open Ideal.extendedReesAlgebra HodgeAtoms.extendedReesAlgebra

open TauCeti.AlgebraicGeometry.Spaces CochainComplex DerivedCategory HomologicalComplex CategoryTheory.Limits
-- Module over sections on the big site and Category (Over Z₀) require unfolding the chart.
set_option backward.isDefEq.respectTransparency false in
/-- The paired representatives of the conormal sections and their ambient differentials
supply the overlap comparisons in the common polynomial chart of both deformations. -/
theorem coneSpecialization_pointOverlap
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
      (cone : ClosedSubstack hE.V₁.total)
      (crit : ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → hE.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hM.1 hB.1 E.presentation (E.resolution.d (-1) 0) (DerivedCategory.Q.map κ.hom ≫ E.morphism) hE.M₁ hE.dualIso₁ c w s)
        (_ : ∀ x : M.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : hE.V₁.total.toSchPseudofunctor.CoGrothendieck),
        cone.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve hE.δ Good ((Pseudofunctor.CoGrothendieck.map hE.V₁.proj).obj y) (hE.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base)
      (κ'' : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E''.resolution.d (-1) 0) (by decide) ≅ E''.resolution)
      (cone'' : ClosedSubstack hE''.V₁.total)
      (crit'' : ∀ (Good : ∀ (c : RelativeConeEmbeddingChart q.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → hE''.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hW.1 hB.1 E''.presentation (E''.resolution.d (-1) 0) (DerivedCategory.Q.map κ''.hom ≫ E''.morphism) hE''.M₁ hE''.dualIso₁ c w s)
        (_ : ∀ x : W.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : hE''.V₁.total.toSchPseudofunctor.CoGrothendieck),
        cone''.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve hE''.δ Good ((Pseudofunctor.CoGrothendieck.map hE''.V₁.proj).obj y) (hE''.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base)
    (N : StackFiniteLocallyFreeModule W.X) :
  let Q := stackFiniteLocallyFree_pullback w.left hE.M₁
  let U := stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N
  let Pres : GlobalTwoTermPresentation M.X hM.1 (DerivedCategory.Q.obj E.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
      E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  let V := bundleTotalSpace hM.1 hE.V₁
  let C₀ := stackFiniteLocallyFree_biprod Q U
  ∀ (ν : StackConormalSurjection w.left N)
    (z : StackOver.Hom W V) (hz : z.left = w.left.vcomp hE.V₁.zero)
    (ξ : StackConormalSurjection hE.V₁.zero hE.M₁) (_hξ : BundleVerticalConormal hE.V₁ ξ)
    (lam : StackConormalSurjection z.left C₀)
      (_ : ∀ (A : ClosedBaseChangeChart z.left) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      let e : map z.left = map w.left ⋙ map hE.V₁.zero :=
        (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w.left hE.V₁.zero)
      let m := eqToHom (Functor.congr_obj e A.u).symm ≫ A.arrow
      let n := eqToHom (Functor.congr_obj ((Pseudofunctor.CoGrothendieck.map_comp_eq hE.V₁.zero hE.V₁.proj).symm.trans
        ((congrArg map hE.V₁.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))) ((map w.left).obj A.u)).symm ≫
        (map hE.V₁.proj).map m
      let X := (stackFiniteLocallyFree_pullback w.left hE.M₁).pullback A.u
      let Y := (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N).pullback A.u
      (∀ (C : ClosedBaseChangeChart hE.V₁.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (a : (map w.left).obj A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t)
        (_ : (map hE.V₁.zero).map a ≫ C.arrow = m ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ C.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans hE.M₁ a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq) ∧
      (∀ (B : ClosedBaseChangeChart w.left) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : A.u ⟶ B.u) (b : (map hE.V₁.proj).obj (schemePointObject A.t) ⟶ schemePointObject B.t)
        (_ : (map w.left).map a ≫ B.arrow = n ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ B.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ν.map B hB) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq))
    (L : NormalConeEmbeddingInBundle z hW (r₁ + c) C₀)
    (L' : NormalConeEmbeddingInBundle z hW (r₁ + c) (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) C₀))
    (_ : HEq L L')
    (_ : L'.IsInducedBy (𝟙 V.X.toSchPseudofunctor)
        (λ_ (show W.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from z.left) ≪≫
         (ρ_ (show W.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from z.left)).symm) lam)
    (G : NormalConeEmbeddingInBundle w hW c U)
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r₁ Q)
    (η : StackConormalSurjection D.zero Q) (_ : BundleVerticalConormal D η)
    (j : U.carrier ⟶ hE''.M₁.carrier) (p' : hE''.M₁.carrier ⟶ Q.carrier) (_hι : j ≫ p' = 0)
    (i : StackOver.Hom (bundleTotalSpace hW.1 G.bundle) (bundleTotalSpace hW.1 hE''.V₁))
    (bproj : StackInGroupoids.Hom hE''.V₁.total D.total)
    (_hw : Stack.IsClosedImmersion i.left) (_cart : IsTwoCartesian G.bundle.proj i.left D.zero bproj)
    (_hwv : i.left.vcomp hE''.V₁.proj = G.bundle.proj)
    (_hin : ∀ x : G.bundle.total.toSchPseudofunctor.CoGrothendieck,
      HEq (hE''.V₁.universal.1 (op ((map i.left).obj x)))
        (j.val.app (op ((map G.bundle.proj).obj x)) (G.bundle.universal.1 (op x))))
    (_hpd : bproj.vcomp D.proj = hE''.V₁.proj)
    (_hout : ∀ y : hE''.V₁.total.toSchPseudofunctor.CoGrothendieck,
      HEq (D.universal.1 (op ((map bproj).obj y)))
        (p'.val.app (op ((map hE''.V₁.proj).obj y)) (hE''.V₁.universal.1 (op y))))
    (_sp : IsRepresentableWith (HoldsViaSome @Smooth) bproj)
    (h : (G.bundle.proj.vcomp D.zero).vcomp D.proj = (i.left.vcomp bproj).vcomp D.proj)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := G.bundle.total.toSchPseudofunctor) (G := D.total.toSchPseudofunctor))
          (G.bundle.proj.vcomp D.zero) (i.left.vcomp bproj))
    (_hc : ∀ (T : Scheme) (y : G.bundle.total.toSchPseudofunctor.obj ⟨op T⟩),
        (D.proj.app ⟨op T⟩).toFunctor.map (cellAt cell.hom ⟨op T⟩ y) =
          cellAt (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := G.bundle.total.toSchPseudofunctor) (G := W.X.toSchPseudofunctor)) _ _ h).hom ⟨op T⟩ y)
    (I₂ : NormalConeEmbeddingInBundle i G.bundleFinite r₁ (stackFiniteLocallyFree_pullback G.bundle.proj Q))
    (a : StackInGroupoids.Hom I₂.bundle.total L.bundle.total)
    (_he : Stack.IsClosedImmersion (I₂.embed.left.vcomp a))
    (_hp : a.vcomp L.bundle.proj = I₂.bundle.proj.vcomp G.bundle.proj)
    (_pr : ∀ x : I₂.bundle.total.toSchPseudofunctor.CoGrothendieck,
        let y := (map a).obj x
        let t := op ((map L.bundle.proj).obj y)
        HEq (((stackFiniteLocallyFree_biprod_fst Q U).val.app t)
          (L.bundle.universal.1 (op y))) (I₂.bundle.universal.1 (op x)) ∧
        HEq (((stackFiniteLocallyFree_biprod_snd Q U).val.app t)
          (L.bundle.universal.1 (op y))) (G.bundle.universal.1 (op ((map I₂.bundle.proj).obj x))))
    (_ind : I₂.IsInducedBy bproj cell η)
    (point : StackPoints L.bundle.total),
    let η₀ := stackPointsMap L.bundle.proj point
    ConeSpecializationAdaptedFrames hW hM hB w p q E hE E'' hE'' κ κ'' N ν j p' η₀ →
      ∃ (W : RelativeConeEmbeddingChart p.left) (_ : IsAffine W.P)
        (_ : IsDomain Γ(W.P, ⊤)) (_ : Algebra k Γ(W.P, ⊤))
        (_ : Algebra.FiniteType k Γ(W.P, ⊤)) (_ : Algebra.Smooth k Γ(W.P, ⊤))
        (q : W.P ⟶ Spec (.of k)) (_ : W.toTarget.vcomp B.toBase = schemeStackMap q)
        (_ : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat q)
        (_ : ∀ x, algebraMap k Γ(W.P, ⊤) x = q.appTop ((Scheme.ΓSpecIso (.of k)).inv x))
        (_ : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat (Spec.map (CommRingCat.ofHom (algebraMap k Γ(W.P, ⊤)))))
        (_ : TauCeti.IsPureDimensional (b + (r₀ : ℤ)).toNat (PrimeSpectrum Γ(W.P, ⊤)))
        (I J : Ideal Γ(W.P, ⊤)) (_ : I ≤ J) (n l : ℕ)
        (α : Fin n → Γ(W.P, ⊤)) (β : Fin l → Γ(W.P, ⊤))
        (_ : I = Ideal.span (Set.range α)) (_ : J = I ⊔ Ideal.span (Set.range β))
        (τ : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (Fin n ⊕ Fin l)
          (Γ(W.P, ⊤) ⧸ J))))) L.bundle.total),
        IsRepresentableWith (HoldsViaSome @Etale) τ ∧
        (∃ x, StackPoints.ofScheme τ x = point) ∧
        coneSpecialization_overlapData (k := k) hM.1 hW.1 hB.1 E.presentation Pres E.morphism w.left hE.M₁ hE.dualIso₁ N ν L.bundle W I J α β τ ∧
        let b := τ
        let R := Γ(W.P, ⊤)
        let σ := Fin n
        let δ := Fin l
        let G := CommRingCat.of I.AssociatedGraded
        let G' := CommRingCat.of J.AssociatedGraded
        let π := (toAssociatedGraded I).toRingHom
        let π' := (toAssociatedGraded J).toRingHom
        let P := MvPolynomial σ (R ⧸ I)
        let Q := MvPolynomial (σ ⊕ δ) (R ⧸ J)
        let c₀ := (MvPolynomial.C (σ := σ)).comp (Ideal.Quotient.mk I)
        let c₁ := (MvPolynomial.C (σ := σ ⊕ δ)).comp (Ideal.Quotient.mk J)
        let K : Ideal P := J.map c₀ ⊔ Ideal.span (Set.range MvPolynomial.X)
        let K' : Ideal Q := Ideal.span (Set.range (fun i : σ => MvPolynomial.X (.inl i)))
        let chart := fun {W V : StackOver (Spec (.of k))} {w : StackOver.Hom W V}
          (D : StackDeformationSpace w) (CE : ClosedSubstack V.X)
          {A : Type} [CommRing A] (R : Type) [CommRing R] (J : Ideal R) (f : R →+* A) {Q : Type} [CommRing Q]
          (a : StackInGroupoids.Hom D.zero.toStack L.bundle.total)
          (b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) L.bundle.total)
          (coord : (Q →+* J.AssociatedGraded) → Prop) =>
        let H := extendedReesAlgebra J
        let t := param J
        let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
        let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
        ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
          (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
          (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
          (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
          (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of k))))
          (_ : u.vcomp D.parameter = schemeStackMap p)
          (_ : p.appTop (AffineSpace.coord (Spec (.of k)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
          (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
            CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
              ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
          ∃ (c : Q →+* J.AssociatedGraded)
            (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
            (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
              (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
            (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) a b),
              coord c
        (∀ f : P →+* G, (∀ a, f (c₀ a) = π (algebraMap R _ a)) →
          (∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z) →
          chart L.deformation cone (A := G) P K f L.embed.left b (fun c =>
            (∀ a, c (c₁ a) = algebraMap P K.AssociatedGraded (c₀ a)) ∧
            (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
              Ideal.AssociatedGraded.mk K 1 ⟨MvPolynomial.X i, h⟩) ∧
            (∀ j : δ, ∃ h, c (MvPolynomial.X (.inr j)) =
              Ideal.AssociatedGraded.mk K 1 ⟨c₀ (β j), h⟩))) ∧
        (∀ g : Q →+* G', (∀ a, g (c₁ a) = π' (algebraMap R _ a)) →
          (∀ i z, tInv J * z = algebraMap R _ (Sum.elim α β i) → g (MvPolynomial.X i) = π' z) →
          chart I₂.deformation cone'' (A := G') Q K' g (I₂.embed.left.vcomp a) b (fun c =>
            (∀ a, c (c₁ a) = algebraMap Q K'.AssociatedGraded (c₁ a)) ∧
            (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
              Ideal.AssociatedGraded.mk K' 1 ⟨MvPolynomial.X (.inl i), h⟩) ∧
            (∀ j : δ, c (MvPolynomial.X (.inr j)) =
              algebraMap Q K'.AssociatedGraded (MvPolynomial.X (.inr j))))) := by
  refine fun ν z hz ξ hξ lam hlaws L L' eqL hlam G D η hη j p' h i bproj hi sq hip hic hbp hbc smb hh cell hcell I a hzc hap hac hI point charts => ?_
  refine charts.out.elim fun A zz =>
    zz.elim fun au zz => zz.elim fun ap zz => zz.elim fun hpA zz =>
    zz.elim fun s zz => zz.elim fun es zz => zz.elim fun hsA zz =>
    zz.elim fun x zz => zz.elim fun hxA zz => zz.elim fun Z zz =>
    zz.elim fun aZf zz => zz.elim fun t zz => zz.elim fun htZ zz =>
    zz.elim fun jZ zz => zz.elim fun hjZ zz => zz.elim fun hcZ zz =>
    zz.elim fun sZ zz => zz.elim fun hsZ zz => zz.elim fun ov zz =>
    zz.elim fun aZ zz => zz.elim fun hbase zz => zz.elim fun hc zz =>
    zz.elim fun htZ' zz => zz.elim fun cartZ zz => zz.elim fun sm zz =>
    zz.elim fun n₁ zz => zz.elim fun l₁ zz => zz.elim fun α zz =>
    zz.elim fun β zz => zz.elim fun b₀ zz => zz.elim fun b₁ zz =>
    zz.elim fun c₀ zz => zz.elim fun a₁ zz => zz.elim fun v zz =>
    zz.elim fun t₂ zz => zz.elim fun v₂ zz => zz.elim fun θ zz =>
    zz.elim fun gen₁ zz => zz.elim fun gen₂ zz => zz.elim fun ev zz =>
    zz.elim fun et zz => zz.elim fun ev₂ zz => zz.elim fun hν zz =>
    zz.elim fun hb₁ zz => zz.elim fun hn₁ zz => zz.elim fun hθ zz =>
    zz.elim fun frame zz => zz.elim fun tan zz => zz.elim fun frame₂ zz => zz.elim fun tan₂ overlap => ?_
  let V₂ : RelativeConeEmbeddingChart q.left := ⟨Z,t,htZ,A.P,sZ,hsZ,jZ ≫ A.i,hcZ,ov⟩
  have : IsAffine V₂.point.base := aZf
  refine coneSpecialization_pointAxes hW hM hB w p q E hE E'' hE'' κ cone crit κ'' cone'' crit'' N
    ν z hz ξ hξ lam hlaws L L' eqL hlam G D η hη j p' h i bproj hi sq hip hic hbp hbc smb hh cell hcell I a hzc hap hac hI
    point A au ap hpA s es hsA x hxA Z aZf t htZ jZ hjZ hcZ sZ hsZ ov aZ hbase hc htZ' cartZ sm
    n₁ l₁ α β b₀ b₁ c₀ a₁ v t₂ v₂ θ gen₁ gen₂ ev et ev₂ hν hb₁ hn₁ hθ frame tan frame₂ tan₂ ?_
  intro alg halg
  exact coneSpecialization_readyOverlap hW hM hB w p E hE κ N ν L.bundle A s V₂.point jZ aZ hbase
    hc htZ' sm n₁ l₁ α β b₀ b₁ c₀ v v₂ θ ev ev₂ hν hb₁ hθ (fun {_} ha => overlap.out ha) halg
end HodgeAtoms
