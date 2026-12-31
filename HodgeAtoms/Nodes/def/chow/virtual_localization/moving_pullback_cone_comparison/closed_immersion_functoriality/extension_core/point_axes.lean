module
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
/-- At one point of the sum bundle, compatible frames and their equations give
a common polynomial chart with the prescribed two deformations and overlap data. -/
theorem coneSpecialization_pointAxes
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
    ∀ (A : RelativeConeEmbeddingChart p.left) (_ : IsAffine A.U) (_ : IsAffine A.P)
      (_ : AlgebraicGeometry.IsIntegral A.P) (s : A.P ⟶ Spec (.of k))
      (_ : A.toTarget.vcomp B.toBase = schemeStackMap s) (_ : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s)
      (x : A.U) (_ : StackPoints.ofScheme A.toSource x = stackPointsMap w.left η₀)
      (Z : Scheme.{0}) (_ : IsAffine Z) (t : StackInGroupoids.Hom (schemeStack Z) W.X)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
      (jZ : Z ⟶ A.U) (hjZ : AlgebraicGeometry.IsClosedImmersion jZ)
      (hcZ : AlgebraicGeometry.IsClosedImmersion (jZ ≫ A.i))
      (sZ : (schemeStack A.P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (hsZ : IsRepresentableWith (HoldsViaSome @Smooth) sZ)
      (ov : Stack.ofPresheafHom (yoneda.map (jZ ≫ A.i)) ≫ sZ ≅ t ≫ q.left),
    let V₂ : RelativeConeEmbeddingChart q.left := ⟨Z,t,ht,A.P,sZ,hsZ,jZ ≫ A.i,hcZ,ov⟩
    letI := A.isClosedImmersion
    ∀ (aZ : (map w.left).obj V₂.point ⟶ A.point) (_hbase : aZ.base = jZ)
      (hc : AlgebraicGeometry.IsClosedImmersion aZ.base)
      (htm : Nonempty (IsTerminal (CostructuredArrow.mk aZ)))
      (_ : IsTwoCartesian t (schemeStackMap jZ) w.left A.toSource)
      (sm : IsRepresentableWith (HoldsViaSome @Smooth) A.toSource)
      (n l : ℕ) (α : Fin n → Γ(A.P, ⊤)) (β : Fin l → Γ(A.P, ⊤))
      (b₀ : Module.Basis (Fin n) Γ(A.U, ⊤) (hE.M₁.carrier.val.obj (op A.point)))
      (b₁ : Module.Basis (Fin n) Γ(Z, ⊤) (Q.carrier.val.obj (op V₂.point)))
      (c₀ : Module.Basis (Fin l) Γ(Z, ⊤) (U.carrier.val.obj (op V₂.point)))
      (a₁ : Module.Basis (Fin n ⊕ Fin l) Γ(Z, ⊤) (hE''.M₁.carrier.val.obj (op V₂.point)))
      (v : Fin n → Γ(A.i.ker.sheaf, ⊤)) (t₂ : Fin n ⊕ Fin l → Γ((jZ ≫ A.i).ker.sheaf, ⊤))
      (v₂ : Fin l → Γ(aZ.base.ker.sheaf, ⊤)) (θ : Fin l → Γ((N.pullback V₂.point).dual.obj, ⊤)),
    let C : ClosedBaseChangeChart w.left := ⟨A.U,A.toSource,V₂.point,aZ,hc,htm⟩
    let idx := (finSumFinEquiv (m := n) (n := l)).symm
    let w₁ := fun i => Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.inv ⊤
      (A.i.pullbackSections A.i.ker.sheaf ⊤ (v i))
    let w₂ := fun i => Scheme.Modules.Hom.app V₂.i.conormalObjIsoPullbackKer.inv ⊤
      (V₂.i.pullbackSections V₂.i.ker.sheaf ⊤ (t₂ (idx i)))
    A.i.ker.ideal ⟨⊤, isAffineOpen_top A.P⟩ = Ideal.span (Set.range α) →
    (jZ ≫ A.i).ker.ideal ⟨⊤, isAffineOpen_top A.P⟩ = Ideal.span (Set.range (Sum.elim α β)) →
    (∀ i, A.i.ker.sheafι.app ⊤ (v i) = α i) →
    (∀ i, V₂.i.ker.sheafι.app ⊤ (t₂ i) = Sum.elim α β i) →
    (∀ i, aZ.base.ker.sheafι.app ⊤ (v₂ i) = A.i.appTop (β i)) →
    (∀ i, (ν.map C sm).app ⊤ (θ i) = -(Scheme.Modules.Hom.app aZ.base.conormalObjIsoPullbackKer.inv ⊤
      (aZ.base.pullbackSections aZ.base.ker.sheaf ⊤ (v₂ i)))) →
    (∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w.left hE.M₁)).app (op V₂.point) (b₁ i) =
      hE.M₁.carrier.val.map aZ.op (b₀ i)) →
    (∀ {z : W.X.toSchPseudofunctor.CoGrothendieck} (g : z ⟶ V₂.point),
      (∀ i, p'.val.app (op z) (hE''.M₁.carrier.val.map g.op (a₁ (.inl i))) = Q.carrier.val.map g.op (b₁ i)) ∧
      ∀ i, hE''.M₁.carrier.val.map g.op (a₁ (.inr i)) = j.val.app (op z) (U.carrier.val.map g.op (c₀ i))) →
    (∀ i h,
      let u := ((Scheme.Modules.pullbackId Z).hom.app (N.pullback V₂.point).obj).app ⊤
          ((N.pullbackIso V₂.point).hom.app (op (Over.mk (𝟙 V₂.point))) (c₀ h))
      (verticalEvaluation (N.pullback V₂.point) u).app ⊤ (θ i) = if i = h then (1 : Γ(Z, ⊤)) else 0) →
    IsConormalFrame hM.1 hB.1 E.presentation (E.resolution.d (-1) 0)
      ((DerivedCategory.Q.mapIso κ).hom ≫ E.morphism) hE.M₁ hE.dualIso₁ A (fun i => w₁ i) (fun i => b₀ i) →
    (∃ (atlas : SmoothAtlas B.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf A.U)
      (diff : A.i.conormal.obj ⟶ Ω.obj),
      IsChartCotangentDifferential hB.1 atlas A Ω.obj diff ∧
    ∀ (z : M.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ A.point) [IsAffine z.base],
      let T := Over.mk (A.pointBase ψ)
      let O := (ringCatSheaf (StackBigFlatSite.structureSheaf M.X.toSchPseudofunctor M.X.isGroupoid)).obj.obj (op z)
      let F := fun u : Fin (n) → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
        (show hE.M₁.carrier.val.obj (op z) from hE.M₁.carrier.val.map ψ.op (b₀ i))
      ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj Ω.obj ⟶ (MonoidalCategory.tensorUnit (C := T.left.Modules)),
        hE.δ.val.app (op z) b = F (fun i =>
          ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
            (T.hom.pullbackSections A.i.conormal.obj ⊤ (w₁ i)))) →
    IsConormalFrame hW.1 hB.1 E''.presentation (E''.resolution.d (-1) 0)
      ((DerivedCategory.Q.mapIso κ'').hom ≫ E''.morphism) hE''.M₁ hE''.dualIso₁ V₂ (fun i => w₂ i) (fun i => a₁ (idx i)) →
    (∃ (atlas : SmoothAtlas B.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf V₂.U)
      (diff : V₂.i.conormal.obj ⟶ Ω.obj),
      IsChartCotangentDifferential hB.1 atlas V₂ Ω.obj diff ∧
    ∀ (z : W.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ V₂.point) [IsAffine z.base],
      let T := Over.mk (V₂.pointBase ψ)
      let O := (ringCatSheaf (StackBigFlatSite.structureSheaf W.X.toSchPseudofunctor W.X.isGroupoid)).obj.obj (op z)
      let F := fun u : Fin (n+l) → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
        (show hE''.M₁.carrier.val.obj (op z) from hE''.M₁.carrier.val.map ψ.op (a₁ (idx i)))
      ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj Ω.obj ⟶ (MonoidalCategory.tensorUnit (C := T.left.Modules)),
        hE''.δ.val.app (op z) b = F (fun i =>
          ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
            (T.hom.pullbackSections V₂.i.conormal.obj ⊤ (w₂ i)))) →
    (∀ [Algebra k Γ(A.P, ⊤)] (_ : ∀ x, algebraMap k Γ(A.P, ⊤) x = s.appTop ((Scheme.ΓSpecIso (.of k)).inv x)),
     let I := RingHom.ker A.i.appTop.hom
     let J := RingHom.ker (jZ ≫ A.i).appTop.hom
     ∀ (e : Γ(A.P, ⊤) ⧸ J ≃+* Γ(Z, ⊤)) (_ : ∀ x, e (Ideal.Quotient.mk J x) = (jZ ≫ A.i).appTop x)
       (u : Fin n ⊕ Fin l → C₀.carrier.val.obj (op V₂.point))
       (_ : ∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op V₂.point) (u (.inl i)) = b₁ i ∧
         (stackFiniteLocallyFree_biprod_snd Q U).val.app (op V₂.point) (u (.inl i)) = 0)
       (_ : ∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op V₂.point) (u (.inr i)) = 0 ∧
         (stackFiniteLocallyFree_biprod_snd Q U).val.app (op V₂.point) (u (.inr i)) = c₀ i)
       (τ : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (Fin n ⊕ Fin l)
          (Γ(A.P, ⊤) ⧸ J))))) L.bundle.total)
       (aτ : (map L.bundle.proj).obj (schemePointObject τ) ⟶ V₂.point)
       (_ : aτ.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Z.isoSpec.inv))
       (_ : ∀ {x : W.X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
        (γ : x ⟶ (map L.bundle.proj).obj (schemePointObject τ)),
        C₀.carrier.val.map γ.op (L.bundle.universal.1 (op (schemePointObject τ))) =
          -(∑ i, γ.base.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) •
            (show C₀.carrier.val.obj (op x) from C₀.carrier.val.map (γ ≫ aτ).op (u i)))),
        coneSpecialization_overlapData (k := k) hM.1 hW.1 hB.1 E.presentation Pres E.morphism w.left hE.M₁ hE.dualIso₁ N ν L.bundle A I J α β τ) →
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
  intro Q U Pres V C₀ ν z hz ξ hξ lam hlaws L L' eqL hlam G D η hη j p' h i bproj hi sq hip hic hbp hbc smb hh cell hcell I a hzc hap hac hI point η₀
    A au ap hpA s es hsA x hxA Z aZf t htZ jZ hjZ hcZ sZ hsZ ov V₂ aZ hbase hc htZ' cartZ sm
    n₁ l₁ α β b₀ b₁ c₀ a₁ v t₂ v₂ θ C idx w₁ w₂ gen₁ gen₂ ev et ev₂ hν hb₁ hn₁ hθ frame tan frame₂ tan₂ overlap
  have fstAxis := coneSpecialization_firstBundle (d := r₁ + c) (w := w) (z := z) (hF := hW) hM hB p E hE (DerivedCategory.Q.mapIso κ)
      cone crit hz ν ξ hξ lam hlaws
  have sndAxis := @coneSpecialization_secondPolynomial k _ W hW.1 c (r₁+c) r₁ Q U G.bundle G.bundleFinite L.bundle
      hE''.M₁ hE''.V₁ D η hη j p' h i bproj hi sq hip hic hbp hbc smb hh cell hcell I a hzc hap hac hI
  have := A.isClosedImmersion
  have : IsAffine V₂.U := aZf
  have : IsAffine V₂.P := ap
  have : IsAffine V₂.point.base := aZf
  have : IsAffine A.point.base := au
  have : IsDomain Γ(A.P, ⊤) := inferInstance
  refine (coneSpecialization_ambientRing A.P s (b + (r₀ : ℤ)).toNat).elim fun alg zz =>
    zz.elim fun halg zz => zz.elim fun hsm zz => zz.elim fun hft zz => zz.elim fun hd' hpure => ?_
  let I₀ := RingHom.ker A.i.appTop.hom
  let J₀ := RingHom.ker (jZ ≫ A.i).appTop.hom
  refine (coneSpecialization_ambientQuotients A.i jZ α (Sum.elim α β) (fun _ => rfl) gen₁ gen₂).elim fun le zz =>
    zz.elim fun hI₀ zz => zz.elim fun hJ₀ zz => zz.elim fun hsum zz => zz.elim fun _ zz =>
    zz.elim fun e₀ zz => zz.elim fun e₁ zz => zz.elim fun he₀ zz => zz.elim fun he₁ hlink => ?_
  refine (coneSpecialization_sumBasis Q U V₂.point b₁ c₀).elim fun basis zz =>
    zz.elim fun hl₁ zz => zz.elim fun hr₁ split => ?_
  refine (coneSpecialization_polynomialTerminal L.bundle t htZ e₁ basis).elim fun isoh zz =>
    zz.elim fun τ zz => zz.elim fun sqτ zz => zz.elim fun hτ zz => zz.elim fun _ zz =>
    zz.elim fun kτ zz => zz.elim fun hkτ zz => zz.elim fun termτ evτ => ?_
  have : IsIso (Spec.map (CommRingCat.ofHom e₁.symm.toRingHom) ≫ Z.isoSpec.inv) := isoh
  have cover := coneSpecialization_pointCover cartZ sqτ point hxA
  refine ⟨A,ap,inferInstance,alg,hft,hsm,s,es,hsA,halg,hd',hpure,I₀,J₀,le,n₁,l₁,α,β,hI₀,hJ₀,τ,hτ,cover,?_,?_,?_⟩
  · exact overlap halg e₁ he₁ basis hl₁ hr₁ τ kτ hkτ evτ
  · refine tan.elim fun atB zz => zz.elim fun Ω zz => zz.elim fun diff zz => zz.elim fun hd tan₀ => ?_
    have link : ∀ x, aZ.base.appTop (e₀ (Ideal.Quotient.mk I₀ x)) = e₁ (Ideal.Quotient.mk J₀ x) := by
      rw [hbase]; exact hlink
    have first := fstAxis A V₂.point aZ hc htZ' sm n₁ l₁ I₀ J₀ α β rfl hI₀ e₀ e₁ he₀ link b₀ b₁ c₀ basis
      v v₂ θ ev ev₂ hν hb₁ hl₁ hr₁ hθ frame atB Ω diff hd tan₀ L L' eqL hlam t rfl τ kτ hkτ termτ evτ
    exact first
  · refine tan₂.elim fun atB zz => zz.elim fun Ω zz => zz.elim fun diff zz => zz.elim fun hd tan₀ => ?_
    intro φ hφ hgen
    have axis := sndAxis (B := J₀.AssociatedGraded) (S := Γ(A.P, ⊤) ⧸ J₀) (σ := Fin n₁) (δ := Fin l₁) (Z := Z)
      t htZ e₁ τ kτ termτ hkτ b₁ c₀ basis a₁ hn₁ evτ split cone'' φ
    have cut := coneSpecialization_polynomialCut hW hB q E'' hE'' (DerivedCategory.Q.mapIso κ'') cone'' crit''
      V₂ (n₁+l₁) (fun i => Scheme.Modules.Hom.app V₂.i.conormalObjIsoPullbackKer.inv ⊤
        (V₂.i.pullbackSections V₂.i.ker.sheaf ⊤ (t₂ (finSumFinEquiv.symm i)))) finSumFinEquiv.symm a₁ frame₂ J₀ (V₂.i.ker_appTop_eq_ideal_ker).symm (Sum.elim α β)
      hsum atB e₁ he₁ t₂ et (fun _ => rfl) Ω diff hd tan₀ φ hφ hgen
    refine (axis cut).elim fun u zz => zz.elim fun hu zz => zz.elim fun r zz => zz.elim fun hr zz =>
      zz.elim fun p₀ zz => zz.elim fun hp₀ zz => zz.elim fun hpar zz => zz.elim fun hCE zz =>
      zz.elim fun c zz => zz.elim fun g zz => zz.elim fun hg zz => zz.elim fun hcart zz =>
      zz.elim fun hc₀ rest => ?_
    exact ⟨u,hu,r,hr,p₀,hp₀,hpar,hCE,c,g,hg,hcart,fun x => hc₀ (Ideal.Quotient.mk J₀ x),rest⟩

end HodgeAtoms
