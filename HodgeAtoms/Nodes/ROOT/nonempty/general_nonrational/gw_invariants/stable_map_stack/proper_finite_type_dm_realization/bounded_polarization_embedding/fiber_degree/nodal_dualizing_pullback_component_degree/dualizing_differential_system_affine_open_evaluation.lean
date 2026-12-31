module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart.lci_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_split_node_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_identity_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.identity_dualizing_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_chart_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_factors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_projective_ranks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.chart_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_affine_pole_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_chart_trivialization_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_affine_open_evaluation_lemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.self_etale_cotangent
import Mathlib.Algebra.Homology.Double
import Mathlib.AlgebraicGeometry.Modules.Tilde

public section

open CategoryTheory AlgebraicGeometry Opposite TensorProduct MonoidalClosed
open scoped TensorProduct MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

set_option backward.isDefEq.respectTransparency.types false in
/-- On an affine open `Spec L` of an étale chart `W` over a split node chart, the generator `n`
coming from `SplitNodeChart.exists_chartTrivialization_generator` (which uses the `dx₀ ∧ dx₁`
ordering) satisfies `x_idx • σ_B(θ(g^* n)) = -((-1)^idx) • d x_idx` after pullback to `Spec L`. -/
theorem dualizing_differential_system_affine_open_evaluation
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    [TauCeti.AlgebraicGeometry.PrestableFamily ρ]
    (A : SplitNodeChart ρ)
    {W : Scheme.{u}} (e : W ⟶ D) [Etale e] (he : ∀ x : W, e x ∈ ρ.smoothLocus)
    (g : W ⟶ A.lciChart.W) [Etale g] (hg : g ≫ A.lciChart.e = e)
    (t : SheafOfModules.free
      (R := (Spec (CommRingCat.of A.chartRing)).ringCatSheaf.over ⊤) PUnit ≅
        (SplitNodeChart.chartM A).over ⊤)
    (xc : Fin 2 → (SplitNodeChart.chartP A).CotangentSpace)
    (v : (SplitNodeChart.chartP A).Cotangent)
    (hxc :
      letI : Algebra A.ambientRing A.chartRing := (SplitNodeChart.chartP A).algebra₂
      ∀ i : Fin 2, xc i = (1 : A.chartRing) ⊗ₜ[A.ambientRing]
        KaehlerDifferential.D K A.ambientRing
          (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X i)))
    (hv : (SplitNodeChart.chartP A).cotangentComplex v =
      A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 1)) • xc 0 +
      A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 0)) • xc 1)
    (hgen : ∀ {L : Type u} [CommRing L] [Algebra K L]
      [Algebra A.chartRing L] [IsScalarTower K A.chartRing L] [Algebra.Etale A.chartRing L],
      let U := SplitNodeChart.affinePresentationChoice A
      let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
      let dP := ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)
      let CP := HomologicalComplex.double dP hRel
      let base : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) := 𝟙 _
      let δ := Spec.map (CommRingCat.ofHom (algebraMap A.chartRing L))
      let F := tilde.functor (CommRingCat.of L)
      letI : IsClosedImmersion A.lciChart.i := A.lciChart.regular.1
      letI : SmoothOfRelativeDimension A.lciChart.d A.lciChart.p := A.lciChart.smooth
      letI : Smooth A.lciChart.p :=
        SmoothOfRelativeDimension.smooth A.lciChart.d A.lciChart.p
      letI : IsOpenImmersion U.source := U.sourceOpen
      letI : IsOpenImmersion U.ambient := U.ambientOpen
      letI : IsOpenImmersion base := by
        show PresheafedSpace.IsOpenImmersion _
        infer_instance
      letI : Flat δ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
      ∀ [((Scheme.Modules.pullback A.lciChart.i).obj
          ((PresheafOfModules.sheafification (𝟙 A.lciChart.P.ringCatSheaf.obj)).obj
            (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
              (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.lciChart.p.base).homEquiv
                (Spec (CommRingCat.of K)).sheaf A.lciChart.P.sheaf).symm
                  { hom := A.lciChart.p.c }).hom))).IsQuasicoherent]
        [((A.lciChart.i.conormal.obj)).IsQuasicoherent]
        [((SheafOfModules.exteriorPower A.lciChart.W.sheaf A.lciChart.d).obj
          ((Scheme.Modules.pullback A.lciChart.i).obj
            ((PresheafOfModules.sheafification (𝟙 A.lciChart.P.ringCatSheaf.obj)).obj
              (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
                (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.lciChart.p.base).homEquiv
                  (Spec (CommRingCat.of K)).sheaf A.lciChart.P.sheaf).symm
                    { hom := A.lciChart.p.c }).hom)))).IsQuasicoherent]
        [((SheafOfModules.exteriorPower A.lciChart.W.sheaf (A.lciChart.d - 1)).obj
          A.lciChart.i.conormal.obj).IsFinitePresentation]
        [Module.FinitePresentation L ((CP.X (-1)).exteriorPower (A.lciChart.d - 1))],
        let srcTerms := affineChartCotangentFactors A.lciChart.p base U.extension
          U.ambient U.source U.overBase U.cartesian
        let eP₀ := Classical.choose (ExistsUnique.exists srcTerms.1)
        let eP₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec srcTerms.2))
        let pullbackTerm {M' : A.lciChart.W.Modules} {N' : ModuleCat.{u} A.chartRing}
            (e : (Scheme.Modules.pullback U.source).obj M' ≅ tilde N') :
            (Scheme.Modules.pullback (δ ≫ U.source)).obj M' ≅
              F.obj (ModuleCat.of L (L ⊗[A.chartRing] N')) :=
          ((Scheme.Modules.pullbackComp δ U.source).symm.app M') ≪≫
            (Scheme.Modules.pullback δ).mapIso e ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A.chartRing L))).app N' ≪≫
            F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) N')
        let α := affineLocalDeterminantTildeIso A.lciChart.p A.lciChart.i A.lciChart.d
          A.lciChart.regular A.lciChart.positive A.lciChart.conormalRank
          (δ ≫ U.source) (CP.X 0) (CP.X (-1))
          (pullbackTerm eP₀ ≪≫
            F.mapIso (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm)
          (pullbackTerm eP₁ ≪≫
            F.mapIso (HomologicalComplex.doubleXIso₀ dP hRel).symm)
        ∃ (ψ : Module.Dual L (⋀[L]^1 (CP.X (-1)))),
          ψ (exteriorPower.ιMulti L 1 ![
            (HomologicalComplex.doubleXIso₀ dP hRel).inv ((1 : L) ⊗ₜ[A.chartRing] v)]) = 1 ∧
          α.hom.app ⊤ ((δ ≫ U.source).pullbackSectionsLE
            (localDeterminantLine A.lciChart.p A.lciChart.i A.lciChart.d A.lciChart.smooth
              A.lciChart.positive A.lciChart.regular A.lciChart.conormalRank)
            ⊤ ⊤ le_top
            ((schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
              (Category.comp_id ρ)).2.1 A.lciChart |>.hom.app ⊤
              (Scheme.Modules.trivializationGenerator (SplitNodeChart.chartM A) t))) =
            tilde.toOpen (R := CommRingCat.of L)
              (ModuleCat.of L ((⋀[L]^A.lciChart.d (CP.X 0)) ⊗[L]
                Module.Dual L (⋀[L]^(A.lciChart.d - 1) (CP.X (-1))))) ⊤
              ((exteriorPower.ιMulti L A.lciChart.d (fun i =>
                  (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv
                    ((1 : L) ⊗ₜ[A.chartRing] xc i))) ⊗ₜ[L] ψ))
    {L : Type u} [CommRing L] [Algebra K L] [Algebra A.chartRing L]
    [IsScalarTower K A.chartRing L] [Algebra.Etale A.chartRing L] [Nontrivial L]
    (j : Spec (CommRingCat.of L) ⟶ W) [IsOpenImmersion j]
    (hj : j ≫ e ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (hAlg : CommRingCat.ofHom (algebraMap A.chartRing L) = Spec.preimage (j ≫ g))
    (idx : Fin 2)
    (hunit : IsUnit (algebraMap A.chartRing L
      (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing
        (MvPolynomial.X idx))))) :
    let B := identityDualizingChart ρ e he
    let Q : B.W.Modules := (schemeDifferentialPair (B.e ≫ ρ)).1
    let V := identityDualizingChart_affinePresentationChoice e he j hj
    let Z : ModuleCat.{u} L := ModuleCat.of L V.extension.Cotangent
    let Vm : ModuleCat.{u} L := ModuleCat.of L V.extension.CotangentSpace
    let base : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) := 𝟙 _
    letI : IsOpenImmersion V.ambient := V.ambientOpen
    let terms := affineChartCotangentFactors B.p base V.extension V.ambient V.source
      V.overBase V.cartesian
    let G := Scheme.Modules.pullback V.source
    let eZ : G.obj B.i.conormal.obj ≅ tilde Z := terms.2.choose_spec.exists.choose
    let eV : G.obj ((Scheme.Modules.pullback B.i).obj (schemeDifferentialPair B.p).1) ≅
        tilde Vm := terms.1.exists.choose
    let eQ : G.obj Q ≅ tilde Vm :=
      G.mapIso (asIso ((Scheme.Modules.pullbackId W).inv.app Q)) ≪≫ eV
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let q := ModuleCat.ofHom V.extension.cotangentComplex
    let T := HomologicalComplex.double q hRel
    let F := tilde.functor (CommRingCat.of L)
    let neg := (HomologicalComplex.doubleXIso₀ q hRel).symm
    let pos := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).symm
    ∀ (σB : Line[B] ≅ Q) (hCQ : HasTwoTermProjectiveRanks T 1 0),
      letI : IsClosedImmersion B.i := B.regular.1
      letI : SmoothOfRelativeDimension 1 B.p := B.smooth
      letI : Smooth B.p := SmoothOfRelativeDimension.smooth 1 B.p
      letI : Module.Finite L (T.X (-1)) := hCQ.finite₁
      letI : Module.Projective L (T.X (-1)) := hCQ.projective₁
      letI := exteriorPower.invertible_of_rankAtStalk_eq hCQ.rank₁
      letI : Module.Projective L ((T.X (-1)).exteriorPower 0) := exteriorPower.instProjective 0
      letI : Module.Finite L ((T.X (-1)).exteriorPower 0) := exteriorPower.instFinite
      letI : Module.FinitePresentation L ((T.X (-1)).exteriorPower 0) :=
        Module.finitePresentation_of_projective L ((T.X (-1)).exteriorPower 0)
      let hrank := hasConstantRank_of_free_cover B.i.conormal.obj 0 B.conormalRank
      let hcoh := affineOrientationComparisonChartCoherence B.p 1 0 B.i hrank
      letI : (B.i.conormal.obj).IsQuasicoherent := hcoh.2.1
      letI : ((Scheme.Modules.pullback B.i).obj
          ((PresheafOfModules.sheafification (𝟙 B.P.ringCatSheaf.obj)).obj
            (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
              (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat B.p.base).homEquiv
                (Spec (CommRingCat.of K)).sheaf B.P.sheaf).symm ⟨B.p.c⟩).hom))).IsQuasicoherent :=
        hcoh.1
      letI : ((SheafOfModules.exteriorPower B.W.sheaf 1).obj
          ((Scheme.Modules.pullback B.i).obj
            ((PresheafOfModules.sheafification (𝟙 B.P.ringCatSheaf.obj)).obj
              (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
                (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat B.p.base).homEquiv
                  (Spec (CommRingCat.of K)).sheaf B.P.sheaf).symm ⟨B.p.c⟩).hom)))).IsQuasicoherent :=
        hcoh.2.2.1
      letI : ((SheafOfModules.exteriorPower B.W.sheaf 0).obj
          B.i.conormal.obj).IsFinitePresentation := hcoh.2.2.2
      let β := affineLocalDeterminantTildeIso B.p B.i 1 B.regular (by decide)
        B.conormalRank j (T.X 0) (T.X (-1)) (eV ≪≫ F.mapIso pos) (eZ ≪≫ F.mapIso neg)
      let aQ := eQ ≪≫ (F.mapIso (ModuleCat.exteriorPower.iso₁ Vm)).symm
      let ep := pos.toLinearEquiv.exteriorPower 1
      let zeroGen := exteriorPower.ιMulti L 0 (fun _ => (0 : T.X (-1)))
      let out := (TensorProduct.rid L (⋀[L]^1 Vm)).toLinearMap.comp
        (TensorProduct.map ep.symm.toLinearMap
          (LinearMap.applyₗ (R := L) (M₂ := L) zeroGen))
      (β.inv ≫ G.map σB.hom ≫ aQ.hom = F.map (ModuleCat.ofHom out)) →
      let θ := (local_orientation_comparison_exists ρ A.lciChart B g hg).exists.choose
      let n := (SplitNodeChart.chartPhi A).hom.app ⊤
        (Scheme.Modules.trivializationGenerator (SplitNodeChart.chartM A) t)
      let xW : Γ(W, ⊤) := g.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv
          (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X idx))))
      j.pullbackSectionsLE Q ⊤ ⊤ le_top
          (xW • σB.hom.app ⊤ (θ.hom.app ⊤
            (g.pullbackSectionsLE (Line[A.lciChart]) ⊤ ⊤ le_top n))) =
        j.pullbackSectionsLE Q ⊤ ⊤ le_top
          ((-((-1 : Γ(W, ⊤)) ^ (idx : ℕ))) •
            (schemeDifferentialPair (B.e ≫ ρ)).2.d xW) := by
  classical
  intro B Q V Z Vm base terms G eZ eV eQ hRel q T F neg pos σB hCQ hrank hcoh β aQ ep zeroGen
    out hσval θ n xW
  let U := SplitNodeChart.affinePresentationChoice A
  let P := SplitNodeChart.chartP A
  let dP := ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)
  let CP := HomologicalComplex.double dP hRel
  have : IsClosedImmersion A.lciChart.i := A.lciChart.regular.1
  have : SmoothOfRelativeDimension A.lciChart.d A.lciChart.p := A.lciChart.smooth
  have : Smooth A.lciChart.p := SmoothOfRelativeDimension.smooth A.lciChart.d A.lciChart.p
  have hrankA := hasConstantRank_of_free_cover A.lciChart.i.conormal.obj 1 A.lciChart.conormalRank
  have hcohA := affineOrientationComparisonChartCoherence A.lciChart.p 2 1 A.lciChart.i hrankA
  have : ((Scheme.Modules.pullback A.lciChart.i).obj
      ((PresheafOfModules.sheafification (𝟙 A.lciChart.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
          (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.lciChart.p.base).homEquiv
            (Spec (CommRingCat.of K)).sheaf A.lciChart.P.sheaf).symm
              { hom := A.lciChart.p.c }).hom))).IsQuasicoherent := hcohA.1
  have : (A.lciChart.i.conormal.obj).IsQuasicoherent := hcohA.2.1
  have : ((SheafOfModules.exteriorPower A.lciChart.W.sheaf A.lciChart.d).obj
      ((Scheme.Modules.pullback A.lciChart.i).obj
        ((PresheafOfModules.sheafification (𝟙 A.lciChart.P.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.lciChart.p.base).homEquiv
              (Spec (CommRingCat.of K)).sheaf A.lciChart.P.sheaf).symm
                { hom := A.lciChart.p.c }).hom)))).IsQuasicoherent := hcohA.2.2.1
  have : ((SheafOfModules.exteriorPower A.lciChart.W.sheaf (A.lciChart.d - 1)).obj
      A.lciChart.i.conormal.obj).IsFinitePresentation := hcohA.2.2.2
  obtain ⟨hCP, cφ, hqi, hs₀, hs₁, hΘ, hcφ_gen⟩ :=
    splitNode_affine_theta_comparison A e he g hg j hj hAlg hCQ
  have := hCP.finite₁
  have := hCP.projective₁
  have := exteriorPower.invertible_of_rankAtStalk_eq hCP.rank₁
  have : Module.Projective L ((CP.X (-1)).exteriorPower (A.lciChart.d - 1)) :=
    exteriorPower.instProjective _
  have : Module.Finite L ((CP.X (-1)).exteriorPower (A.lciChart.d - 1)) :=
    exteriorPower.instFinite
  have : Module.FinitePresentation L ((CP.X (-1)).exteriorPower (A.lciChart.d - 1)) :=
    Module.finitePresentation_of_projective L (⋀[L]^(A.lciChart.d - 1) (CP.X (-1)))
  obtain ⟨ψ, hψ, hψgen⟩ := hgen (L := L)
  let t0 : CP.X (-1) :=
    (HomologicalComplex.doubleXIso₀ dP hRel).inv ((1 : L) ⊗ₜ[A.chartRing] v)
  let evec : Fin 2 → CP.X 0 := fun i =>
    (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv
      ((1 : L) ⊗ₜ[A.chartRing] xc i)
  let xcoord : Fin 2 → L := fun i => algebraMap A.chartRing L
    (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X i)))
  have hjxW : j.appTop xW = (Scheme.ΓSpecIso (CommRingCat.of L)).inv (xcoord idx) := by
    have hcompTop := congrArg (fun f => f ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv
      (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X idx)))))
      (Scheme.Hom.comp_appTop j g)
    have hspec : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A.chartRing L)) := by
      rw [hAlg, Spec.map_preimage]
    have h1 : j.appTop xW = (j ≫ g).appTop ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv
        (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X idx)))) :=
      hcompTop.symm
    rw [h1, hspec, Spec.map_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    have hcan : (Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv
          (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X idx)))) =
        A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X idx)) :=
      Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of A.chartRing)) _
    rw [hcan]
  have hRHS := identityChart_pullback_d_aQ (ρ := ρ) e he j hj xW (xcoord idx) hjxW
  have htilde_congr :
      ∀ {S' W' P' : Scheme.{u}} {p' : P' ⟶ S'} {i' : W' ⟶ P'} {d' : ℕ}
        {hi' : HodgeAtoms.IsRegularClosedImmersion i'}
        {hsm₁ hsm₂ : AlgebraicGeometry.Smooth p'}
        {hsmd₁ hsmd₂ : AlgebraicGeometry.SmoothOfRelativeDimension d' p'}
        {hd₁ hd₂ : 1 ≤ d'}
        {hE₁ hE₂ : ∀ w : W', ∃ U' : W'.Opens, w ∈ U' ∧
          Nonempty (SheafOfModules.free (R := W'.ringCatSheaf.over U') (ULift.{u} (Fin (d' - 1))) ≅
            ((@Scheme.Hom.conormal _ _ i' (@IsImmersion.instOfIsClosedImmersion _ _ _ hi'.1)).obj).over U')}
        {R' : CommRingCat.{u}} {f' : Spec R' ⟶ W'} {hf₁ hf₂ : Flat f'}
        {M₀ M₁ : ModuleCat.{u} R'}
        {hfp₁ hfp₂ : Module.FinitePresentation R' (M₁.exteriorPower (d' - 1))},
        letI : IsClosedImmersion i' := hi'.1
        let α' : (TopCat.Sheaf.pullback CommRingCat p'.base).obj S'.sheaf ⟶ P'.sheaf :=
          ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p'.base).homEquiv
            S'.sheaf P'.sheaf).symm ⟨p'.c⟩
        let Ω' : P'.Modules :=
          (PresheafOfModules.sheafification (𝟙 P'.ringCatSheaf.obj)).obj
            (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α'.hom)
        let E₀ := (Scheme.Modules.pullback i').obj Ω'
        let E₁ : Scheme.Modules _ := i'.conormal.obj
        let D' := (SheafOfModules.exteriorPower W'.sheaf d').obj E₀
        let C' := (SheafOfModules.exteriorPower W'.sheaf (d' - 1)).obj E₁
        ∀ {hqc0₁ hqc0₂ : E₀.IsQuasicoherent} {hqc1₁ hqc1₂ : E₁.IsQuasicoherent}
          {hqcD₁ hqcD₂ : D'.IsQuasicoherent} {hfpC₁ hfpC₂ : C'.IsFinitePresentation}
          {e₀₁ e₀₂ : (Scheme.Modules.pullback f').obj E₀ ≅ tilde M₀}
          {e₁₁ e₁₂ : (Scheme.Modules.pullback f').obj E₁ ≅ tilde M₁},
          e₀₁ = e₀₂ → e₁₁ = e₁₂ →
          @HodgeAtoms.affineLocalDeterminantTildeIso S' W' P' p' i' d' hi' hsm₁ hsmd₁ hd₁ hE₁ R' f' hf₁
            M₀ M₁ hfp₁ hqc0₁ hqc1₁ hqcD₁ hfpC₁ e₀₁ e₁₁ =
          @HodgeAtoms.affineLocalDeterminantTildeIso S' W' P' p' i' d' hi' hsm₂ hsmd₂ hd₂ hE₂ R' f' hf₂
            M₀ M₁ hfp₂ hqc0₂ hqc1₂ hqcD₂ hfpC₂ e₀₂ e₁₂ := by
    intro S' W' P' p' i' d' hi' hsm₁ hsm₂ hsmd₁ hsmd₂ hd₁ hd₂ hE₁ hE₂ R' f' hf₁ hf₂ M₀ M₁
      hfp₁ hfp₂ α' Ω' E₀ E₁ D' C' hqc0₁ hqc0₂ hqc1₁ hqc1₂ hqcD₁ hqcD₂ hfpC₁ hfpC₂
      e₀₁ e₀₂ e₁₁ e₁₂ he₀ he₁
    subst he₀; subst he₁; rfl
  have heval_of_eq :
      ∀ {R' : CommRingCat.{u}} {Y Z : Scheme.{u}}
        {j' : Spec R' ⟶ Y} {g' : Y ⟶ Z} {h' : Spec R' ⟶ Z} {hv' : h' = j' ≫ g'}
        {L_Z : Z.Modules} {L_Y Q_Y : Y.Modules}
        {θ' : (Scheme.Modules.pullback g').obj L_Z ≅ L_Y}
        {σB' : L_Y ≅ Q_Y}
        {M₁ M₂ M₃ : ModuleCat.{u} R'}
        {α₁ α₂ : (Scheme.Modules.pullback h').obj L_Z ≅ (tilde.functor R').obj M₁}
        {β₁ β₂ : (Scheme.Modules.pullback j').obj L_Y ≅ (tilde.functor R').obj M₂}
        {aQ' : (Scheme.Modules.pullback j').obj Q_Y ≅ (tilde.functor R').obj M₃}
        {detHom : M₁ ≅ M₂} {outHom : M₂ ⟶ M₃}
        (_ : (Scheme.Modules.pullbackCongr hv').app L_Z ≪≫
            ((Scheme.Modules.pullbackComp j' g').app L_Z).symm ≪≫
            (Scheme.Modules.pullback j').mapIso θ' =
          α₁ ≪≫ (tilde.functor R').mapIso detHom ≪≫ β₁.symm)
        (_ : β₂.inv ≫ (Scheme.Modules.pullback j').map σB'.hom ≫ aQ'.hom =
          (tilde.functor R').map outHom)
        {n' : Γ(L_Z, ⊤)} {vec' : M₁}
        (_ : α₂.hom.app ⊤ (h'.pullbackSectionsLE L_Z ⊤ ⊤ le_top n') =
          tilde.toOpen (R := R') M₁ ⊤ vec'),
        α₁ = α₂ → β₁ = β₂ →
        aQ'.hom.app ⊤ (j'.pullbackSectionsLE Q_Y ⊤ ⊤ le_top
            (σB'.hom.app ⊤ (θ'.hom.app ⊤ (g'.pullbackSectionsLE L_Z ⊤ ⊤ le_top n')))) =
          tilde.toOpen (R := R') M₃ ⊤ (outHom (detHom.hom vec')) := by
    intro _ _ _ j' g' h' hv' _ _ _ θ' σB' _ _ _ α₁ α₂ β₁ β₂ aQ' detHom outHom hΘ' hσ' n' vec' hαn' hα hβ
    subst hα; subst hβ
    exact pullback_section_tilde_eval j' g' h' hv' θ' σB' α₁ β₁ aQ' detHom outHom hΘ' hσ' n' vec' hαn'
  have hLHS_raw := heval_of_eq hΘ hσval hψgen (htilde_congr rfl rfl) (htilde_congr rfl rfl)
  have hLHS_raw' : aQ.hom.app ⊤ (j.pullbackSectionsLE Q ⊤ ⊤ le_top
      (σB.hom.app ⊤ (θ.hom.app ⊤
        (g.pullbackSectionsLE (Line[A.lciChart]) ⊤ ⊤ le_top n)))) = _ := hLHS_raw
  have hx01 : xcoord 0 * xcoord 1 = 0 := by
    change algebraMap A.chartRing L (A.restrict _) * algebraMap A.chartRing L (A.restrict _) = 0
    rw [← map_mul, ← map_mul, ← map_mul]
    have hker : algebraMap (MvPolynomial (Fin 2) K) A.ambientRing
        (MvPolynomial.X 0 * MvPolynomial.X 1) ∈ RingHom.ker A.restrict := by
      rw [A.ker_restrict]
      exact Ideal.mem_span_singleton_self _
    rw [RingHom.mem_ker.mp hker, map_zero]
  have ht : (CP.d (-1) 0).hom t0 = xcoord 0 • evec 1 + xcoord 1 • evec 0 := by
    have hd := HomologicalComplex.double_d dP hRel (by decide)
    have happ := congrArg (fun m => m.hom t0) hd
    rw [happ]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hcan : (HomologicalComplex.doubleXIso₀ dP hRel).hom.hom t0 = (1 : L) ⊗ₜ[A.chartRing] v :=
      Iso.inv_hom_id_apply (HomologicalComplex.doubleXIso₀ dP hRel) _
    rw [hcan]
    change (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv
      (P.cotangentComplex.baseChange L ((1 : L) ⊗ₜ[A.chartRing] v)) = _
    rw [LinearMap.baseChange_tmul, hv, TensorProduct.tmul_add]
    have hsm : ∀ (r : A.chartRing) (y : P.CotangentSpace),
        (1 : L) ⊗ₜ[A.chartRing] (r • y) =
          (algebraMap A.chartRing L r) • ((1 : L) ⊗ₜ[A.chartRing] y) := by
      intro r y
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm, hsm, map_add, map_smul, map_smul, add_comm]
  have : Subsingleton (T.X (-1)) := by
    constructor
    intro a b
    apply (HomologicalComplex.doubleXIso₀ q hRel).toLinearEquiv.injective
    exact self_cotangent_subsingleton.elim _ _
  have hpole := node_pole_out_contraction hCP hCQ cφ hs₀ hs₁ t0 evec xcoord hx01 ht ψ hψ
    idx hunit pos
  have hgen_idx : pos.inv ((cφ.f 0).hom (evec idx)) =
      ((1 : L) ⊗ₜ[V.extension.Ring] KaehlerDifferential.D K V.extension.Ring
        (xcoord idx : V.extension.Ring)) := by
    have h1 := hcφ_gen (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X idx))
    change (HomologicalComplex.doubleXIso₁ q hRel (by decide)).hom
      ((cφ.f 0).hom ((HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv
        ((1 : L) ⊗ₜ[A.chartRing] xc idx))) = _
    rw [hxc idx]
    exact h1
  rw [hgen_idx] at hpole
  have htoOpen_smul : ∀ (M : ModuleCat.{u} (CommRingCat.of L)) (r : CommRingCat.of L) (y : M),
      ((Scheme.ΓSpecIso (CommRingCat.of L)).inv r) •
          (show Γ(tilde M, ⊤) from tilde.toOpen (R := CommRingCat.of L) M ⊤ y) =
        (show Γ(tilde M, ⊤) from tilde.toOpen (R := CommRingCat.of L) M ⊤ (r • y)) := by
    intro M r y
    have hsm := (tilde.toOpen (R := CommRingCat.of L) M ⊤).hom.map_smul r y
    have hdef : (show Γ(tilde M, ⊤) from tilde.toOpen (R := CommRingCat.of L) M ⊤ (r • y)) =
        (((Spec (CommRingCat.of L)).presheaf.map (⊤ : (Spec (CommRingCat.of L)).Opens).leTop.op)
          ((Scheme.ΓSpecIso (CommRingCat.of L)).inv r)) •
          (show Γ(tilde M, ⊤) from tilde.toOpen (R := CommRingCat.of L) M ⊤ y) := hsm
    have hid : ((Spec (CommRingCat.of L)).presheaf.map (⊤ : (Spec (CommRingCat.of L)).Opens).leTop.op)
        ((Scheme.ΓSpecIso (CommRingCat.of L)).inv r) =
        (Scheme.ΓSpecIso (CommRingCat.of L)).inv r := by
      have h1 : (⊤ : (Spec (CommRingCat.of L)).Opens).leTop.op = 𝟙 (op ⊤) := Subsingleton.elim _ _
      rw [h1, CategoryTheory.Functor.map_id]
      rfl
    rw [hid] at hdef
    exact hdef.symm
  have happLE_top_apply : ∀ z : Γ(W, ⊤), j.appLE ⊤ ⊤ le_top z = j.appTop z := by
    intro z
    have h : j.appLE ⊤ ⊤ le_top = j.appTop := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact congrArg (fun f => f z) h
  have haQ_eq : aQ.hom.app ⊤ (j.pullbackSectionsLE Q ⊤ ⊤ le_top
      (xW • σB.hom.app ⊤ (θ.hom.app ⊤
        (g.pullbackSectionsLE (Line[A.lciChart]) ⊤ ⊤ le_top n)))) =
      aQ.hom.app ⊤ (j.pullbackSectionsLE Q ⊤ ⊤ le_top
        ((-((-1 : Γ(W, ⊤)) ^ (idx : ℕ))) •
          (schemeDifferentialPair (B.e ≫ ρ)).2.d xW)) := by
    have hL : j.pullbackSectionsLE Q ⊤ ⊤ le_top
        (xW • σB.hom.app ⊤ (θ.hom.app ⊤ (g.pullbackSectionsLE (Line[A.lciChart]) ⊤ ⊤ le_top n))) =
        (j.appLE ⊤ ⊤ le_top xW) • j.pullbackSectionsLE Q ⊤ ⊤ le_top
          (σB.hom.app ⊤ (θ.hom.app ⊤ (g.pullbackSectionsLE (Line[A.lciChart]) ⊤ ⊤ le_top n))) :=
      map_smulₛₗ (j.pullbackSectionsLE Q ⊤ ⊤ le_top) _ _
    have hR : j.pullbackSectionsLE Q ⊤ ⊤ le_top
        ((-((-1 : Γ(W, ⊤)) ^ (idx : ℕ))) • (schemeDifferentialPair (B.e ≫ ρ)).2.d xW) =
        (j.appLE ⊤ ⊤ le_top (-((-1 : Γ(W, ⊤)) ^ (idx : ℕ)))) •
          j.pullbackSectionsLE Q ⊤ ⊤ le_top ((schemeDifferentialPair (B.e ≫ ρ)).2.d xW) :=
      map_smulₛₗ (j.pullbackSectionsLE Q ⊤ ⊤ le_top) _ _
    rw [hL, hR, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      happLE_top_apply, happLE_top_apply, hjxW, hLHS_raw', hRHS]
    have hsign : j.appTop (-((-1 : Γ(W, ⊤)) ^ (idx : ℕ))) =
        (Scheme.ΓSpecIso (CommRingCat.of L)).inv (-((-1 : L) ^ (idx : ℕ))) := by
      simp only [map_neg, map_pow, map_one]
    rw [hsign]
    exact (htoOpen_smul (Vm.exteriorPower 1) (xcoord idx) _).trans
      ((congrArg (tilde.toOpen (R := CommRingCat.of L) (Vm.exteriorPower 1) ⊤) hpole).trans
        (htoOpen_smul (Vm.exteriorPower 1) (-((-1 : L) ^ (idx : ℕ))) _).symm)
  have hcancelL := modules_iso_inv_app_hom_app aQ ⊤
    (j.pullbackSectionsLE Q ⊤ ⊤ le_top
      (xW • σB.hom.app ⊤ (θ.hom.app ⊤
        (g.pullbackSectionsLE (Line[A.lciChart]) ⊤ ⊤ le_top n))))
  have hcancelR := modules_iso_inv_app_hom_app aQ ⊤
    (j.pullbackSectionsLE Q ⊤ ⊤ le_top
      ((-((-1 : Γ(W, ⊤)) ^ (idx : ℕ))) •
        (schemeDifferentialPair (B.e ≫ ρ)).2.d xW))
  rw [← hcancelL, ← hcancelR, haQ_eq]

end HodgeAtoms
