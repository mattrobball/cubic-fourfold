module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_projective_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth
import TauCeti.RingTheory.Kaehler.UnramifiedBase
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_base_change

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_two_term_base_change_self
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_cotangent_chain_comp_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_det_tilde_self_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_det_tilde_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_roof_extend_scalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_comp_theta_base_change_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_comp_theta_base_change_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_tilde_pullback_term_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_cotangent_base_change_chain_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_det_iso_base_change_roof

public section

namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped MonoidalCategory TensorProduct

universe u

set_option maxRecDepth 8192

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- The affine orientation comparison attached to one setup of charts `A`, `D` and
affine presentations `U`, `T`, as in `affine_orientation_comparison`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence"]
noncomputable def affCompTheta
    {S C : Scheme.{u}} {f : C ⟶ S} {A D : LCICurveChart f}
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (T : AffineLCIChartPresentation D (B := L) base)
    (r' : D.W ⟶ A.W)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ r')
    (lift : U.extension.Hom T.extension) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)).obj
        Line[A] ≅
      (Scheme.Modules.pullback T.source).obj Line[D] := by
  letI := A.smooth
  letI := D.smooth
  letI := U.smooth
  letI := T.smooth
  letI := U.ambientOpen
  letI := T.ambientOpen
  letI := U.sourceOpen
  letI := T.sourceOpen
  let normalized := affine_orientation_comparison base r' A.p D.p
    A.d D.d A.positive D.positive A.i D.i A.regular D.regular
    A.conormalRank D.conormalRank
    U.source T.source hv U.extension T.extension U.ambient T.ambient
    U.overBase T.overBase U.cartesian T.cartesian lift
  obtain ⟨rankSource, rankTarget, diffSource, conormalSource, diffTarget, conormalTarget,
    detDiffSource, detDiffTarget, detConormalSource, detConormalTarget⟩ := normalized.1
  exact (@normalized.2 rankSource rankTarget diffSource conormalSource diffTarget conormalTarget
    detDiffSource detDiffTarget detConormalSource detConormalTarget).2.exists.choose

/-- Normalization of `affCompTheta`: for every rank/coherence package and every
compatible lift and roof, it is `α` followed by the determinant of the roof and
then `β.symm`, exactly as in the `∃!` of `affine_orientation_comparison`. -/
theorem affCompTheta_spec
    {S C : Scheme.{u}} {f : C ⟶ S} {A D : LCICurveChart f}
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (T : AffineLCIChartPresentation D (B := L) base)
    (r' : D.W ⟶ A.W)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ r')
    (lift : U.extension.Hom T.extension) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)
    let dQ := ModuleCat.ofHom T.extension.cotangentComplex
    let CP := HomologicalComplex.double dP hRel
    let CQ := HomologicalComplex.double dQ hRel
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let αP := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
        S.sheaf A.P.sheaf).symm ⟨A.p.c⟩
    let αQ := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv
        S.sheaf D.P.sheaf).symm ⟨D.p.c⟩
    let ΩP : A.P.Modules :=
      (PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αP.hom)
    let ΩQ : D.P.Modules :=
      (PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αQ.hom)
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion D.i := D.regular.1
    let EP₀ := (Scheme.Modules.pullback A.i).obj ΩP
    let EP₁ : Scheme.Modules _ := A.i.conormal.obj
    let EQ₀ := (Scheme.Modules.pullback D.i).obj ΩQ
    let EQ₁ : Scheme.Modules _ := D.i.conormal.obj
    ∀ (hCP : HasTwoTermProjectiveRanks CP A.d (A.d - 1))
      (hCQ : HasTwoTermProjectiveRanks CQ D.d (D.d - 1))
      [EP₀.IsQuasicoherent] [EP₁.IsQuasicoherent] [EQ₀.IsQuasicoherent] [EQ₁.IsQuasicoherent]
      [(((SheafOfModules.exteriorPower A.W.sheaf A.d).obj EP₀)).IsQuasicoherent]
      [(((SheafOfModules.exteriorPower D.W.sheaf D.d).obj EQ₀)).IsQuasicoherent]
      [(((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj EP₁)).IsFinitePresentation]
      [(((SheafOfModules.exteriorPower D.W.sheaf (D.d - 1)).obj EQ₁)).IsFinitePresentation],
    letI := hCP.finite₁
    letI := hCP.projective₁
    letI := hCQ.finite₁
    letI := hCQ.projective₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hCP.rank₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hCQ.rank₁
    letI : Module.FinitePresentation L ((CP.X (-1)).exteriorPower (A.d - 1)) :=
      Module.finitePresentation_of_projective L (⋀[L]^(A.d - 1) (CP.X (-1)))
    letI : Module.FinitePresentation L ((CQ.X (-1)).exteriorPower (D.d - 1)) :=
      Module.finitePresentation_of_projective L (⋀[L]^(D.d - 1) (CQ.X (-1)))
    letI : Flat ρ :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    letI : IsOpenImmersion U.ambient := U.ambientOpen
    letI : IsOpenImmersion T.ambient := T.ambientOpen
    letI : IsOpenImmersion U.source := U.sourceOpen
    letI : IsOpenImmersion T.source := T.sourceOpen
    letI : SmoothOfRelativeDimension A.d A.p := A.smooth
    letI : SmoothOfRelativeDimension D.d D.p := D.smooth
    let isComparison (φ : U.extension.Hom T.extension) (f : CP ⟶ CQ) : Prop :=
      (HomologicalComplex.doubleXIso₀ dP hRel).inv ≫ f.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQ hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L) ∧
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv ≫ f.f 0 ≫
          (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L)
    let srcTerms := affineChartCotangentFactors A.p base U.extension U.ambient U.source
      U.overBase U.cartesian
    let tgtTerms := affineChartCotangentFactors D.p base T.extension T.ambient T.source
      T.overBase T.cartesian
    let eP₀ := Classical.choose (ExistsUnique.exists srcTerms.1)
    let eP₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec srcTerms.2))
    let eQ₀ := Classical.choose (ExistsUnique.exists tgtTerms.1)
    let eQ₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec tgtTerms.2))
    let F := tilde.functor (CommRingCat.of L)
    let pullbackTerm {M : A.W.Modules} {N : ModuleCat.{u} K}
        (e : (Scheme.Modules.pullback U.source).obj M ≅ tilde N) :
        (Scheme.Modules.pullback (ρ ≫ U.source)).obj M ≅
          F.obj (ModuleCat.of L (L ⊗[K] N)) :=
      ((Scheme.Modules.pullbackComp ρ U.source).symm.app M) ≪≫
        (Scheme.Modules.pullback ρ).mapIso e ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K L))).app N ≪≫
        F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) N)
    letI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
    letI : Smooth D.p := SmoothOfRelativeDimension.smooth D.d D.p
    let α := affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
      (ρ ≫ U.source) (CP.X 0) (CP.X (-1))
      (pullbackTerm eP₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm)
      (pullbackTerm eP₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dP hRel).symm)
    let β := affineLocalDeterminantTildeIso D.p D.i D.d D.regular D.positive D.conormalRank
      T.source (CQ.X 0) (CQ.X (-1))
      (eQ₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm)
      (eQ₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dQ hRel).symm)
    ∀ (φ : U.extension.Hom T.extension) (f : CP ⟶ CQ) [QuasiIso f]
        (Tr : CochainComplex (ModuleCat.{u} L) ℤ) (t₀ t₁ : ℕ)
        (hT : HasTwoTermProjectiveRanks Tr t₀ t₁)
        (m_b m_c : ℕ)
        (hm_b : t₀ = m_b + A.d ∧ t₀ = m_c + D.d)
        (hm_c : t₁ = m_b + (A.d - 1) ∧ t₁ = m_c + (D.d - 1))
        (b : Tr ⟶ CP) (c : Tr ⟶ CQ) [QuasiIso b] [QuasiIso c]
        (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
        (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom),
        isComparison φ f → Homotopy (b ≫ f) c →
        affCompTheta U T r' hv lift =
          α ≪≫ F.mapIso (affineTwoTermDetIso hCP hCQ hT b c hb₀ hb₁ hc₀ hc₁).toModuleIso
            ≪≫ β.symm := by
  letI := A.smooth
  letI := D.smooth
  letI := U.smooth
  letI := T.smooth
  letI := U.ambientOpen
  letI := T.ambientOpen
  letI := U.sourceOpen
  letI := T.sourceOpen
  let normalized := affine_orientation_comparison base r' A.p D.p
    A.d D.d A.positive D.positive A.i D.i A.regular D.regular
    A.conormalRank D.conormalRank
    U.source T.source hv U.extension T.extension U.ambient T.ambient
    U.overBase T.overBase U.cartesian T.cartesian lift
  intro hRel dP dQ CP CQ ρ αP αQ ΩP ΩQ EP₀ EP₁ EQ₀ EQ₁
    hCP hCQ _ _ _ _ _ _ _ _
    isComparison srcTerms tgtTerms eP₀ eP₁ eQ₀ eQ₁ F pullbackTerm α β
  intro φ f _ Tr t₀ t₁ hT m_b m_c hm_b hm_c b c _ _ hb₀ hb₁ hc₀ hc₁ hisComp hHom
  have huniq := (normalized.2 hCP hCQ).2
  have hchoose := Classical.choose_spec (ExistsUnique.exists huniq) φ f Tr t₀ t₁ hT
    m_b m_c hm_b hm_c b c hb₀ hb₁ hc₀ hc₁ hisComp hHom
  unfold affCompTheta
  exact hchoose

/-- Any isomorphism satisfying the normalization property of
`affCompTheta_spec` equals `affCompTheta`. -/
theorem affCompTheta_eq_of_spec
    {S C : Scheme.{u}} {f : C ⟶ S} {A D : LCICurveChart f}
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (T : AffineLCIChartPresentation D (B := L) base)
    (r' : D.W ⟶ A.W)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ r')
    (lift : U.extension.Hom T.extension)
    (θ : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        U.source)).obj Line[A] ≅
      (Scheme.Modules.pullback T.source).obj Line[D])
    (hθ :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)
    let dQ := ModuleCat.ofHom T.extension.cotangentComplex
    let CP := HomologicalComplex.double dP hRel
    let CQ := HomologicalComplex.double dQ hRel
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let αP := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
        S.sheaf A.P.sheaf).symm ⟨A.p.c⟩
    let αQ := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv
        S.sheaf D.P.sheaf).symm ⟨D.p.c⟩
    let ΩP : A.P.Modules :=
      (PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αP.hom)
    let ΩQ : D.P.Modules :=
      (PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αQ.hom)
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion D.i := D.regular.1
    let EP₀ := (Scheme.Modules.pullback A.i).obj ΩP
    let EP₁ : Scheme.Modules _ := A.i.conormal.obj
    let EQ₀ := (Scheme.Modules.pullback D.i).obj ΩQ
    let EQ₁ : Scheme.Modules _ := D.i.conormal.obj
    ∀ (hCP : HasTwoTermProjectiveRanks CP A.d (A.d - 1))
      (hCQ : HasTwoTermProjectiveRanks CQ D.d (D.d - 1))
      [EP₀.IsQuasicoherent] [EP₁.IsQuasicoherent] [EQ₀.IsQuasicoherent] [EQ₁.IsQuasicoherent]
      [(((SheafOfModules.exteriorPower A.W.sheaf A.d).obj EP₀)).IsQuasicoherent]
      [(((SheafOfModules.exteriorPower D.W.sheaf D.d).obj EQ₀)).IsQuasicoherent]
      [(((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj EP₁)).IsFinitePresentation]
      [(((SheafOfModules.exteriorPower D.W.sheaf (D.d - 1)).obj EQ₁)).IsFinitePresentation],
    letI := hCP.finite₁
    letI := hCP.projective₁
    letI := hCQ.finite₁
    letI := hCQ.projective₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hCP.rank₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hCQ.rank₁
    letI : Module.FinitePresentation L ((CP.X (-1)).exteriorPower (A.d - 1)) :=
      Module.finitePresentation_of_projective L (⋀[L]^(A.d - 1) (CP.X (-1)))
    letI : Module.FinitePresentation L ((CQ.X (-1)).exteriorPower (D.d - 1)) :=
      Module.finitePresentation_of_projective L (⋀[L]^(D.d - 1) (CQ.X (-1)))
    letI : Flat ρ :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    letI : IsOpenImmersion U.ambient := U.ambientOpen
    letI : IsOpenImmersion T.ambient := T.ambientOpen
    letI : IsOpenImmersion U.source := U.sourceOpen
    letI : IsOpenImmersion T.source := T.sourceOpen
    letI : SmoothOfRelativeDimension A.d A.p := A.smooth
    letI : SmoothOfRelativeDimension D.d D.p := D.smooth
    let isComparison (φ : U.extension.Hom T.extension) (f : CP ⟶ CQ) : Prop :=
      (HomologicalComplex.doubleXIso₀ dP hRel).inv ≫ f.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQ hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L) ∧
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv ≫ f.f 0 ≫
          (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L)
    let srcTerms := affineChartCotangentFactors A.p base U.extension U.ambient U.source
      U.overBase U.cartesian
    let tgtTerms := affineChartCotangentFactors D.p base T.extension T.ambient T.source
      T.overBase T.cartesian
    let eP₀ := Classical.choose (ExistsUnique.exists srcTerms.1)
    let eP₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec srcTerms.2))
    let eQ₀ := Classical.choose (ExistsUnique.exists tgtTerms.1)
    let eQ₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec tgtTerms.2))
    let F := tilde.functor (CommRingCat.of L)
    let pullbackTerm {M : A.W.Modules} {N : ModuleCat.{u} K}
        (e : (Scheme.Modules.pullback U.source).obj M ≅ tilde N) :
        (Scheme.Modules.pullback (ρ ≫ U.source)).obj M ≅
          F.obj (ModuleCat.of L (L ⊗[K] N)) :=
      ((Scheme.Modules.pullbackComp ρ U.source).symm.app M) ≪≫
        (Scheme.Modules.pullback ρ).mapIso e ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K L))).app N ≪≫
        F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) N)
    letI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
    letI : Smooth D.p := SmoothOfRelativeDimension.smooth D.d D.p
    let α := affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
      (ρ ≫ U.source) (CP.X 0) (CP.X (-1))
      (pullbackTerm eP₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm)
      (pullbackTerm eP₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dP hRel).symm)
    let β := affineLocalDeterminantTildeIso D.p D.i D.d D.regular D.positive D.conormalRank
      T.source (CQ.X 0) (CQ.X (-1))
      (eQ₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm)
      (eQ₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dQ hRel).symm)
    ∀ (φ : U.extension.Hom T.extension) (f : CP ⟶ CQ) [QuasiIso f]
        (Tr : CochainComplex (ModuleCat.{u} L) ℤ) (t₀ t₁ : ℕ)
        (hT : HasTwoTermProjectiveRanks Tr t₀ t₁)
        (m_b m_c : ℕ)
        (hm_b : t₀ = m_b + A.d ∧ t₀ = m_c + D.d)
        (hm_c : t₁ = m_b + (A.d - 1) ∧ t₁ = m_c + (D.d - 1))
        (b : Tr ⟶ CP) (c : Tr ⟶ CQ) [QuasiIso b] [QuasiIso c]
        (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
        (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom),
        isComparison φ f → Homotopy (b ≫ f) c →
        θ =
          α ≪≫ F.mapIso (affineTwoTermDetIso hCP hCQ hT b c hb₀ hb₁ hc₀ hc₁).toModuleIso
            ≪≫ β.symm) :
    θ = affCompTheta U T r' hv lift := by
  letI := A.smooth
  letI := D.smooth
  letI := U.smooth
  letI := T.smooth
  letI := U.ambientOpen
  letI := T.ambientOpen
  letI := U.sourceOpen
  letI := T.sourceOpen
  let normalized := affine_orientation_comparison base r' A.p D.p
    A.d D.d A.positive D.positive A.i D.i A.regular D.regular
    A.conormalRank D.conormalRank
    U.source T.source hv U.extension T.extension U.ambient T.ambient
    U.overBase T.overBase U.cartesian T.cartesian lift
  obtain ⟨rankSource, rankTarget, diffSource, conormalSource, diffTarget, conormalTarget,
    detDiffSource, detDiffTarget, detConormalSource, detConormalTarget⟩ := normalized.1
  haveI := diffSource
  haveI := conormalSource
  haveI := diffTarget
  haveI := conormalTarget
  haveI := detDiffSource
  haveI := detDiffTarget
  haveI := detConormalSource
  haveI := detConormalTarget
  have huniq := (normalized.2 rankSource rankTarget).2
  exact ExistsUnique.unique huniq (hθ rankSource rankTarget)
    (affCompTheta_spec U T r' hv lift rankSource rankTarget)

/-- The in-line choice of the affine orientation comparison (as used in
`IsNormalizedLCIChartComparison`) is the sealed `affCompTheta`. -/
theorem inline_choose_eq_affCompTheta
    {S C : Scheme.{u}} {f : C ⟶ S} {A D : LCICurveChart f}
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (T : AffineLCIChartPresentation D (B := L) base)
    (r' : D.W ⟶ A.W)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ r')
    (lift : U.extension.Hom T.extension) :
    ((by
      letI := A.smooth
      letI := D.smooth
      letI := U.smooth
      letI := T.smooth
      letI := U.ambientOpen
      letI := T.ambientOpen
      letI := U.sourceOpen
      letI := T.sourceOpen
      let normalized := affine_orientation_comparison base r' A.p D.p
        A.d D.d A.positive D.positive A.i D.i A.regular D.regular
        A.conormalRank D.conormalRank U.source T.source hv U.extension T.extension
        U.ambient T.ambient U.overBase T.overBase U.cartesian T.cartesian lift
      obtain ⟨rankSource, rankTarget, diffSource, conormalSource, diffTarget, conormalTarget,
        detDiffSource, detDiffTarget, detConormalSource, detConormalTarget⟩ := normalized.1
      exact (@normalized.2 rankSource rankTarget diffSource conormalSource diffTarget
        conormalTarget detDiffSource detDiffTarget detConormalSource
        detConormalTarget).2.exists.choose) :
      (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)).obj Line[A] ≅
        (Scheme.Modules.pullback T.source).obj Line[D]) =
    affCompTheta U T r' hv lift := by
  apply affCompTheta_eq_of_spec
  letI := A.smooth
  letI := D.smooth
  letI := U.smooth
  letI := T.smooth
  letI := U.ambientOpen
  letI := T.ambientOpen
  letI := U.sourceOpen
  letI := T.sourceOpen
  let normalized := affine_orientation_comparison base r' A.p D.p
    A.d D.d A.positive D.positive A.i D.i A.regular D.regular
    A.conormalRank D.conormalRank U.source T.source hv U.extension T.extension
    U.ambient T.ambient U.overBase T.overBase U.cartesian T.cartesian lift
  intro hRel dP dQ CP CQ ρ αP αQ ΩP ΩQ EP₀ EP₁ EQ₀ EQ₁
    hCP hCQ _ _ _ _ _ _ _ _
    isComparison srcTerms tgtTerms eP₀ eP₁ eQ₀ eQ₁ F pullbackTerm α β
  intro φ f _ Tr t₀ t₁ hT m_b m_c hm_b hm_c b c _ _ hb₀ hb₁ hc₀ hc₁ hisComp hHom
  have huniq := (normalized.2 hCP hCQ).2
  have hchoose := Classical.choose_spec (ExistsUnique.exists huniq) φ f Tr t₀ t₁ hT
    m_b m_c hm_b hm_c b c hb₀ hb₁ hc₀ hc₁ hisComp hHom
  exact hchoose

/-- Pullback of an identification of a sheaf on `W` with an associated sheaf
along a morphism of affine sources over `W`. -/
private noncomputable def affinePulledTildeIso
    {K K' : Type u} [CommRing K] [CommRing K'] [Algebra K K']
    {W : Scheme.{u}} {F : W.Modules} {M : ModuleCat.{u} K} {M' : ModuleCat.{u} K'}
    (v : Spec (CommRingCat.of K) ⟶ W) (v' : Spec (CommRingCat.of K') ⟶ W)
    (hσ : Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v = v')
    (e : (Scheme.Modules.pullback v).obj F ≅ (tilde.functor (CommRingCat.of K)).obj M)
    (e' : (Scheme.Modules.pullback v').obj F ≅ (tilde.functor (CommRingCat.of K')).obj M') :
    (Scheme.Modules.pullback v').obj F ≅ (tilde.functor (CommRingCat.of K')).obj
      (ModuleCat.of K' (K' ⊗[K] M)) :=
  (Scheme.Modules.pullbackCongr hσ.symm).app F ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')))
      v).symm.app F) ≪≫
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).mapIso e ≪≫
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap K K'))).app M ≪≫
    (tilde.functor (CommRingCat.of K')).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (S := K') M)

/-- The module isomorphism underlying an isomorphism of associated sheaves,
obtained from global sections. -/
private noncomputable def affineModuleIsoOfTildeIso
    {R₁ : CommRingCat.{u}} {M M' : ModuleCat.{u} R₁}
    (θ : (tilde.functor R₁).obj M ≅ (tilde.functor R₁).obj M') : M ≅ M' :=
  (tilde.isoTop M) ≪≫ (moduleSpecΓFunctor.mapIso θ) ≪≫ (tilde.isoTop M').symm

private theorem affineModuleIsoOfTildeIso_tilde_mapIso
    {R₁ : CommRingCat.{u}} {M M' : ModuleCat.{u} R₁}
    (θ : (tilde.functor R₁).obj M ≅ (tilde.functor R₁).obj M') :
    (tilde.functor R₁).mapIso (affineModuleIsoOfTildeIso θ) = θ := by
  apply Iso.ext
  apply TauCeti.AlgebraicGeometry.tilde_hom_ext
  intro m
  have h1 : ((tilde.functor R₁).map (affineModuleIsoOfTildeIso θ).hom).val.app (.op ⊤)
        (tilde.toOpen M ⊤ m) =
      tilde.toOpen M' ⊤ ((affineModuleIsoOfTildeIso θ).hom m) :=
    congrArg (fun g : M ⟶ _ => g m)
      (tilde.toOpen_map_app (affineModuleIsoOfTildeIso θ).hom ⊤)
  have hΓ : ∀ x : ((tilde.functor R₁).obj M).presheaf.obj (.op ⊤),
      (moduleSpecΓFunctor.map θ.hom) x = θ.hom.val.app (.op ⊤) x := fun x => rfl
  have hσ : (affineModuleIsoOfTildeIso θ).hom m =
      (tilde.isoTop M').inv (θ.hom.val.app (.op ⊤) (tilde.toOpen M ⊤ m)) := by
    have hΓm : (moduleSpecΓFunctor.map θ.hom) ((tilde.isoTop M).hom m) =
        θ.hom.val.app (.op ⊤) (tilde.toOpen M ⊤ m) :=
      (hΓ _).trans (by rw [tilde.isoTop_hom])
    calc (affineModuleIsoOfTildeIso θ).hom m =
          (tilde.isoTop M').inv ((moduleSpecΓFunctor.map θ.hom) ((tilde.isoTop M).hom m)) := rfl
      _ = (tilde.isoTop M').inv (θ.hom.val.app (.op ⊤) (tilde.toOpen M ⊤ m)) := by
          rw [hΓm]
  simp only [Functor.mapIso_hom]
  rw [h1, hσ, ← tilde.isoTop_hom]
  exact congr($((tilde.isoTop M').inv_hom_id) _)

private theorem affineTilde_extendScalars_hom_tmul
    {K K' : Type u} [CommRing K] [CommRing K'] [Algebra K K'] (M : ModuleCat.{u} K) (m : M) :
    ((tilde.functor (CommRingCat.of K')).map
        (ModuleCat.extendScalarsAlgebraMapIso (S := K') M).hom).app ⊤
      (tilde.toOpen (R := CommRingCat.of K') ((ModuleCat.extendScalars (algebraMap K K')).obj M) ⊤
        ((1 : K') ⊗ₜ[K] m)) =
    tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] M)) ⊤
      ((1 : K') ⊗ₜ[K] m) := by
  have h : ((tilde.functor (CommRingCat.of K')).map
        (ModuleCat.extendScalarsAlgebraMapIso (S := K') M).hom).app ⊤
      (tilde.toOpen (R := CommRingCat.of K') ((ModuleCat.extendScalars (algebraMap K K')).obj M) ⊤
        ((1 : K') ⊗ₜ[K] m)) =
      tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] M)) ⊤
        ((ModuleCat.extendScalarsAlgebraMapIso (S := K') M).hom ((1 : K') ⊗ₜ[K] m)) :=
    congrArg (fun g : (ModuleCat.extendScalars (algebraMap K K')).obj M ⟶ _ =>
      g ((1 : K') ⊗ₜ[K] m))
      (tilde.toOpen_map_app (R := CommRingCat.of K')
        (ModuleCat.extendScalarsAlgebraMapIso (S := K') M).hom ⊤)
  erw [h, ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]

set_option backward.isDefEq.respectTransparency.types false in
private theorem affineChartCotangentFactors_spec
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i] (p : P ⟶ S)
    {aS : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion aS]
    {A : Algebra.Extension.{u} R K} {a : Spec (CommRingCat.of A.Ring) ⟶ P} [IsOpenImmersion a]
    {v : Spec (CommRingCat.of K) ⟶ W}
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring K))) i a) :
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let dΩ := (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α.hom).postcomp
        ((PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app _)
    let U : P.Opens := a ''ᵁ ⊤
    let hU : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (v ≫ i) ⁻¹ᵁ U := by
      dsimp only [U]
      rw [hA.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap A.Ring K))) ⁻¹ᵁ (a ⁻¹ᵁ (a ''ᵁ ⊤))
      rw [a.preimage_image_eq, Scheme.Hom.preimage_top]
    let eA := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).commRingCatIsoToRingEquiv
    let e := Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors p aS A a v ha hA).1)
    ∀ x : A.Ring, e.hom.app ⊤ (((Scheme.Modules.pullbackComp v i).inv.app Ω).app ⊤
        ((v ≫ i).pullbackSectionsLE Ω U ⊤ hU (dΩ.d (eA.symm x)))) =
      tilde.toOpen (R := CommRingCat.of K) (ModuleCat.of K A.CotangentSpace) ⊤
        ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x) := by
  intro α Ω dΩ U hU eA e x
  have h := Classical.choose_spec (ExistsUnique.exists
    (affineChartCotangentFactors p aS A a v ha hA).1)
  simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  exact h x

set_option backward.isDefEq.respectTransparency.types false in
private theorem affinePulledTildeIso_hom_app_pull
    {R R' K K' : Type u} [CommRing R] [CommRing R'] [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R' K'] [Algebra K K'] [Algebra R R'] [Algebra R K']
    [IsScalarTower R R' K']
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i] (p : P ⟶ S)
    {aS : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion aS]
    {A : Algebra.Extension.{u} R K} {a : Spec (CommRingCat.of A.Ring) ⟶ P} [IsOpenImmersion a]
    {v : Spec (CommRingCat.of K) ⟶ W}
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring K))) i a)
    {aS' : Spec (CommRingCat.of R') ⟶ S} [IsOpenImmersion aS']
    {A' : Algebra.Extension.{u} R' K'} {a' : Spec (CommRingCat.of A'.Ring) ⟶ P}
    [IsOpenImmersion a'] {v' : Spec (CommRingCat.of K') ⟶ W}
    (ha' : a' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R' A'.Ring)) ≫ aS')
    (hA' : IsPullback v' (Spec.map (CommRingCat.ofHom (algebraMap A'.Ring K'))) i a')
    (f : A.Hom A')
    (hσK : Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v = v')
    (hσamb : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = a') (hle : a' ''ᵁ ⊤ ≤ a ''ᵁ ⊤) :
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let dΩ := (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α.hom).postcomp
        ((PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app _)
    let U : P.Opens := a ''ᵁ ⊤
    let U' : P.Opens := a' ''ᵁ ⊤
    let hU : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (v ≫ i) ⁻¹ᵁ U := by
      dsimp only [U]
      rw [hA.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap A.Ring K))) ⁻¹ᵁ (a ⁻¹ᵁ (a ''ᵁ ⊤))
      rw [a.preimage_image_eq, Scheme.Hom.preimage_top]
    let hU' : (⊤ : (Spec (CommRingCat.of K')).Opens) ≤ (v' ≫ i) ⁻¹ᵁ U' := by
      dsimp only [U']
      rw [hA'.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap A'.Ring K'))) ⁻¹ᵁ (a' ⁻¹ᵁ (a' ''ᵁ ⊤))
      rw [a'.preimage_image_eq, Scheme.Hom.preimage_top]
    let eA := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).commRingCatIsoToRingEquiv
    let eA' := (a'.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).commRingCatIsoToRingEquiv
    let e := Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors p aS A a v ha hA).1)
    let e' := Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors p aS' A' a' v' ha' hA').1)
    ∀ (sec' : A.Ring → Γ((Scheme.Modules.pullback v').obj ((Scheme.Modules.pullback i).obj Ω), ⊤))
    (hsec' : ∀ x : A.Ring, sec' x =
      ((Scheme.Modules.pullbackComp v' i).inv.app Ω).app ⊤
        ((v' ≫ i).pullbackSectionsLE Ω U' ⊤ hU' (dΩ.d (eA'.symm (f.toRingHom x))))),
    ∀ x : A.Ring, (affinePulledTildeIso v v' hσK e e').hom.app ⊤ (sec' x) =
      tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ⊤
        ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) := by
  subst hσK
  subst hσamb
  intro α Ω dΩ U U' hU hU' eA eA' e e' sec' hsec'
  have he := affineChartCotangentFactors_spec p ha hA
  have he' := affineChartCotangentFactors_spec p ha' hA'
  have heA : ∀ x : A.Ring, eA'.symm (f.toRingHom x) =
      P.sheaf.presheaf.map (homOfLE hle).op (eA.symm x) := by
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom)) :=
      IsOpenImmersion.of_comp _ a
    have hΓσ : (Spec.map (CommRingCat.ofHom f.toRingHom)).app ⊤ ≫
        (Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom =
        (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).hom ≫
          CommRingCat.ofHom f.toRingHom := by
      have hnat := Scheme.SpecΓIdentity.hom.naturality
        (CommRingCat.ofHom f.toRingHom)
      simp only [Scheme.SpecΓIdentity_hom_app, CategoryTheory.Functor.comp_map,
        CategoryTheory.Functor.rightOp_map, CategoryTheory.Functor.id_map,
        Scheme.Γ_map_op] at hnat
      exact hnat
    have hσstep : (Spec (CommRingCat.of A.Ring)).presheaf.map
          (homOfLE (le_top : (Spec.map (CommRingCat.ofHom f.toRingHom)) ''ᵁ ⊤ ≤ ⊤)).op ≫
        ((Spec.map (CommRingCat.ofHom f.toRingHom)).appIso ⊤).hom ≫
          (Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom =
        (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).hom ≫
          CommRingCat.ofHom f.toRingHom := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE]
      simp only [← Category.assoc]
      rw [(Spec.map (CommRingCat.ofHom f.toRingHom)).naturality]
      simp only [← Category.assoc, ← Functor.map_comp]
      convert hΓσ using 1
      conv_rhs => rw [← Category.comp_id ((Spec.map (CommRingCat.ofHom f.toRingHom)).app ⊤),
        ← CategoryTheory.Functor.map_id]
      congr 1
    have hmor : P.sheaf.presheaf.map (homOfLE hle).op ≫
        (((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a).appIso ⊤ ≪≫
          Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom) =
        ((a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).hom) ≫
          CommRingCat.ofHom f.toRingHom := by
      have hnat := Scheme.Hom.appIso_hom_naturality (f := a)
        (i := (homOfLE (le_top :
          (Spec.map (CommRingCat.ofHom f.toRingHom)) ''ᵁ ⊤ ≤ ⊤)).op)
      simp only [Scheme.Hom.opensFunctor_map_homOfLE, CategoryTheory.Functor.op_map,
        Quiver.Hom.unop_op] at hnat
      calc P.sheaf.presheaf.map (homOfLE hle).op ≫
            (((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a).appIso ⊤ ≪≫
              Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom)
          = P.sheaf.presheaf.map (homOfLE hle).op ≫
              (P.presheaf.mapIso (eqToIso (by simp)).op).hom ≫
                (a.appIso ((Spec.map (CommRingCat.ofHom f.toRingHom)) ''ᵁ ⊤)).hom ≫
                  ((Spec.map (CommRingCat.ofHom f.toRingHom)).appIso ⊤).hom ≫
                    (Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom := by
            simp only [Scheme.Hom.comp_appIso, Iso.trans_hom, Functor.mapIso_hom,
              Category.assoc]
        _ = (a.appIso ⊤).hom ≫
              (Spec (CommRingCat.of A.Ring)).presheaf.map
                (homOfLE (le_top :
                  (Spec.map (CommRingCat.ofHom f.toRingHom)) ''ᵁ ⊤ ≤ ⊤)).op ≫
                ((Spec.map (CommRingCat.ofHom f.toRingHom)).appIso ⊤).hom ≫
                  (Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom := by
            simp only [← Category.assoc, ← Functor.map_comp, ← hnat]
            congr
            simp only [Functor.mapIso_hom, Iso.op_hom, CategoryTheory.eqToIso.inv,
              ← Functor.map_comp, CategoryTheory.homOfLE_op_comp_eqToHom]
            congr
            show P.presheaf.map (homOfLE hle).op ≫
                P.presheaf.map ((eqToIso _).hom.op) = P.presheaf.map (homOfLE _).op
            rw [← Functor.map_comp]
            congr 1
        _ = ((a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).hom) ≫
              CommRingCat.ofHom f.toRingHom := by
            simp only [← Category.assoc, hσstep, Iso.trans_hom]
    intro x
    apply eA'.injective
    rw [RingEquiv.apply_symm_apply]
    have happ := ConcreteCategory.congr_hom hmor (eA.symm x)
    have heA'apply : ∀ y, eA' y = ConcreteCategory.hom
        (((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a).appIso ⊤ ≪≫
          Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom) y := fun y => rfl
    have happ2 : ConcreteCategory.hom
        (((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a).appIso ⊤ ≪≫
          Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom)
        (ConcreteCategory.hom (P.sheaf.presheaf.map (homOfLE hle).op) (eA.symm x)) =
        f.toRingHom (eA (eA.symm x)) := happ
    rw [heA'apply, happ2, RingEquiv.apply_symm_apply]
  have hds : ∀ x : A.Ring, dΩ.d (eA'.symm (f.toRingHom x)) =
      Ω.presheaf.map (homOfLE hle).op (dΩ.d (eA.symm x)) := by
    intro x
    rw [heA]
    exact dΩ.d_map _ _
  have hcomp : (Scheme.Modules.pullbackComp
        (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) i).inv.app Ω ≫
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
          ((Scheme.Modules.pullback i).obj Ω) =
      (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) (v ≫ i)).inv.app Ω ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
          ((Scheme.Modules.pullbackComp v i).inv.app Ω) := by
    have h230 := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
      (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v i Ω
    exact h230.symm
  intro x
  rw [hsec']
  have hVle : ((v ≫ i) ⁻¹ᵁ U') ≤ ((v ≫ i) ⁻¹ᵁ U) :=
    Set.preimage_mono hle
  have hVleTop : ((v ≫ i) ⁻¹ᵁ U') ≤ ⊤ := le_top
  have hsec : ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
        e.hom).app ⊤
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
          ((Scheme.Modules.pullback i).obj Ω)).app ⊤
        (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)
          i).inv.app Ω).app ⊤
          (((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ≫ i).pullbackSectionsLE Ω U' ⊤
            hU' (dΩ.d (eA'.symm (f.toRingHom x)))))) =
      (Spec.map (CommRingCat.ofHom (algebraMap K K'))).pullbackSectionsLE
        (tilde (ModuleCat.of K A.CotangentSpace)) ⊤ ⊤ le_top
        (tilde.toOpen (R := CommRingCat.of K) (ModuleCat.of K A.CotangentSpace) ⊤
          ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) := by
    calc ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e.hom).app ⊤ (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app ((Scheme.Modules.pullback i).obj Ω)).app ⊤ (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) i).inv.app Ω).app ⊤ ((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ (v ≫ i)).pullbackSectionsLE Ω U' ⊤ (hU'.trans (Set.preimage_mono le_rfl)) (dΩ.d (eA'.symm (f.toRingHom x)))))) =
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e.hom).app ⊤ (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) (v ≫ i)).inv.app Ω ≫ (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map ((Scheme.Modules.pullbackComp v i).inv.app Ω)).app ⊤ ((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ (v ≫ i)).pullbackSectionsLE Ω U' ⊤ (hU'.trans (Set.preimage_mono le_rfl)) (dΩ.d (eA'.symm (f.toRingHom x))))) := by
          have h1 := congrArg (fun φ => φ.app ⊤
            (((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ≫ i).pullbackSectionsLE Ω U' ⊤
              hU' (dΩ.d (eA'.symm (f.toRingHom x))))) hcomp
          exact congrArg _ h1
      _ = ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
            e.hom).app ⊤
            (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
              ((Scheme.Modules.pullbackComp v i).inv.app Ω)).app ⊤
              ((Spec.map (CommRingCat.ofHom (algebraMap K K'))).pullbackSectionsLE
                ((Scheme.Modules.pullback (v ≫ i)).obj Ω) (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens)) ⊤
                hU'
                ((v ≫ i).pullbackSectionsLE Ω U'
                  ((v ≫ i) ⁻¹ᵁ U') le_rfl (dΩ.d (eA'.symm (f.toRingHom x))))))  := by
          simp only [Scheme.Modules.Hom.comp_app, Function.comp_apply]
          exact congrArg (fun s => ((Scheme.Modules.pullback
              (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e.hom).app ⊤
              (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
                ((Scheme.Modules.pullbackComp v i).inv.app Ω)).app ⊤ s))
            (Scheme.Hom.pullbackSectionsLE_comp (v ≫ i) Ω U'
              (Spec.map (CommRingCat.ofHom (algebraMap K K'))) (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
              le_rfl hU' (dΩ.d (eA'.symm (f.toRingHom x))))
      _ = (Spec.map (CommRingCat.ofHom (algebraMap K K'))).pullbackSectionsLE
            (tilde (ModuleCat.of K A.CotangentSpace)) (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens)) ⊤
            hU'
            (((Scheme.Modules.pullbackComp v i).inv.app Ω ≫ e.hom).app ((v ≫ i) ⁻¹ᵁ U')
              ((v ≫ i).pullbackSectionsLE Ω U'
                ((v ≫ i) ⁻¹ᵁ U') le_rfl (dΩ.d (eA'.symm (f.toRingHom x))))) := by
          exact (congrArg _ (Scheme.Hom.pullbackSectionsLE_naturality
            (g := Spec.map (CommRingCat.ofHom (algebraMap K K')))
            (M := (Scheme.Modules.pullback (v ≫ i)).obj Ω)
            (U := (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))) (V := ⊤) (hV := hU')
            (φ := (Scheme.Modules.pullbackComp v i).inv.app Ω)
            (s := (v ≫ i).pullbackSectionsLE Ω U' (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
              le_rfl (dΩ.d (eA'.symm (f.toRingHom x)))))).trans
            (Scheme.Hom.pullbackSectionsLE_naturality
              (g := Spec.map (CommRingCat.ofHom (algebraMap K K')))
              (M := (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj Ω))
              (U := (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))) (V := ⊤) (hV := hU')
              (φ := e.hom)
              (s := ((Scheme.Modules.pullbackComp v i).inv.app Ω).app
                (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                ((v ≫ i).pullbackSectionsLE Ω U' (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                  le_rfl (dΩ.d (eA'.symm (f.toRingHom x))))))
      _ = (Spec.map (CommRingCat.ofHom (algebraMap K K'))).pullbackSectionsLE
            (tilde (ModuleCat.of K A.CotangentSpace)) ⊤ ⊤ le_top
            (tilde.toOpen (R := CommRingCat.of K) (ModuleCat.of K A.CotangentSpace) ⊤
              ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) := by
          rw [← Scheme.Hom.pullbackSectionsLE_map
            (g := Spec.map (CommRingCat.ofHom (algebraMap K K')))
            (M := tilde (ModuleCat.of K A.CotangentSpace)) (U := ⊤) (V := ⊤)
            (i := homOfLE hVleTop) (hV' := hU')]
          congr 1
          have ht : ((Scheme.Modules.pullbackComp v i).inv.app Ω).app ((v ≫ i) ⁻¹ᵁ U')
                ((v ≫ i).pullbackSectionsLE Ω U'
                  ((v ≫ i) ⁻¹ᵁ U') le_rfl (dΩ.d (eA'.symm (f.toRingHom x)))) =
              ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj Ω)).presheaf.map
                (homOfLE hVleTop).op
                (((Scheme.Modules.pullbackComp v i).inv.app Ω).app ⊤
                  ((v ≫ i).pullbackSectionsLE Ω U ⊤ hU (dΩ.d (eA.symm x)))) := by
            rw [hds x, Scheme.Hom.pullbackSectionsLE_map (hV := hVle),
              ← Scheme.Hom.presheaf_map_pullbackSectionsLE]
            exact PresheafOfModules.naturality_apply
              ((Scheme.Modules.pullbackComp v i).inv.app Ω).val (homOfLE hVleTop).op
              ((v ≫ i).pullbackSectionsLE Ω U ⊤ hU (dΩ.d (eA.symm x)))
          have hψ : (((Scheme.Modules.pullbackComp v i).inv.app Ω ≫ e.hom).app
                (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens)))
              (((v ≫ i).pullbackSectionsLE Ω U' (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                le_rfl (dΩ.d (eA'.symm (f.toRingHom x))))) =
            e.hom.app (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
              (((Scheme.Modules.pullbackComp v i).inv.app Ω).app
                (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                ((v ≫ i).pullbackSectionsLE Ω U' (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                  le_rfl (dΩ.d (eA'.symm (f.toRingHom x))))) := rfl
          rw [hψ, ht]
          rw [show e.hom.app ((v ≫ i) ⁻¹ᵁ U')
                (((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj Ω)).presheaf.map
                  (homOfLE hVleTop).op
                  (((Scheme.Modules.pullbackComp v i).inv.app Ω).app ⊤
                    ((v ≫ i).pullbackSectionsLE Ω U ⊤ hU (dΩ.d (eA.symm x))))) =
              (tilde (ModuleCat.of K A.CotangentSpace)).presheaf.map
                (homOfLE hVleTop).op
                (e.hom.app ⊤
                  (((Scheme.Modules.pullbackComp v i).inv.app Ω).app ⊤
                    ((v ≫ i).pullbackSectionsLE Ω U ⊤ hU (dΩ.d (eA.symm x))))) from
            PresheafOfModules.naturality_apply e.hom.val (homOfLE hVleTop).op
              (((Scheme.Modules.pullbackComp v i).inv.app Ω).app ⊤
                ((v ≫ i).pullbackSectionsLE Ω U ⊤ hU (dΩ.d (eA.symm x)))), he x]
  simp only [affinePulledTildeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    Scheme.Modules.Hom.id_app]
  show ((tilde.functor (CommRingCat.of K')).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := K') (ModuleCat.of K A.CotangentSpace))).hom.app ⊤
      ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K K'))).hom.app (ModuleCat.of K A.CotangentSpace) |>.app ⊤
        (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
          e.hom).app ⊤
          (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
              ((Scheme.Modules.pullback i).obj Ω)).app ⊤
            (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)
              i).inv.app Ω).app ⊤
              (((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ≫ i).pullbackSectionsLE Ω U' ⊤
                hU' (dΩ.d (eA'.symm (f.toRingHom x)))))))) =
    tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ⊤
      ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))
  rw [hsec, Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSections_apply]
  exact (congrArg _ (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen
    (CommRingCat.ofHom (algebraMap K K')) (ModuleCat.of K A.CotangentSpace)
    ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))).trans
    (affineTilde_extendScalars_hom_tmul (ModuleCat.of K A.CotangentSpace)
      ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))

private theorem affineCotangentSpaceIso_gen_step1
    {K' : Type u} [CommRing K'] {M N : ModuleCat.{u} K'} (σ : M ≅ N) (m : M) :
    tilde.toOpen (R := CommRingCat.of K') N ⊤ (σ.hom m) =
      ((tilde.functor (CommRingCat.of K')).map σ.hom).app ⊤
        (tilde.toOpen (R := CommRingCat.of K') M ⊤ m) :=
  (congrArg (fun g : M ⟶ _ => g m)
    (tilde.toOpen_map_app (R := CommRingCat.of K') σ.hom ⊤)).symm

private theorem affineCotangentSpaceIso_gen_step2
    {K' : Type u} [CommRing K'] {M N : ModuleCat.{u} K'} (σ : M ≅ N)
    (θ : (tilde.functor (CommRingCat.of K')).obj M ≅ (tilde.functor (CommRingCat.of K')).obj N)
    (hσ : (tilde.functor (CommRingCat.of K')).mapIso σ = θ) (m : M) :
    ((tilde.functor (CommRingCat.of K')).map σ.hom).app ⊤
        (tilde.toOpen (R := CommRingCat.of K') M ⊤ m) =
      θ.hom.app ⊤ (tilde.toOpen (R := CommRingCat.of K') M ⊤ m) := by
  rw [← Functor.mapIso_hom, hσ]

private theorem affineCotangentSpaceIso_gen_step3
    {K' : Type u} [CommRing K'] {M N : ModuleCat.{u} K'} {W : Scheme.{u}} {EP0 : W.Modules}
    {v' : Spec (CommRingCat.of K') ⟶ W}
    (θ : (tilde.functor (CommRingCat.of K')).obj M ≅ (tilde.functor (CommRingCat.of K')).obj N)
    (pulled : (Scheme.Modules.pullback v').obj EP0 ≅ (tilde.functor (CommRingCat.of K')).obj M)
    (e' : (Scheme.Modules.pullback v').obj EP0 ≅ (tilde.functor (CommRingCat.of K')).obj N)
    (hθ : θ = pulled.symm ≪≫ e') (m : M) :
    θ.hom.app ⊤ (tilde.toOpen (R := CommRingCat.of K') M ⊤ m) =
      e'.hom.app ⊤ (pulled.inv.app ⊤ (tilde.toOpen (R := CommRingCat.of K') M ⊤ m)) := by
  rw [hθ]
  simp only [Iso.trans_hom, Iso.symm_hom, Scheme.Modules.Hom.comp_app]
  exact CategoryTheory.comp_apply _ _ _

private theorem affineCotangentSpaceIso_gen_step4
    {K' : Type u} [CommRing K'] {M N : ModuleCat.{u} K'} {W : Scheme.{u}} {EP0 : W.Modules}
    {v' : Spec (CommRingCat.of K') ⟶ W}
    (pulled : (Scheme.Modules.pullback v').obj EP0 ≅ (tilde.functor (CommRingCat.of K')).obj M)
    (e' : (Scheme.Modules.pullback v').obj EP0 ≅ (tilde.functor (CommRingCat.of K')).obj N)
    {s : Γ((Scheme.Modules.pullback v').obj EP0, ⊤)}
    {t : Γ((tilde.functor (CommRingCat.of K')).obj M, ⊤)}
    (hkey : pulled.hom.app ⊤ s = t) :
    e'.hom.app ⊤ (pulled.inv.app ⊤ t) = e'.hom.app ⊤ s := by
  congr 1
  rw [← hkey]
  have h := congrArg (fun φ => φ.app ⊤ s) pulled.hom_inv_id
  simpa only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, Scheme.Modules.Hom.id_app,
    CategoryTheory.hom_id, id_eq] using h

private theorem affineCotangentSpaceIso_gen_apply
    {R R' K K' : Type u} [CommRing R] [CommRing R'] [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R' K'] [Algebra K K'] [Algebra R R']
    {A : Algebra.Extension.{u} R K} {A' : Algebra.Extension.{u} R' K'} (f : A.Hom A')
    {W : Scheme.{u}} {EP0 : W.Modules} {v' : Spec (CommRingCat.of K') ⟶ W}
    (σ : ModuleCat.of K' (K' ⊗[K] A.CotangentSpace) ≅ ModuleCat.of K' A'.CotangentSpace)
    (θ : (tilde.functor (CommRingCat.of K')).obj (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ≅
      (tilde.functor (CommRingCat.of K')).obj (ModuleCat.of K' A'.CotangentSpace))
    (hσ : (tilde.functor (CommRingCat.of K')).mapIso σ = θ)
    (pulled : (Scheme.Modules.pullback v').obj EP0 ≅
      (tilde.functor (CommRingCat.of K')).obj (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)))
    (e' : (Scheme.Modules.pullback v').obj EP0 ≅
      (tilde.functor (CommRingCat.of K')).obj (ModuleCat.of K' A'.CotangentSpace))
    (hθ : θ = pulled.symm ≪≫ e')
    (sec' : A.Ring → Γ((Scheme.Modules.pullback v').obj EP0, ⊤))
    (hkey : ∀ x : A.Ring, pulled.hom.app ⊤ (sec' x) =
      tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ⊤
        ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)))
    (he' : ∀ x : A.Ring, e'.hom.app ⊤ (sec' x) =
      tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' A'.CotangentSpace) ⊤
        ((1 : K') ⊗ₜ[A'.Ring] KaehlerDifferential.D R' A'.Ring (f.toRingHom x))) :
    ∀ x : A.Ring, σ.hom ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) =
      (1 : K') ⊗ₜ[A'.Ring] KaehlerDifferential.D R' A'.Ring (f.toRingHom x) := by
  intro x
  have hinj : Function.Injective (tilde.toOpen (R := CommRingCat.of K')
      (ModuleCat.of K' A'.CotangentSpace) ⊤) := by
    rw [← tilde.isoTop_hom]
    exact (CategoryTheory.ConcreteCategory.bijective_of_isIso _).1
  apply hinj
  have step1 : tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' A'.CotangentSpace) ⊤
        (σ.hom ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))) =
      ((tilde.functor (CommRingCat.of K')).map σ.hom).app ⊤
        (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ⊤
          ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))) :=
    affineCotangentSpaceIso_gen_step1 σ
      ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))
  have step2 : ((tilde.functor (CommRingCat.of K')).map σ.hom).app ⊤
        (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ⊤
          ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))) =
      θ.hom.app ⊤
        (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ⊤
          ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))) :=
    affineCotangentSpaceIso_gen_step2 σ θ hσ
      ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))
  have step3 : θ.hom.app ⊤
        (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ⊤
          ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))) =
      e'.hom.app ⊤ (pulled.inv.app ⊤
        (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ⊤
          ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)))) :=
    affineCotangentSpaceIso_gen_step3 θ pulled e' hθ
      ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))
  have step4 : e'.hom.app ⊤ (pulled.inv.app ⊤
        (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ⊤
          ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)))) =
      e'.hom.app ⊤ (sec' x) :=
    affineCotangentSpaceIso_gen_step4 pulled e' (hkey x)
  exact step1.trans (step2.trans (step3.trans (step4.trans (he' x))))
set_option backward.isDefEq.respectTransparency.types false in
private theorem affineCotangentSpaceIso_gen
    {R R' K K' : Type u} [CommRing R] [CommRing R'] [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R' K'] [Algebra K K'] [Algebra R R'] [Algebra R K']
    [IsScalarTower R R' K']
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i] (p : P ⟶ S)
    {aS : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion aS]
    {A : Algebra.Extension.{u} R K} {a : Spec (CommRingCat.of A.Ring) ⟶ P} [IsOpenImmersion a]
    {v : Spec (CommRingCat.of K) ⟶ W}
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring K))) i a)
    {aS' : Spec (CommRingCat.of R') ⟶ S} [IsOpenImmersion aS']
    {A' : Algebra.Extension.{u} R' K'} {a' : Spec (CommRingCat.of A'.Ring) ⟶ P}
    [IsOpenImmersion a'] {v' : Spec (CommRingCat.of K') ⟶ W}
    (ha' : a' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R' A'.Ring)) ≫ aS')
    (hA' : IsPullback v' (Spec.map (CommRingCat.ofHom (algebraMap A'.Ring K'))) i a')
    (f : A.Hom A')
    (hσK : Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v = v')
    (hσamb : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = a') :
    let e := Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors p aS A a v ha hA).1)
    let e' := Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors p aS' A' a' v' ha' hA').1)
    ∀ x : A.Ring, (affineModuleIsoOfTildeIso ((affinePulledTildeIso v v' hσK e e').symm ≪≫ e')).hom
        ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) =
      (1 : K') ⊗ₜ[A'.Ring] KaehlerDifferential.D R' A'.Ring (f.toRingHom x) := by
  intro e e'
  have hle : a' ''ᵁ ⊤ ≤ a ''ᵁ ⊤ := by
    have hsub : (a' ''ᵁ (⊤ : (Spec (CommRingCat.of A'.Ring)).Opens) : Set P) ⊆
        (a ''ᵁ (⊤ : (Spec (CommRingCat.of A.Ring)).Opens) : Set P) := by
      simp only [Scheme.Hom.coe_image]
      intro pt hpt
      obtain ⟨x', -, hx'⟩ := hpt
      refine ⟨(Spec.map (CommRingCat.ofHom f.toRingHom)) x', Set.mem_univ _, ?_⟩
      rw [← hx', ← hσamb]
      exact rfl
    exact hsub
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      S.sheaf P.sheaf).symm ⟨p.c⟩
  let Ω : P.Modules :=
    (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  let dΩ := (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α.hom).postcomp
      ((PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app _)
  let U' : P.Opens := a' ''ᵁ ⊤
  have hU' : (⊤ : (Spec (CommRingCat.of K')).Opens) ≤ (v' ≫ i) ⁻¹ᵁ U' := by
    show (⊤ : (Spec (CommRingCat.of K')).Opens) ≤ (v' ≫ i) ⁻¹ᵁ (a' ''ᵁ ⊤)
    rw [hA'.w]
    change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap A'.Ring K'))) ⁻¹ᵁ (a' ⁻¹ᵁ (a' ''ᵁ ⊤))
    rw [a'.preimage_image_eq, Scheme.Hom.preimage_top]
  let eA' := (a'.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).commRingCatIsoToRingEquiv
  let sec' : A.Ring → Γ((Scheme.Modules.pullback v').obj ((Scheme.Modules.pullback i).obj Ω), ⊤) :=
    fun x => ((Scheme.Modules.pullbackComp v' i).inv.app Ω).app ⊤
      ((v' ≫ i).pullbackSectionsLE Ω U' ⊤ hU' (dΩ.d (eA'.symm (f.toRingHom x))))
  have hkey := affinePulledTildeIso_hom_app_pull p ha hA ha' hA' f hσK hσamb hle sec'
    (fun _ => rfl)
  let pulled : (Scheme.Modules.pullback v').obj ((Scheme.Modules.pullback i).obj Ω) ≅
      (tilde.functor (CommRingCat.of K')).obj
        (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) :=
    affinePulledTildeIso (F := (Scheme.Modules.pullback i).obj Ω)
      (M := ModuleCat.of K A.CotangentSpace) (M' := ModuleCat.of K' A'.CotangentSpace)
      v v' hσK e e'
  let θiso : (tilde.functor (CommRingCat.of K')).obj
        (ModuleCat.of K' (K' ⊗[K] A.CotangentSpace)) ≅
      (tilde.functor (CommRingCat.of K')).obj (ModuleCat.of K' A'.CotangentSpace) :=
    pulled.symm ≪≫ e'
  let σiso : ModuleCat.of K' (K' ⊗[K] A.CotangentSpace) ≅
      ModuleCat.of K' A'.CotangentSpace :=
    affineModuleIsoOfTildeIso θiso
  exact affineCotangentSpaceIso_gen_apply (W := W)
    (EP0 := (Scheme.Modules.pullback i).obj Ω) (v' := v') f
    σiso θiso (affineModuleIsoOfTildeIso_tilde_mapIso θiso)
    pulled e' rfl sec' hkey
    (fun x => affineChartCotangentFactors_spec p ha' hA' (f.toRingHom x))

private theorem affineCotangentSpaceIso_ext
    {R R' K K' : Type u} [CommRing R] [CommRing R'] [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R' K'] [Algebra K K'] [Algebra R R'] [Algebra R K']
    [IsScalarTower R R' K']
    {A : Algebra.Extension.{u} R K} {A' : Algebra.Extension.{u} R' K'} (f : A.Hom A')
    (σ : ModuleCat.of K' (K' ⊗[K] A.CotangentSpace) ≅ ModuleCat.of K' A'.CotangentSpace)
    (hgen : ∀ x : A.Ring, σ.hom ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring]
        KaehlerDifferential.D R A.Ring x)) =
      (1 : K') ⊗ₜ[A'.Ring] KaehlerDifferential.D R' A'.Ring (f.toRingHom x)) :
    σ.hom = ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map f).liftBaseChange K') := by
  have hspan : Submodule.span K' (Set.range fun x : A.Ring =>
      (1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) = ⊤ := by
    rw [eq_top_iff]
    intro m hmTop
    clear hmTop
    induction m using TensorProduct.inductionOn with
    | add y z hy hz => exact Submodule.add_mem _ hy hz
    | tmul k' ω =>
      induction ω using TensorProduct.inductionOn with
      | add ω₁ ω₂ h1 h2 =>
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ h1 h2
      | tmul k ω' =>
        have hω : ω' ∈ Submodule.span A.Ring (Set.range (KaehlerDifferential.D R A.Ring)) := by
          rw [KaehlerDifferential.span_range_derivation]
          trivial
        induction hω using Submodule.span_induction with
        | mem ω' hω' =>
          obtain ⟨x, rfl⟩ := hω'
          have hkk : k' ⊗ₜ[K] (k ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x) =
              (k' * algebraMap K K' k) •
                ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) := by
            calc k' ⊗ₜ[K] (k ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)
                = k' ⊗ₜ[K] (k • ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) := by
                  rw [show k ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x =
                      k • ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x) by
                    simp [TensorProduct.smul_tmul']]
              _ = (k • k') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x) :=
                  TensorProduct.tmul_smul ..
              _ = (algebraMap K K' k * k') ⊗ₜ[K]
                    ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x) := by
                  rw [Algebra.smul_def]
              _ = (k' * algebraMap K K' k) ⊗ₜ[K]
                    ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x) := by
                  rw [mul_comm]
              _ = (k' * algebraMap K K' k) •
                    ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) := by
                  rw [TensorProduct.smul_tmul', Algebra.smul_def, Algebra.algebraMap_self,
                    RingHom.id_apply, mul_one]
          rw [hkk]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
        | zero => simp
        | add ω₁ ω₂ _ _ h1 h2 =>
          rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
          exact Submodule.add_mem _ h1 h2
        | smul r ω' _ ih =>
          have hkk : k' ⊗ₜ[K] (k ⊗ₜ[A.Ring] (r • ω')) =
              algebraMap K K' (algebraMap A.Ring K r) • (k' ⊗ₜ[K] (k ⊗ₜ[A.Ring] ω')) := by
            calc k' ⊗ₜ[K] (k ⊗ₜ[A.Ring] (r • ω'))
                = k' ⊗ₜ[K] ((algebraMap A.Ring K r * k) • ((1 : K) ⊗ₜ[A.Ring] ω')) := by
                  congr 1
                  simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
              _ = ((algebraMap A.Ring K r * k) • k') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] ω') :=
                  TensorProduct.tmul_smul ..
              _ = (algebraMap K K' (algebraMap A.Ring K r * k) * k') ⊗ₜ[K]
                    ((1 : K) ⊗ₜ[A.Ring] ω') := by
                  rw [Algebra.smul_def]
              _ = algebraMap K K' (algebraMap A.Ring K r) • (k' ⊗ₜ[K] (k ⊗ₜ[A.Ring] ω')) := by
                  rw [show k ⊗ₜ[A.Ring] ω' = k • ((1 : K) ⊗ₜ[A.Ring] ω') by
                    simp [TensorProduct.smul_tmul'],
                    TensorProduct.tmul_smul, TensorProduct.smul_tmul']
                  rw [TensorProduct.smul_tmul', Algebra.smul_def, Algebra.algebraMap_self,
                    RingHom.id_apply, Algebra.smul_def, map_mul, mul_assoc]
          rw [hkk]
          exact Submodule.smul_mem _ _ ih
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  have hm : m ∈ Submodule.span K' (Set.range fun x : A.Ring =>
      (1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) := by
    rw [hspan]
    trivial
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨x, rfl⟩ := hm
    show σ.hom ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x)) =
      (Algebra.Extension.CotangentSpace.map f).liftBaseChange K'
        ((1 : K') ⊗ₜ[K] ((1 : K) ⊗ₜ[A.Ring] KaehlerDifferential.D R A.Ring x))
    rw [hgen x]
    simp [LinearMap.liftBaseChange_tmul, Algebra.Extension.CotangentSpace.map_tmul]
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]

set_option backward.isDefEq.respectTransparency.types false in
private theorem affineCotangentSpaceIso_hom_eq
    {R R' K K' : Type u} [CommRing R] [CommRing R'] [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R' K'] [Algebra K K'] [Algebra R R'] [Algebra R K']
    [IsScalarTower R R' K']
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i] (p : P ⟶ S)
    {aS : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion aS]
    {A : Algebra.Extension.{u} R K} {a : Spec (CommRingCat.of A.Ring) ⟶ P} [IsOpenImmersion a]
    {v : Spec (CommRingCat.of K) ⟶ W}
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring K))) i a)
    {aS' : Spec (CommRingCat.of R') ⟶ S} [IsOpenImmersion aS']
    {A' : Algebra.Extension.{u} R' K'} {a' : Spec (CommRingCat.of A'.Ring) ⟶ P}
    [IsOpenImmersion a'] {v' : Spec (CommRingCat.of K') ⟶ W}
    (ha' : a' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R' A'.Ring)) ≫ aS')
    (hA' : IsPullback v' (Spec.map (CommRingCat.ofHom (algebraMap A'.Ring K'))) i a')
    (f : A.Hom A')
    (hσK : Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v = v')
    (hσamb : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = a') :
    let e := Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors p aS A a v ha hA).1)
    let e' := Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors p aS' A' a' v' ha' hA').1)
    (affineModuleIsoOfTildeIso ((affinePulledTildeIso v v' hσK e e').symm ≪≫ e')).hom =
      ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map f).liftBaseChange K') :=
  affineCotangentSpaceIso_ext f _ (fun x =>
    affineCotangentSpaceIso_gen p ha hA ha' hA' f hσK hσamb x)

set_option backward.isDefEq.respectTransparency.types false in
/-- Conormal factor compatibility under a morphism of affine setups: the
module isomorphism induced by the pulled-back conormal factor and the primed
factor is the base-changed cotangent map of `f`. The degree-`0` analogue is
`affineCotangentSpaceIso_hom_eq`; here the section calculation is on ideal
classes, using surjectivity of `Algebra.Extension.Cotangent.mk`. -/
private theorem affineCotangentIso_hom_eq
    {R R' K K' : Type u} [CommRing R] [CommRing R'] [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R' K'] [Algebra K K'] [Algebra R R'] [Algebra R K']
    [IsScalarTower R R' K']
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i] (p : P ⟶ S)
    {aS : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion aS]
    {A : Algebra.Extension.{u} R K} {a : Spec (CommRingCat.of A.Ring) ⟶ P} [IsOpenImmersion a]
    {v : Spec (CommRingCat.of K) ⟶ W}
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring K))) i a)
    {aS' : Spec (CommRingCat.of R') ⟶ S} [IsOpenImmersion aS']
    {A' : Algebra.Extension.{u} R' K'} {a' : Spec (CommRingCat.of A'.Ring) ⟶ P}
    [IsOpenImmersion a'] {v' : Spec (CommRingCat.of K') ⟶ W}
    (ha' : a' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R' A'.Ring)) ≫ aS')
    (hA' : IsPullback v' (Spec.map (CommRingCat.ofHom (algebraMap A'.Ring K'))) i a')
    (f : A.Hom A')
    (hσK : Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v = v')
    (hσamb : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = a') :
    let e₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec
      (affineChartCotangentFactors p aS A a v ha hA).2))
    let e₁' := Classical.choose (ExistsUnique.exists (Classical.choose_spec
      (affineChartCotangentFactors p aS' A' a' v' ha' hA').2))
    (affineModuleIsoOfTildeIso ((affinePulledTildeIso v v' hσK e₁ e₁').symm ≪≫ e₁')).hom =
      ModuleCat.ofHom ((Algebra.Extension.Cotangent.map f).liftBaseChange K') := by
  subst hσK
  subst hσamb
  intro e₁ e₁'
  have hfker : ∀ x : A.ker, f.toRingHom x.1 ∈ A'.ker := by
    intro x
    have hx0 : algebraMap A.Ring K x.1 = 0 := RingHom.mem_ker.mp x.2
    have h0 : algebraMap A'.Ring K' (f.toRingHom x.1) = 0 := by
      rw [f.algebraMap_toRingHom, hx0, map_zero]
    exact RingHom.mem_ker.mpr h0
  have hle : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a) ''ᵁ ⊤ ≤ a ''ᵁ ⊤ := by
    have hsub : ((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a) ''ᵁ
          (⊤ : (Spec (CommRingCat.of A'.Ring)).Opens) : Set P) ⊆
        (a ''ᵁ (⊤ : (Spec (CommRingCat.of A.Ring)).Opens) : Set P) := by
      simp only [Scheme.Hom.coe_image]
      intro pt hpt
      obtain ⟨x', -, hx'⟩ := hpt
      refine ⟨(Spec.map (CommRingCat.ofHom f.toRingHom)) x', Set.mem_univ _, ?_⟩
      rw [← hx']
      rfl
    exact hsub
  let U : P.Opens := a ''ᵁ ⊤
  let U' : P.Opens := (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a) ''ᵁ ⊤
  have hU : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (v ≫ i) ⁻¹ᵁ U := by
    dsimp only [U]
    rw [hA.w]
    change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap A.Ring K))) ⁻¹ᵁ (a ⁻¹ᵁ (a ''ᵁ ⊤))
    rw [a.preimage_image_eq, Scheme.Hom.preimage_top]
  have hU' : (⊤ : (Spec (CommRingCat.of K')).Opens) ≤
      ((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ≫ i) ⁻¹ᵁ U' := by
    dsimp only [U']
    rw [hA'.w]
    change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap A'.Ring K'))) ⁻¹ᵁ
      ((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a) ⁻¹ᵁ
        ((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a) ''ᵁ ⊤))
    rw [(Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a).preimage_image_eq,
      Scheme.Hom.preimage_top]
  let eA := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).commRingCatIsoToRingEquiv
  let eA' := (((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a).appIso ⊤ ≪≫
    Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).commRingCatIsoToRingEquiv)
  have heA : ∀ x : A.Ring, eA'.symm (f.toRingHom x) =
      P.sheaf.presheaf.map (homOfLE hle).op (eA.symm x) := by
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom)) :=
      IsOpenImmersion.of_comp _ a
    have hΓσ : (Spec.map (CommRingCat.ofHom f.toRingHom)).app ⊤ ≫
        (Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom =
        (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).hom ≫
          CommRingCat.ofHom f.toRingHom := by
      have hnat := Scheme.SpecΓIdentity.hom.naturality
        (CommRingCat.ofHom f.toRingHom)
      simp only [Scheme.SpecΓIdentity_hom_app, CategoryTheory.Functor.comp_map,
        CategoryTheory.Functor.rightOp_map, CategoryTheory.Functor.id_map,
        Scheme.Γ_map_op] at hnat
      exact hnat
    have hσstep : (Spec (CommRingCat.of A.Ring)).presheaf.map
          (homOfLE (le_top : (Spec.map (CommRingCat.ofHom f.toRingHom)) ''ᵁ ⊤ ≤ ⊤)).op ≫
        ((Spec.map (CommRingCat.ofHom f.toRingHom)).appIso ⊤).hom ≫
          (Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom =
        (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).hom ≫
          CommRingCat.ofHom f.toRingHom := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE]
      simp only [← Category.assoc]
      rw [(Spec.map (CommRingCat.ofHom f.toRingHom)).naturality]
      simp only [← Category.assoc, ← Functor.map_comp]
      convert hΓσ using 1
      conv_rhs => rw [← Category.comp_id ((Spec.map (CommRingCat.ofHom f.toRingHom)).app ⊤),
        ← CategoryTheory.Functor.map_id]
      congr 1
    have hmor : P.sheaf.presheaf.map (homOfLE hle).op ≫
        (((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a).appIso ⊤ ≪≫
          Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom) =
        ((a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).hom) ≫
          CommRingCat.ofHom f.toRingHom := by
      have hnat := Scheme.Hom.appIso_hom_naturality (f := a)
        (i := (homOfLE (le_top :
          (Spec.map (CommRingCat.ofHom f.toRingHom)) ''ᵁ ⊤ ≤ ⊤)).op)
      simp only [Scheme.Hom.opensFunctor_map_homOfLE, CategoryTheory.Functor.op_map,
        Quiver.Hom.unop_op] at hnat
      calc P.sheaf.presheaf.map (homOfLE hle).op ≫
            (((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a).appIso ⊤ ≪≫
              Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom)
          = P.sheaf.presheaf.map (homOfLE hle).op ≫
              (P.presheaf.mapIso (eqToIso (by simp)).op).hom ≫
                (a.appIso ((Spec.map (CommRingCat.ofHom f.toRingHom)) ''ᵁ ⊤)).hom ≫
                  ((Spec.map (CommRingCat.ofHom f.toRingHom)).appIso ⊤).hom ≫
                    (Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom := by
            simp only [Scheme.Hom.comp_appIso, Iso.trans_hom, Functor.mapIso_hom,
              Category.assoc]
        _ = (a.appIso ⊤).hom ≫
              (Spec (CommRingCat.of A.Ring)).presheaf.map
                (homOfLE (le_top :
                  (Spec.map (CommRingCat.ofHom f.toRingHom)) ''ᵁ ⊤ ≤ ⊤)).op ≫
                ((Spec.map (CommRingCat.ofHom f.toRingHom)).appIso ⊤).hom ≫
                  (Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom := by
            simp only [← Category.assoc, ← Functor.map_comp, ← hnat]
            congr
            simp only [Functor.mapIso_hom, Iso.op_hom, CategoryTheory.eqToIso.inv,
              ← Functor.map_comp, CategoryTheory.homOfLE_op_comp_eqToHom]
            congr
            show P.presheaf.map (homOfLE hle).op ≫
                P.presheaf.map ((eqToIso _).hom.op) = P.presheaf.map (homOfLE _).op
            rw [← Functor.map_comp]
            congr 1
        _ = ((a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).hom) ≫
              CommRingCat.ofHom f.toRingHom := by
            simp only [← Category.assoc, hσstep, Iso.trans_hom]
    intro x
    apply eA'.injective
    rw [RingEquiv.apply_symm_apply]
    have happ := ConcreteCategory.congr_hom hmor (eA.symm x)
    have heA'apply : ∀ y, eA' y = ConcreteCategory.hom
        (((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a).appIso ⊤ ≪≫
          Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom) y := fun y => rfl
    have happ2 : ConcreteCategory.hom
        (((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a).appIso ⊤ ≪≫
          Scheme.ΓSpecIso (CommRingCat.of A'.Ring)).hom)
        (ConcreteCategory.hom (P.sheaf.presheaf.map (homOfLE hle).op) (eA.symm x)) =
        f.toRingHom (eA (eA.symm x)) := happ
    rw [heA'apply, happ2, RingEquiv.apply_symm_apply]
  have hspec1raw := Classical.choose_spec (ExistsUnique.exists (Classical.choose_spec
    (affineChartCotangentFactors p aS A a v ha hA).2))
  have hspec1 : ∀ x : A.ker, e₁.hom.app ⊤
      (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app ⊤
        (((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf).app ⊤
          ((v ≫ i).pullbackSectionsLE i.ker.sheaf U ⊤ hU
            (i.ker.sectionMk (eA.symm x.1)
              (Classical.choose (affineChartCotangentFactors p aS A a v ha hA).2 x))))) =
      tilde.toOpen (R := CommRingCat.of K) (ModuleCat.of K A.Cotangent) ⊤
        (Algebra.Extension.Cotangent.mk x) := by
    intro x
    have h := hspec1raw x
    simpa only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply] using h
  have hspec1'raw := Classical.choose_spec (ExistsUnique.exists (Classical.choose_spec
    (affineChartCotangentFactors p aS' A' (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
      (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2))
  have hspec1' : ∀ x : A'.ker, e₁'.hom.app ⊤
      (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)).map
          i.conormalObjIsoPullbackKer.inv).app ⊤
        (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)
            i).inv.app i.ker.sheaf).app ⊤
          (((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ≫ i).pullbackSectionsLE
            i.ker.sheaf U' ⊤ hU'
            (i.ker.sectionMk (eA'.symm x.1)
              (Classical.choose (affineChartCotangentFactors p aS' A'
                (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
                (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2 x))))) =
      tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' A'.Cotangent) ⊤
        (Algebra.Extension.Cotangent.mk x) := by
    intro x
    have h := hspec1'raw x
    simpa only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply] using h
  have hds : ∀ x : A.ker,
      i.ker.sectionMk (eA'.symm (f.toRingHom x.1))
          (Classical.choose (affineChartCotangentFactors p aS' A'
            (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
            (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2
            ⟨f.toRingHom x.1, hfker x⟩) =
        i.ker.sheaf.presheaf.map (homOfLE hle).op
          (i.ker.sectionMk (eA.symm x.1)
            (Classical.choose (affineChartCotangentFactors p aS A a v ha hA).2 x)) := by
    intro x
    have hmap : i.ker.sheaf.presheaf.map (homOfLE hle).op
          (i.ker.sectionMk (eA.symm x.1)
            (Classical.choose (affineChartCotangentFactors p aS A a v ha hA).2 x)) =
        i.ker.sectionMk (P.sheaf.presheaf.map (homOfLE hle).op (eA.symm x.1))
          (i.ker.map_mem_sections (homOfLE hle)
            (Classical.choose (affineChartCotangentFactors p aS A a v ha hA).2 x)) := by
      apply i.ker.sheafι_app_injective U'
      simp only [Scheme.IdealSheafData.sheafι_app_map,
        Scheme.IdealSheafData.sheafι_app_sectionMk]
      rfl
    rw [hmap]
    apply (i.ker.sectionMk_inj _ _).mpr
    exact heA x.1
  have hcomp : (Scheme.Modules.pullbackComp
        (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) i).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
        ((Scheme.Modules.pullback i).obj i.ker.sheaf) =
      (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) (v ≫ i)).inv.app
        i.ker.sheaf ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
          ((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf) :=
    (Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
      (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v i i.ker.sheaf).symm
  have hconorm : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)).map
        i.conormalObjIsoPullbackKer.inv ≫
      (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
        i.conormal.obj =
      (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
        ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
          ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv) :=
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.naturality
      i.conormalObjIsoPullbackKer.inv
  have hmorph : (Scheme.Modules.pullbackComp
        (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) i).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)).map
        i.conormalObjIsoPullbackKer.inv ≫
      (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
        i.conormal.obj ≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e₁.hom =
      (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) (v ≫ i)).inv.app
        i.ker.sheaf ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
          ((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf ≫
            (Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv ≫ e₁.hom) := by
    calc (Scheme.Modules.pullbackComp
          (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) i).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)).map
          i.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
          i.conormal.obj ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e₁.hom
        = (Scheme.Modules.pullbackComp
            (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) i).inv.app i.ker.sheaf ≫
          (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)).map
              i.conormalObjIsoPullbackKer.inv ≫
            (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
              i.conormal.obj) ≫
            (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e₁.hom) := by
          simp only [← Category.assoc]
      _ = (Scheme.Modules.pullbackComp
            (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) i).inv.app i.ker.sheaf ≫
          (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
              ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≫
            (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
              ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv)) ≫
            (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e₁.hom) := by
          rw [hconorm]
      _ = ((Scheme.Modules.pullbackComp
            (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) i).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
            ((Scheme.Modules.pullback i).obj i.ker.sheaf)) ≫
          ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
              ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv) ≫
            (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e₁.hom) := by
          simp only [← Category.assoc]
      _ = ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')))
            (v ≫ i)).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
            ((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf)) ≫
          ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
              ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv) ≫
            (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e₁.hom) := by
          rw [hcomp]
          rfl
      _ = (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')))
            (v ≫ i)).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
            ((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf ≫
              (Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv ≫ e₁.hom) := by
          simp only [Functor.map_comp, Category.assoc]
  let sec' : A.ker → Γ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)).obj i.conormal.obj, ⊤) :=
    fun x => ((Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)).map
        i.conormalObjIsoPullbackKer.inv).app ⊤
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)
          i).inv.app i.ker.sheaf).app ⊤
        (((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ≫ i).pullbackSectionsLE
          i.ker.sheaf U' ⊤ hU'
          (i.ker.sectionMk (eA'.symm (f.toRingHom x.1))
            (Classical.choose (affineChartCotangentFactors p aS' A'
              (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
              (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2
              ⟨f.toRingHom x.1, hfker x⟩))))
  have hVle : ((v ≫ i) ⁻¹ᵁ U') ≤ ((v ≫ i) ⁻¹ᵁ U) :=
    Set.preimage_mono hle
  have hVleTop : ((v ≫ i) ⁻¹ᵁ U') ≤ ⊤ := le_top
  have hkey : ∀ x : A.ker, (affinePulledTildeIso v
        (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) rfl e₁ e₁').hom.app ⊤ (sec' x) =
      tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.Cotangent)) ⊤
        ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) := by
    intro x
    have hsecx : sec' x = ((Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)).map
          i.conormalObjIsoPullbackKer.inv).app ⊤
        (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)
            i).inv.app i.ker.sheaf).app ⊤
          ((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ (v ≫ i)).pullbackSectionsLE
            i.ker.sheaf U' ⊤ (hU'.trans (Set.preimage_mono le_rfl))
            (i.ker.sectionMk (eA'.symm (f.toRingHom x.1))
              (Classical.choose (affineChartCotangentFactors p aS' A'
                (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
                (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2
                ⟨f.toRingHom x.1, hfker x⟩)))) := rfl
    have hsec : ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
          e₁.hom).app ⊤
        (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K'))) v).inv.app
            i.conormal.obj).app ⊤ (sec' x)) =
      (Spec.map (CommRingCat.ofHom (algebraMap K K'))).pullbackSectionsLE
        (tilde (ModuleCat.of K A.Cotangent)) ⊤ ⊤ le_top
        (tilde.toOpen (R := CommRingCat.of K) (ModuleCat.of K A.Cotangent) ⊤
          (Algebra.Extension.Cotangent.mk x)) := by
      calc ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
              e₁.hom).app ⊤
            (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')))
              v).inv.app i.conormal.obj).app ⊤ (sec' x))
          = ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
              e₁.hom).app ⊤
            (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
                ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv)).app ⊤
            (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
                ((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf)).app ⊤
              (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')))
                (v ≫ i)).inv.app i.ker.sheaf).app ⊤
                ((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ (v ≫ i)).pullbackSectionsLE
                  i.ker.sheaf U' ⊤ (hU'.trans (Set.preimage_mono le_rfl))
                  (i.ker.sectionMk (eA'.symm (f.toRingHom x.1))
                    (Classical.choose (affineChartCotangentFactors p aS' A'
                      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
                      (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2
                      ⟨f.toRingHom x.1, hfker x⟩)))))) := by
            have h1 := congrArg (fun φ => φ.app ⊤
              (((Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ≫ i).pullbackSectionsLE
                i.ker.sheaf U' ⊤ hU'
                (i.ker.sectionMk (eA'.symm (f.toRingHom x.1))
                  (Classical.choose (affineChartCotangentFactors p aS' A'
                    (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
                    (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2
                    ⟨f.toRingHom x.1, hfker x⟩)))) hmorph
            simp only [Scheme.Modules.Hom.comp_app, Function.comp_apply,
              CategoryTheory.Functor.map_comp] at h1
            rw [hsecx]
            exact h1
        _ = ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
              e₁.hom).app ⊤
            (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
                ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv)).app ⊤
            (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
                ((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf)).app ⊤
              ((Spec.map (CommRingCat.ofHom (algebraMap K K'))).pullbackSectionsLE
                ((Scheme.Modules.pullback (v ≫ i)).obj i.ker.sheaf)
                (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens)) ⊤ hU'
                ((v ≫ i).pullbackSectionsLE i.ker.sheaf U'
                  (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens)) le_rfl
                  (i.ker.sectionMk (eA'.symm (f.toRingHom x.1))
                    (Classical.choose (affineChartCotangentFactors p aS' A'
                      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
                      (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2
                      ⟨f.toRingHom x.1, hfker x⟩)))))) := by
            simp only [Scheme.Modules.Hom.comp_app, Function.comp_apply]
            exact congrArg (fun s => ((Scheme.Modules.pullback
                (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e₁.hom).app ⊤
                (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
                    ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv)).app ⊤
                (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
                    ((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf)).app ⊤ s)))
              (Scheme.Hom.pullbackSectionsLE_comp (v ≫ i) i.ker.sheaf U'
                (Spec.map (CommRingCat.ofHom (algebraMap K K')))
                (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                le_rfl hU'
                (i.ker.sectionMk (eA'.symm (f.toRingHom x.1))
                  (Classical.choose (affineChartCotangentFactors p aS' A'
                    (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
                    (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2
                    ⟨f.toRingHom x.1, hfker x⟩)))
        _ = (Spec.map (CommRingCat.ofHom (algebraMap K K'))).pullbackSectionsLE
              (tilde (ModuleCat.of K A.Cotangent))
              (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens)) ⊤ hU'
              (e₁.hom.app (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app
                  (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                  (((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf).app
                    (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                    ((v ≫ i).pullbackSectionsLE i.ker.sheaf U'
                      (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens)) le_rfl
                      (i.ker.sectionMk (eA'.symm (f.toRingHom x.1))
                        (Classical.choose (affineChartCotangentFactors p aS' A'
                          (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
                          (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2
                          ⟨f.toRingHom x.1, hfker x⟩)))))) := by
            rw [Scheme.Hom.pullbackSectionsLE_naturality]
            exact (congrArg (fun t => ((Scheme.Modules.pullback
                (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map e₁.hom).app ⊤ t)
              (Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _
                ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv) _)).trans
              (Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ e₁.hom _)
        _ = (Spec.map (CommRingCat.ofHom (algebraMap K K'))).pullbackSectionsLE
              (tilde (ModuleCat.of K A.Cotangent)) ⊤ ⊤ le_top
              (tilde.toOpen (R := CommRingCat.of K) (ModuleCat.of K A.Cotangent) ⊤
                (Algebra.Extension.Cotangent.mk x)) := by
            rw [← Scheme.Hom.pullbackSectionsLE_map
              (g := Spec.map (CommRingCat.ofHom (algebraMap K K')))
              (M := tilde (ModuleCat.of K A.Cotangent)) (U := ⊤) (V := ⊤)
              (i := homOfLE hVleTop) (hV' := hU')]
            congr 1
            have ht : (((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf).app
                  (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens)))
                ((v ≫ i).pullbackSectionsLE i.ker.sheaf U'
                  (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens)) le_rfl
                  (i.ker.sectionMk (eA'.symm (f.toRingHom x.1))
                    (Classical.choose (affineChartCotangentFactors p aS' A'
                      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a)
                      (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) ha' hA').2
                      ⟨f.toRingHom x.1, hfker x⟩))) =
              ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf)).presheaf.map
                (homOfLE hVleTop).op
                (((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf).app ⊤
                  ((v ≫ i).pullbackSectionsLE i.ker.sheaf U ⊤ hU
                    (i.ker.sectionMk (eA.symm x.1)
                      (Classical.choose (affineChartCotangentFactors p aS A a v ha hA).2 x)))) := by
              rw [hds x, Scheme.Hom.pullbackSectionsLE_map (hV := hVle),
                ← Scheme.Hom.presheaf_map_pullbackSectionsLE]
              exact PresheafOfModules.naturality_apply
                ((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf).val (homOfLE hVleTop).op
                ((v ≫ i).pullbackSectionsLE i.ker.sheaf U ⊤ hU
                  (i.ker.sectionMk (eA.symm x.1)
                    (Classical.choose (affineChartCotangentFactors p aS A a v ha hA).2 x)))
            rw [ht]
            rw [show e₁.hom.app (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                  (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app
                    (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens))
                    (((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj
                        i.ker.sheaf)).presheaf.map (homOfLE hVleTop).op
                      (((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf).app ⊤
                        ((v ≫ i).pullbackSectionsLE i.ker.sheaf U ⊤ hU
                          (i.ker.sectionMk (eA.symm x.1)
                            (Classical.choose (affineChartCotangentFactors p aS A a v ha hA).2
                              x)))))) =
                (tilde (ModuleCat.of K A.Cotangent)).presheaf.map (homOfLE hVleTop).op
                  (e₁.hom.app ⊤
                    (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app ⊤
                      (((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf).app ⊤
                        ((v ≫ i).pullbackSectionsLE i.ker.sheaf U ⊤ hU
                          (i.ker.sectionMk (eA.symm x.1)
                            (Classical.choose (affineChartCotangentFactors p aS A a v ha hA).2
                              x)))))) from
              (congrArg (e₁.hom.app (((v ≫ i) ⁻¹ᵁ U' : (Spec (CommRingCat.of K)).Opens)))
                (PresheafOfModules.naturality_apply
                  ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).val
                  (homOfLE hVleTop).op
                  (((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf).app ⊤
                    ((v ≫ i).pullbackSectionsLE i.ker.sheaf U ⊤ hU
                      (i.ker.sectionMk (eA.symm x.1)
                        (Classical.choose (affineChartCotangentFactors p aS A a v ha hA).2 x)))))).trans
                (PresheafOfModules.naturality_apply e₁.hom.val (homOfLE hVleTop).op
                  (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app ⊤
                    (((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf).app ⊤
                      ((v ≫ i).pullbackSectionsLE i.ker.sheaf U ⊤ hU
                        (i.ker.sectionMk (eA.symm x.1)
                          (Classical.choose (affineChartCotangentFactors p aS A a v ha hA).2
                            x)))))), hspec1 x]
    simp only [affinePulledTildeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
      Scheme.Modules.Hom.id_app]
    show ((tilde.functor (CommRingCat.of K')).map
          (ModuleCat.extendScalarsAlgebraMapIso (S := K') (ModuleCat.of K A.Cotangent)).hom).app ⊤
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K K'))).hom.app (ModuleCat.of K A.Cotangent) |>.app ⊤
          (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).map
            e₁.hom).app ⊤
            (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K K')))
              v).inv.app i.conormal.obj).app ⊤ (sec' x)))) =
      tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.Cotangent)) ⊤
        ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x)
    rw [hsec, Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSections_apply]
    exact (congrArg _ (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen
      (CommRingCat.ofHom (algebraMap K K')) (ModuleCat.of K A.Cotangent)
      (Algebra.Extension.Cotangent.mk x))).trans
      (affineTilde_extendScalars_hom_tmul (ModuleCat.of K A.Cotangent)
        (Algebra.Extension.Cotangent.mk x))
  let pulled : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v)).obj i.conormal.obj ≅
      (tilde.functor (CommRingCat.of K')).obj (ModuleCat.of K' (K' ⊗[K] A.Cotangent)) :=
    affinePulledTildeIso (F := i.conormal.obj) (M := ModuleCat.of K A.Cotangent)
      (M' := ModuleCat.of K' A'.Cotangent) v
      (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v) rfl e₁ e₁'
  let θiso : (tilde.functor (CommRingCat.of K')).obj (ModuleCat.of K' (K' ⊗[K] A.Cotangent)) ≅
      (tilde.functor (CommRingCat.of K')).obj (ModuleCat.of K' A'.Cotangent) :=
    pulled.symm ≪≫ e₁'
  let σiso : ModuleCat.of K' (K' ⊗[K] A.Cotangent) ≅ ModuleCat.of K' A'.Cotangent :=
    affineModuleIsoOfTildeIso θiso
  have hgen : ∀ x : A.ker, σiso.hom ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) =
      Algebra.Extension.Cotangent.mk ⟨f.toRingHom x.1, hfker x⟩ := by
    intro x
    have hinj : Function.Injective (tilde.toOpen (R := CommRingCat.of K')
        (ModuleCat.of K' A'.Cotangent) ⊤) := by
      rw [← tilde.isoTop_hom]
      exact (CategoryTheory.ConcreteCategory.bijective_of_isIso _).1
    apply hinj
    have step1 : tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' A'.Cotangent) ⊤
          (σiso.hom ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x)) =
        ((tilde.functor (CommRingCat.of K')).map σiso.hom).app ⊤
          (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.Cotangent)) ⊤
            ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x)) :=
      affineCotangentSpaceIso_gen_step1 σiso _
    have step2 : ((tilde.functor (CommRingCat.of K')).map σiso.hom).app ⊤
          (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.Cotangent)) ⊤
            ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x)) =
        θiso.hom.app ⊤
          (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.Cotangent)) ⊤
            ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x)) :=
      affineCotangentSpaceIso_gen_step2 σiso θiso (affineModuleIsoOfTildeIso_tilde_mapIso θiso) _
    have step3 : θiso.hom.app ⊤
          (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.Cotangent)) ⊤
            ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x)) =
        e₁'.hom.app ⊤ (pulled.inv.app ⊤
          (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.Cotangent)) ⊤
            ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x))) :=
      affineCotangentSpaceIso_gen_step3 θiso pulled e₁' rfl _
    have step4 : e₁'.hom.app ⊤ (pulled.inv.app ⊤
          (tilde.toOpen (R := CommRingCat.of K') (ModuleCat.of K' (K' ⊗[K] A.Cotangent)) ⊤
            ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x))) =
        e₁'.hom.app ⊤ (sec' x) :=
      affineCotangentSpaceIso_gen_step4 pulled e₁' (hkey x)
    exact step1.trans (step2.trans (step3.trans (step4.trans (hspec1' ⟨f.toRingHom x.1, hfker x⟩))))
  have hext : σiso.hom =
      ModuleCat.ofHom ((Algebra.Extension.Cotangent.map f).liftBaseChange K') := by
    have hgen' : ∀ x : A.ker, σiso.hom ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) =
        ((Algebra.Extension.Cotangent.map f).liftBaseChange K')
          ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) := by
      intro x
      rw [hgen x]
      simp [LinearMap.liftBaseChange_tmul, Algebra.Extension.Cotangent.map_mk]
    have hmem : ∀ m : K' ⊗[K] A.Cotangent, m ∈ Submodule.span K' (Set.range fun x : A.ker =>
        (1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) := by
      intro m
      induction m using TensorProduct.inductionOn with
      | tmul k' ω =>
        obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective ω
        have hkk : k' ⊗ₜ[K] Algebra.Extension.Cotangent.mk x =
            k' • ((1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) := by
          simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hkk]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
      | add y z hy hz => exact Submodule.add_mem _ hy hz
    have hspan : Submodule.span K' (Set.range fun x : A.ker =>
        (1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) = ⊤ :=
      eq_top_iff.mpr fun m _ => hmem m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    have hm : m ∈ Submodule.span K' (Set.range fun x : A.ker =>
        (1 : K') ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) := by
      rw [hspan]
      trivial
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨x, rfl⟩ := hm
      exact hgen' x
    | zero => simp
    | add x y _ _ hx hy => simp [map_add, hx, hy]
    | smul c x _ hx => simp [map_smul, hx]
  exact hext

/-- A term identification over `K'` is the transported unprimed one followed by the
associated sheaf of the module isomorphism recovered from their comparison. -/
private theorem affinePulledTildeIso_factor
    {K K' : Type u} [CommRing K] [CommRing K'] [Algebra K K']
    {W : Scheme.{u}} {F : W.Modules} {M : ModuleCat.{u} K} {M' : ModuleCat.{u} K'}
    (v : Spec (CommRingCat.of K) ⟶ W) (v' : Spec (CommRingCat.of K') ⟶ W)
    (hσ : Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ v = v')
    (e : (Scheme.Modules.pullback v).obj F ≅ (tilde.functor (CommRingCat.of K)).obj M)
    (e' : (Scheme.Modules.pullback v').obj F ≅ (tilde.functor (CommRingCat.of K')).obj M') :
    e' = affinePulledTildeIso v v' hσ e e' ≪≫ (tilde.functor (CommRingCat.of K')).mapIso
      (affineModuleIsoOfTildeIso ((affinePulledTildeIso v v' hσ e e').symm ≪≫ e')) := by
  rw [affineModuleIsoOfTildeIso_tilde_mapIso, Iso.self_symm_id_assoc]

/-- MISSING GENERAL FACT (base change): the affine orientation comparison is
compatible with a morphism of affine setups (ring maps compatible with the
presentations, their ambient maps, and the lifts). -/
theorem affCompTheta_baseChange
    {S C : Scheme.{u}} {f : C ⟶ S} {A D : LCICurveChart f}
    {R K L R' K' L' : Type u} [CommRing R] [CommRing K] [CommRing L]
    [CommRing R'] [CommRing K'] [CommRing L']
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    [Algebra R' K'] [Algebra R' L'] [Algebra K' L'] [IsScalarTower R' K' L']
    [Algebra.Etale K' L']
    [Algebra R R'] [Algebra K K'] [Algebra L L'] [Algebra R K'] [Algebra R L']
    [IsScalarTower R R' K'] [IsScalarTower R R' L']
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    {base' : Spec (CommRingCat.of R') ⟶ S} [IsOpenImmersion base']
    (U : AffineLCIChartPresentation A (B := K) base)
    (T : AffineLCIChartPresentation D (B := L) base)
    (U' : AffineLCIChartPresentation A (B := K') base')
    (T' : AffineLCIChartPresentation D (B := L') base')
    (r' : D.W ⟶ A.W)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ r')
    (hv' : Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ U'.source = T'.source ≫ r')
    (hr : r' ≫ A.e = D.e)
    (lift : U.extension.Hom T.extension) (lift' : U'.extension.Hom T'.extension)
    (resU : U.extension.Hom U'.extension) (resT : T.extension.Hom T'.extension)
    (hσR : Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ base = base')
    (hσK : Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ U.source = U'.source)
    (hσL : Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫ T.source = T'.source)
    (hσUamb : Spec.map (CommRingCat.ofHom resU.toRingHom) ≫ U.ambient = U'.ambient)
    (hσTamb : Spec.map (CommRingCat.ofHom resT.toRingHom) ≫ T.ambient = T'.ambient)
    (hKL : ∀ k : K, algebraMap L L' (algebraMap K L k) =
      algebraMap K' L' (algebraMap K K' k))
    (hlift : ∀ y : U.extension.Ring, resT.toRingHom (lift.toRingHom y) =
      lift'.toRingHom (resU.toRingHom y)) :
    by
      have h1 : Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫
            (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source) =
          Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ U'.source := by
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          show (algebraMap L L').comp (algebraMap K L) =
            (algebraMap K' L').comp (algebraMap K K') from RingHom.ext hKL,
          CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hσK]
      exact affCompTheta U' T' r' hv' lift' =
        ((Scheme.Modules.pullbackCongr h1.symm).app Line[A] ≪≫
          ((Scheme.Modules.pullbackComp
            (Spec.map (CommRingCat.ofHom (algebraMap L L')))
            (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)).app Line[A]).symm) ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap L L')))).mapIso
          (affCompTheta U T r' hv lift) ≪≫
        ((Scheme.Modules.pullbackCongr hσL.symm).app Line[D] ≪≫
          ((Scheme.Modules.pullbackComp
            (Spec.map (CommRingCat.ofHom (algebraMap L L'))) T.source).app Line[D]).symm).symm := by
  intro h1
  refine Eq.symm (affCompTheta_eq_of_spec U' T' r' hv' lift' _ ?_)
  intro hRel dP dQ CP CQ ρ αP αQ ΩP ΩQ EP0 EP1 EQ0 EQ1 hCP hCQ _ _ _ _ _ _ _ _
    isComparison srcTerms tgtTerms eP₀ eP₁ eQ₀ eQ₁ F pullbackTerm α β
  intro φ f hf Tr t0 t1 hT mb mc hm_b hm_c b c hb hc hb0 hb1 hc0 hc1 hisc hhom
  have hmain : ((Scheme.Modules.pullbackCongr h1.symm).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp
          (Spec.map (CommRingCat.ofHom (algebraMap L L')))
          (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)).app Line[A]).symm) ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap L L')))).mapIso
        (affCompTheta U T r' hv lift) ≪≫
      ((Scheme.Modules.pullbackCongr hσL.symm).app Line[D] ≪≫
        ((Scheme.Modules.pullbackComp
          (Spec.map (CommRingCat.ofHom (algebraMap L L'))) T.source).app Line[D]).symm).symm =
      affCompTheta U' T' r' hv' lift' := by
    letI : SmoothOfRelativeDimension A.d A.p := A.smooth
    letI : SmoothOfRelativeDimension D.d D.p := D.smooth
    letI : IsOpenImmersion U.source := U.sourceOpen
    letI : IsOpenImmersion T.source := T.sourceOpen
    letI : IsOpenImmersion U.ambient := U.ambientOpen
    letI : IsOpenImmersion T.ambient := T.ambientOpen
    letI : Algebra.Smooth R U.extension.Ring := U.smooth
    letI : Algebra.Smooth R T.extension.Ring := T.smooth
    have hnormU := affine_orientation_comparison base r' A.p D.p A.d D.d A.positive
      D.positive A.i D.i A.regular D.regular A.conormalRank D.conormalRank
      U.source T.source hv U.extension T.extension U.ambient T.ambient
      U.overBase T.overBase U.cartesian T.cartesian lift
    obtain ⟨hCPu, hCQu, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8⟩ := hnormU.1
    letI := hi1
    letI := hi2
    letI := hi3
    letI := hi4
    letI := hi5
    letI := hi6
    letI := hi7
    letI := hi8
    obtain ⟨f0, hisc0, hf0, Tr0, t00, t10, hT0, mb0, mc0, hmb0, hmc0, b0, c0, hb0q,
      hc0q, hb00, hb01, hc00, hc01, hhom0⟩ := (hnormU.2 hCPu hCQu).1
    obtain ⟨H0⟩ := hhom0
    letI := hf0
    letI := hb0q
    letI := hc0q
    have hunp := affCompTheta_spec U T r' hv lift hCPu hCQu lift f0 Tr0 t00 t10 hT0
      mb0 mc0 hmb0 hmc0 b0 c0 hb00 hb01 hc00 hc01 hisc0 H0
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion D.i := D.regular.1
    letI : IsOpenImmersion U'.source := U'.sourceOpen
    letI : IsOpenImmersion T'.source := T'.sourceOpen
    letI : IsOpenImmersion U'.ambient := U'.ambientOpen
    letI : IsOpenImmersion T'.ambient := T'.ambientOpen
    letI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
    letI : Smooth D.p := SmoothOfRelativeDimension.smooth D.d D.p
    -- Spec(L → L') is an open immersion, hence flat.
    have hσopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap L L'))) := by
      have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫ T.source) := by
        rw [hσL]; infer_instance
      exact IsOpenImmersion.of_comp _ T.source
    have hLL' : Module.Flat L L' :=
      RingHom.flat_algebraMap_iff.mp
        ((Flat.SpecMap_iff (f := CommRingCat.ofHom (algebraMap L L'))).mp inferInstance)
    letI : Flat (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    letI : Flat (Spec.map (CommRingCat.ofHom (algebraMap K' L'))) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    -- The module isomorphisms comparing the transported and the primed factors.
    let eP0u := Classical.choose (ExistsUnique.exists (affineChartCotangentFactors A.p base
      U.extension U.ambient U.source U.overBase U.cartesian).1)
    let eP1u := Classical.choose (ExistsUnique.exists (Classical.choose_spec
      (affineChartCotangentFactors A.p base U.extension U.ambient U.source U.overBase
        U.cartesian).2))
    let eQ0u := Classical.choose (ExistsUnique.exists (affineChartCotangentFactors D.p base
      T.extension T.ambient T.source T.overBase T.cartesian).1)
    let eQ1u := Classical.choose (ExistsUnique.exists (Classical.choose_spec
      (affineChartCotangentFactors D.p base T.extension T.ambient T.source T.overBase
        T.cartesian).2))
    let u₀ := affineModuleIsoOfTildeIso
      ((affinePulledTildeIso U.source U'.source hσK eP0u eP₀).symm ≪≫ eP₀)
    let u₁ := affineModuleIsoOfTildeIso
      ((affinePulledTildeIso U.source U'.source hσK eP1u eP₁).symm ≪≫ eP₁)
    let v₀ := affineModuleIsoOfTildeIso
      ((affinePulledTildeIso T.source T'.source hσL eQ0u eQ₀).symm ≪≫ eQ₀)
    let v₁ := affineModuleIsoOfTildeIso
      ((affinePulledTildeIso T.source T'.source hσL eQ1u eQ₁).symm ≪≫ eQ₁)
    have hu₀ : u₀.hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map resU).liftBaseChange K') :=
      affineCotangentSpaceIso_hom_eq A.p U.overBase U.cartesian U'.overBase U'.cartesian resU
        hσK hσUamb
    have hu₁ : u₁.hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map resU).liftBaseChange K') :=
      affineCotangentIso_hom_eq A.p U.overBase U.cartesian U'.overBase U'.cartesian resU
        hσK hσUamb
    have hv₀ : v₀.hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map resT).liftBaseChange L') :=
      affineCotangentSpaceIso_hom_eq D.p T.overBase T.cartesian T'.overBase T'.cartesian resT
        hσL hσTamb
    have hv₁ : v₁.hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map resT).liftBaseChange L') :=
      affineCotangentIso_hom_eq D.p T.overBase T.cartesian T'.overBase T'.cartesian resT
        hσL hσTamb
    obtain ⟨τ₀, hτ₀⟩ := exists_iterated_baseChange_iso hKL U.extension.CotangentSpace
    obtain ⟨τ₁, hτ₁⟩ := exists_iterated_baseChange_iso hKL U.extension.Cotangent
    obtain ⟨hcc₀, hcc₁⟩ := extension_cotangent_map_comm U.extension U'.extension T.extension
      T'.extension resU resT lift lift' hKL hlift
    -- The cotangent chain isomorphisms and the transported roof (C1).
    obtain ⟨W, hW₀, hW₁⟩ := exists_cotangent_chainIso_twoStep (L := L) (L' := L')
      U.extension U'.extension resU u₀ hu₀ u₁ hu₁ τ₀ hτ₀ τ₁ hτ₁
    obtain ⟨V, hV₀, hV₁⟩ := exists_cotangent_chainIso_single T.extension T'.extension resT
      v₀ hv₀ v₁ hv₁
    obtain ⟨hb'q, hc'q, hf'q, hb'0, hb'1, hc'0, hc'1, ⟨hhom'⟩⟩ :=
      roof_extendScalars_transport W V b0 c0 f0 hb00 hb01 hc00 hc01 H0
    have hisc' := cotangent_chainIso_comparison U.extension U'.extension T.extension
      T'.extension resU resT lift lift' u₀ hu₀ u₁ hu₁ τ₀ hτ₀ τ₁ hτ₁ v₀ hv₀ v₁ hv₁ hcc₀ hcc₁
      W V hW₀ hW₁ hV₀ hV₁ f0 hisc0.1 hisc0.2
    have hT' := hasTwoTermProjectiveRanks_extendScalars (B := L') hT0
    have hspec'0 := affCompTheta_spec U' T' r' hv' lift' hCP hCQ lift'
      (W.inv ≫ (cochainComplexExtendScalars L L').map f0 ≫ V.hom) _ t00 t10 hT'
      mb0 mc0 hmb0 hmc0 ((cochainComplexExtendScalars L L').map b0 ≫ W.hom)
      ((cochainComplexExtendScalars L L').map c0 ≫ V.hom) hb'0 hb'1 hc'0 hc'1 hisc' hhom'
    -- Instances for the determinant transport.
    letI := hCPu.finite₀
    letI := hCPu.projective₀
    letI := hCPu.finite₁
    letI := hCPu.projective₁
    letI := hCQu.finite₀
    letI := hCQu.projective₀
    letI := hCQu.finite₁
    letI := hCQu.projective₁
    letI := hCP.finite₁
    letI := hCP.projective₁
    letI := hCQ.finite₁
    letI := hCQ.projective₁
    have hRelu : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    letI : Module.FinitePresentation L
        (((HomologicalComplex.double
            (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRelu).X (-1)).exteriorPower
          (A.d - 1)) :=
      @Module.finitePresentation_of_projective L _ _ _ _ (exteriorPower.instProjective _)
        exteriorPower.instFinite
    letI : Module.FinitePresentation L
        (((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex)
            hRelu).X (-1)).exteriorPower (D.d - 1)) :=
      @Module.finitePresentation_of_projective L _ _ _ _ (exteriorPower.instProjective _)
        exteriorPower.instFinite
    letI : Module.FinitePresentation L'
        ((ModuleCat.of L' (L' ⊗[L] ((HomologicalComplex.double
            (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRelu).X (-1)))).exteriorPower
          (A.d - 1)) :=
      @Module.finitePresentation_of_projective L' _ _ _ _ (exteriorPower.instProjective _)
        exteriorPower.instFinite
    letI : Module.FinitePresentation L'
        ((ModuleCat.of L' (L' ⊗[L] ((HomologicalComplex.double
            (ModuleCat.ofHom T.extension.cotangentComplex) hRelu).X (-1)))).exteriorPower
          (D.d - 1)) :=
      @Module.finitePresentation_of_projective L' _ _ _ _ (exteriorPower.instProjective _)
        exteriorPower.instFinite
    letI : Module.FinitePresentation L' ((CP.X (-1)).exteriorPower (A.d - 1)) :=
      @Module.finitePresentation_of_projective L' _ _ _ _ (exteriorPower.instProjective _)
        exteriorPower.instFinite
    letI : Module.FinitePresentation L' ((CQ.X (-1)).exteriorPower (D.d - 1)) :=
      @Module.finitePresentation_of_projective L' _ _ _ _ (exteriorPower.instProjective _)
        exteriorPower.instFinite
    -- Source factors (C2) and target factors (C3).
    have hh : Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K L)) =
        Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K K')) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        show (algebraMap L L').comp (algebraMap K L) =
          (algebraMap K' L').comp (algebraMap K K') from RingHom.ext hKL]
    have hfacP₀ := affineTildePullbackTerm_factor_square U.source U'.source hσK eP0u eP₀ u₀
      (affinePulledTildeIso_factor U.source U'.source hσK eP0u eP₀)
      (HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRelu (by decide)).symm
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm hh h1 τ₀ hτ₀
    have hfacP₁ := affineTildePullbackTerm_factor_square U.source U'.source hσK eP1u eP₁ u₁
      (affinePulledTildeIso_factor U.source U'.source hσK eP1u eP₁)
      (HomologicalComplex.doubleXIso₀
        (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRelu).symm
      (HomologicalComplex.doubleXIso₀ dP hRel).symm hh h1 τ₁ hτ₁
    have hfacQ₀ := affineTildePullbackTerm_factor_single T.source T'.source hσL eQ0u eQ₀ v₀
      (affinePulledTildeIso_factor T.source T'.source hσL eQ0u eQ₀)
      (HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom T.extension.cotangentComplex) hRelu (by decide)).symm
      (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm
    have hfacQ₁ := affineTildePullbackTerm_factor_single T.source T'.source hσL eQ1u eQ₁ v₁
      (affinePulledTildeIso_factor T.source T'.source hσL eQ1u eQ₁)
      (HomologicalComplex.doubleXIso₀
        (ModuleCat.ofHom T.extension.cotangentComplex) hRelu).symm
      (HomologicalComplex.doubleXIso₀ dQ hRel).symm
    have hαeq := affineLocalDeterminantTilde_transport A.p A.i A.d A.regular A.positive
      A.conormalRank h1 _ _ _ _ _ _ _ _ _ _ hfacP₀ hfacP₁
    have hβeq := affineLocalDeterminantTilde_transport D.p D.i D.d D.regular D.positive
      D.conormalRank hσL _ _ _ _ _ _ _ _ _ _ hfacQ₀ hfacQ₁
    -- The determinant of the transported roof (pullbackForm) and the middle step.
    have := quasiIso_cochainComplexExtendScalars_map (B := L') b0
    have := quasiIso_cochainComplexExtendScalars_map (B := L') c0
    have := quasiIso_cochainComplexExtendScalars_map (B := L') f0
    have hPF := fun (hL' : Nontrivial L') =>
      haveI : Nontrivial L := (algebraMap L L').domain_nontrivial
      affineTwoTermDetIso_baseChange_pullbackForm (B := L') hCPu hCQu hT0 b0 c0 f0
        hb00 hb01 hc00 hc01 H0 hCP hCQ W V hb'0 hb'1 hc'0 hc'1 _ _ hW₀ hW₁ _ _ hV₀ hV₁
    rw [hunp]
    refine (iso_baseChange_assembly (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap L L')))) (hα := hαeq) (hβ := hβeq)
      (hcA := pullbackCongr_app_symm h1 _) (hcD := pullbackCongr_app_symm hσL _)
      (hmid := ?_)).trans hspec'0.symm
    exact tildeDet_baseChange_mid _ _ _ _ _ _ hPF
  have hspec := affCompTheta_spec U' T' r' hv' lift' hCP hCQ φ f Tr t0 t1 hT mb mc
    hm_b hm_c b c hb0 hb1 hc0 hc1 hisc hhom
  exact hmain.trans hspec

/-- Abstract reassociation for the composition step: if the middle composite
`β1.symm ≪≫ P ≪≫ α2` is `em` and the determinant homs compose, then the
two-step composite equals the one-step composite. -/
private theorem affCompTheta_comp_step2_aux {C : Type*} [Category C]
    {X Y Y' Z1 Z2 Z3 Z4 W : C}
    (α1 : X ≅ Z1) (β1 : Y ≅ Z2) (P : Y ≅ Y') (α2 : Y' ≅ Z3)
    (β2 : W ≅ Z4) (α : X ≅ Z1) (β : W ≅ Z4)
    (e1 : Z1 ≅ Z2) (em : Z2 ≅ Z3) (e2 : Z3 ≅ Z4) (etot : Z1 ≅ Z4)
    (hα : α = α1) (hβ : β = β2)
    (hmid : β1.symm ≪≫ P ≪≫ α2 = em)
    (hdethom : e1.hom ≫ em.hom ≫ e2.hom = etot.hom) :
    (α1 ≪≫ e1 ≪≫ β1.symm) ≪≫ P ≪≫ α2 ≪≫ e2 ≪≫ β2.symm =
      α ≪≫ etot ≪≫ β.symm := by
  have hmid_hom : β1.inv ≫ P.hom ≫ α2.hom = em.hom := by
    have h := congrArg Iso.hom hmid
    simp only [Iso.trans_hom, Iso.symm_hom] at h
    exact h
  have hα_hom : α.hom = α1.hom := congrArg Iso.hom hα
  have hβinv : β.inv = β2.inv := congrArg Iso.inv hβ
  have hmidr : ∀ {Z : C} (k : Z3 ⟶ Z),
      β1.inv ≫ P.hom ≫ α2.hom ≫ k = em.hom ≫ k := by
    intro Z k
    rw [← Category.assoc P.hom α2.hom k, ← Category.assoc β1.inv (P.hom ≫ α2.hom) k,
      hmid_hom]
  have hdethomr : ∀ {Z : C} (k : Z4 ⟶ Z),
      e1.hom ≫ em.hom ≫ e2.hom ≫ k = etot.hom ≫ k := by
    intro Z k
    rw [← Category.assoc em.hom e2.hom k, ← Category.assoc e1.hom (em.hom ≫ e2.hom) k,
      hdethom]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hα_hom, hβinv, hmidr (e2.hom ≫ β2.inv), hdethomr β2.inv]

/-- MISSING GENERAL FACT (composition): the affine orientation comparisons compose
along a common middle chart presentation over the same rings. -/
theorem affCompTheta_comp
    {S C : Scheme.{u}} {f : C ⟶ S} {A D E : LCICurveChart f}
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (T : AffineLCIChartPresentation D (B := L) base)
    (T2 : AffineLCIChartPresentation E (B := L) base)
    (r1 : D.W ⟶ A.W) (r2 : E.W ⟶ D.W)
    (hv1 : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ r1)
    (hv2 : Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ T.source = T2.source ≫ r2)
    (hv12 : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source =
      T2.source ≫ (r2 ≫ r1))
    (hr1 : r1 ≫ A.e = D.e) (hr2 : r2 ≫ D.e = E.e)
    (lift1 : U.extension.Hom T.extension) (lift2 : T.extension.Hom T2.extension) :
    by
      have hIdT : T.source =
          Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ T.source := by
        rw [Algebra.algebraMap_self]
        change T.source = Spec.map (𝟙 (CommRingCat.of L)) ≫ T.source
        simp
      exact affCompTheta U T2 (r2 ≫ r1) hv12 (lift2.comp lift1) =
        affCompTheta U T r1 hv1 lift1 ≪≫
          (Scheme.Modules.pullbackCongr hIdT).app Line[D] ≪≫
          affCompTheta T T2 r2 hv2 lift2 := by
  haveI : SmoothOfRelativeDimension A.d A.p := A.smooth
  haveI : SmoothOfRelativeDimension D.d D.p := D.smooth
  haveI : SmoothOfRelativeDimension E.d E.p := E.smooth
  haveI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
  haveI : Smooth D.p := SmoothOfRelativeDimension.smooth D.d D.p
  haveI : Smooth E.p := SmoothOfRelativeDimension.smooth E.d E.p
  haveI : IsOpenImmersion U.source := U.sourceOpen
  haveI : IsOpenImmersion T.source := T.sourceOpen
  haveI : IsOpenImmersion T2.source := T2.sourceOpen
  haveI : IsOpenImmersion U.ambient := U.ambientOpen
  haveI : IsOpenImmersion T.ambient := T.ambientOpen
  haveI : IsOpenImmersion T2.ambient := T2.ambientOpen
  haveI : Algebra.Smooth R U.extension.Ring := U.smooth
  haveI : Algebra.Smooth R T.extension.Ring := T.smooth
  haveI : Algebra.Smooth R T2.extension.Ring := T2.smooth
  haveI : IsClosedImmersion A.i := A.regular.1
  haveI : IsClosedImmersion D.i := D.regular.1
  haveI : IsClosedImmersion E.i := E.regular.1
  have hAO1 := affine_orientation_comparison base r1 A.p D.p
    A.d D.d A.positive D.positive A.i D.i A.regular D.regular
    A.conormalRank D.conormalRank
    U.source T.source hv1 U.extension T.extension U.ambient T.ambient
    U.overBase T.overBase U.cartesian T.cartesian lift1
  obtain ⟨hCP1a, hCQmid, hEP0₁, hEP1₁, hEQ0₁, hEQ1₁, hExt0₁, hExt1₁, hFP0₁, hFP1₁⟩ := hAO1.1
  haveI := hEP0₁
  haveI := hEP1₁
  haveI := hEQ0₁
  haveI := hEQ1₁
  haveI := hExt0₁
  haveI := hExt1₁
  haveI := hFP0₁
  haveI := hFP1₁
  obtain ⟨hex1, _⟩ := hAO1.2 hCP1a hCQmid
  obtain ⟨f1, hf1comp, hf1q, Tr1, t01, t11, hT1, mb1, mc1, hm1b, hm1c, b1, c1,
    hb1q, hc1q, hb10, hb11, hc10, hc11, hhom1⟩ := hex1
  obtain ⟨hhom1⟩ := hhom1
  haveI : QuasiIso f1 := hf1q
  haveI : QuasiIso b1 := hb1q
  haveI : QuasiIso c1 := hc1q
  have hAO2 := affine_orientation_comparison base r2 D.p E.p
    D.d E.d D.positive E.positive D.i E.i D.regular E.regular
    D.conormalRank E.conormalRank
    T.source T2.source hv2 T.extension T2.extension T.ambient T2.ambient
    T.overBase T2.overBase T.cartesian T2.cartesian lift2
  obtain ⟨hCP2, hCQ2a, hEP0₂, hEP1₂, hEQ0₂, hEQ1₂, hExt0₂, hExt1₂, hFP0₂, hFP1₂⟩ := hAO2.1
  haveI := hEP0₂
  haveI := hEP1₂
  haveI := hEQ0₂
  haveI := hEQ1₂
  haveI := hExt0₂
  haveI := hExt1₂
  haveI := hFP0₂
  haveI := hFP1₂
  obtain ⟨hex2, _⟩ := hAO2.2 hCP2 hCQ2a
  obtain ⟨f2, hf2comp, hf2q, Tr2, t02, t12, hT2, mb2, mc2, hm2b, hm2c, b2, c2,
    hb2q, hc2q, hb20, hb21, hc20, hc21, hhom2⟩ := hex2
  obtain ⟨hhom2⟩ := hhom2
  haveI : QuasiIso f2 := hf2q
  haveI : QuasiIso b2 := hb2q
  haveI : QuasiIso c2 := hc2q
  have hIdT2 : T.source =
      Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ T.source := by
    rw [Algebra.algebraMap_self]
    change T.source = Spec.map (𝟙 (CommRingCat.of L)) ≫ T.source
    simp
  refine (affCompTheta_eq_of_spec U T2 (r2 ≫ r1) hv12 (lift2.comp lift1)
    (affCompTheta U T r1 hv1 lift1 ≪≫ (Scheme.Modules.pullbackCongr hIdT2).app Line[D] ≪≫
      affCompTheta T T2 r2 hv2 lift2) ?_).symm
  intro hRel dP dQ CP CQ ρ αP αQ ΩP ΩQ EP₀ EP₁ EQ₀ EQ₁
  intro hCP hCQ2 _ _ _ _ _ _ _ _ isComparison srcTerms tgtTerms eP₀ eP₁ eQ₀ eQ₁ F
    pullbackTerm α β
  intro φ f hfQ Tr t0 t1 hT mb mc hm_b hm_c b c _ _ hb0 hb1 hc0 hc1 hfcomp hhom
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap L L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let CP1c := HomologicalComplex.double
    (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel
  let CQmc := HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel
  let CP2c := HomologicalComplex.double
    (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel
  let CQ2c := HomologicalComplex.double (ModuleCat.ofHom T2.extension.cotangentComplex) hRel
  haveI : Module.Projective L (CP1c.X (-1)) := hCP.projective₁
  haveI : Module.Projective L (CQmc.X (-1)) := hCQmid.projective₁
  haveI : Module.Projective L (CP2c.X (-1)) := hCP2.projective₁
  haveI : Module.Projective L (CQ2c.X (-1)) := hCQ2.projective₁
  haveI : Module.Finite L (CP1c.X (-1)) := hCP.finite₁
  haveI : Module.Finite L (CQmc.X (-1)) := hCQmid.finite₁
  haveI : Module.Finite L (CP2c.X (-1)) := hCP2.finite₁
  haveI : Module.Finite L (CQ2c.X (-1)) := hCQ2.finite₁
  haveI : Module.FinitePresentation L ((CP1c.X (-1)).exteriorPower (A.d - 1)) :=
    Module.finitePresentation_of_projective L (⋀[L]^(A.d - 1) (CP1c.X (-1)))
  haveI : Module.FinitePresentation L ((CQmc.X (-1)).exteriorPower (D.d - 1)) :=
    Module.finitePresentation_of_projective L (⋀[L]^(D.d - 1) (CQmc.X (-1)))
  haveI : Module.FinitePresentation L ((CP2c.X (-1)).exteriorPower (D.d - 1)) :=
    Module.finitePresentation_of_projective L (⋀[L]^(D.d - 1) (CP2c.X (-1)))
  haveI : Module.FinitePresentation L ((CQ2c.X (-1)).exteriorPower (E.d - 1)) :=
    Module.finitePresentation_of_projective L (⋀[L]^(E.d - 1) (CQ2c.X (-1)))
  have h1 := affCompTheta_spec U T r1 hv1 lift1 hCP hCQmid lift1 f1 Tr1 t01 t11 hT1
    mb1 mc1 hm1b hm1c b1 c1 hb10 hb11 hc10 hc11 hf1comp hhom1
  have h2 := affCompTheta_spec T T2 r2 hv2 lift2 hCP2 hCQ2 lift2 f2 Tr2 t02 t12 hT2
    mb2 mc2 hm2b hm2c b2 c2 hb20 hb21 hc20 hc21 hf2comp hhom2
  let α1 := affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
    (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)
    (CP1c.X 0) (CP1c.X (-1))
    (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K L))) U.source).symm.app _ ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso
        (Classical.choose (ExistsUnique.exists
          (affineChartCotangentFactors A.p base U.extension U.ambient U.source
            U.overBase U.cartesian).1)) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K L))).app (ModuleCat.of K U.extension.CotangentSpace) ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L)
        (ModuleCat.of K U.extension.CotangentSpace))) ≪≫
      F.mapIso (HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel (by decide)).symm)
    (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K L))) U.source).symm.app _ ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso
        (Classical.choose (ExistsUnique.exists (Classical.choose_spec
          (affineChartCotangentFactors A.p base U.extension U.ambient U.source
            U.overBase U.cartesian).2))) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K L))).app (ModuleCat.of K U.extension.Cotangent) ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L)
        (ModuleCat.of K U.extension.Cotangent))) ≪≫
      F.mapIso (HomologicalComplex.doubleXIso₀
        (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel).symm)
  let β1 := affineLocalDeterminantTildeIso D.p D.i D.d D.regular D.positive D.conormalRank
    T.source (CQmc.X 0) (CQmc.X (-1))
    (Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors D.p base T.extension T.ambient T.source
        T.overBase T.cartesian).1) ≪≫
      F.mapIso (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom T.extension.cotangentComplex)
        hRel (by decide)).symm)
    (Classical.choose (ExistsUnique.exists (Classical.choose_spec
      (affineChartCotangentFactors D.p base T.extension T.ambient T.source
        T.overBase T.cartesian).2)) ≪≫
      F.mapIso (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
        hRel).symm)
  let α2 := affineLocalDeterminantTildeIso D.p D.i D.d D.regular D.positive D.conormalRank
    (Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ T.source)
    (CP2c.X 0) (CP2c.X (-1))
    (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap L L))) T.source).symm.app _ ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap L L)))).mapIso
        (Classical.choose (ExistsUnique.exists
          (affineChartCotangentFactors D.p base T.extension T.ambient T.source
            T.overBase T.cartesian).1)) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap L L))).app (ModuleCat.of L T.extension.CotangentSpace) ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L)
        (ModuleCat.of L T.extension.CotangentSpace))) ≪≫
      F.mapIso (HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel (by decide)).symm)
    (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap L L))) T.source).symm.app _ ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap L L)))).mapIso
        (Classical.choose (ExistsUnique.exists (Classical.choose_spec
          (affineChartCotangentFactors D.p base T.extension T.ambient T.source
            T.overBase T.cartesian).2))) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap L L))).app (ModuleCat.of L T.extension.Cotangent) ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L)
        (ModuleCat.of L T.extension.Cotangent))) ≪≫
      F.mapIso (HomologicalComplex.doubleXIso₀
        (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).symm)
  let β2 := affineLocalDeterminantTildeIso E.p E.i E.d E.regular E.positive E.conormalRank
    T2.source (CQ2c.X 0) (CQ2c.X (-1))
    (Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors E.p base T2.extension T2.ambient T2.source
        T2.overBase T2.cartesian).1) ≪≫
      F.mapIso (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom T2.extension.cotangentComplex)
        hRel (by decide)).symm)
    (Classical.choose (ExistsUnique.exists (Classical.choose_spec
      (affineChartCotangentFactors E.p base T2.extension T2.ambient T2.source
        T2.overBase T2.cartesian).2)) ≪≫
      F.mapIso (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T2.extension.cotangentComplex)
        hRel).symm)
  have h1' : affCompTheta U T r1 hv1 lift1 =
      α1 ≪≫ F.mapIso (affineTwoTermDetIso hCP hCQmid hT1 b1 c1 hb10 hb11 hc10 hc11).toModuleIso ≪≫
        β1.symm := h1
  have h2' : affCompTheta T T2 r2 hv2 lift2 =
      α2 ≪≫ F.mapIso (affineTwoTermDetIso hCP2 hCQ2 hT2 b2 c2 hb20 hb21 hc20 hc21).toModuleIso ≪≫
        β2.symm := h2
  have hα : α = α1 := rfl
  have hβ : β = β2 := rfl

  calc affCompTheta U T r1 hv1 lift1 ≪≫ (Scheme.Modules.pullbackCongr hIdT2).app Line[D] ≪≫
        affCompTheta T T2 r2 hv2 lift2
      = (α1 ≪≫ F.mapIso (affineTwoTermDetIso hCP hCQmid hT1 b1 c1 hb10 hb11 hc10 hc11).toModuleIso ≪≫
          β1.symm) ≪≫ (Scheme.Modules.pullbackCongr hIdT2).app Line[D] ≪≫ α2 ≪≫
          F.mapIso (affineTwoTermDetIso hCP2 hCQ2 hT2 b2 c2 hb20 hb21 hc20 hc21).toModuleIso ≪≫
          β2.symm := by
        rw [h1', h2']
    _ = α ≪≫ F.mapIso (affineTwoTermDetIso hCP hCQ2 hT b c hb0 hb1 hc0 hc1).toModuleIso ≪≫
        β.symm := by
        obtain ⟨m, hm₁, hm₀⟩ := affineTwoTermBaseChangeSelf
          (ModuleCat.of L T.extension.Cotangent) (ModuleCat.of L T.extension.CotangentSpace)
          T.extension.cotangentComplex
        obtain ⟨Det, hRoofExists, hRoof, hHomotopy, hIdentity, hComposition⟩ :=
          affineTwoTermDetIso_coherence L
        let Dm := Det hCQmid hCP2 m.hom inferInstance
        have hmid : β1.symm ≪≫ (Scheme.Modules.pullbackCongr hIdT2).app Line[D] ≪≫ α2 =
            F.mapIso Dm.toModuleIso := by
          exact affineDetTilde_selfBaseChange D.p D.i D.d D.regular D.positive D.conormalRank
            T.source (ModuleCat.of L T.extension.CotangentSpace)
            (ModuleCat.of L T.extension.Cotangent) T.extension.cotangentComplex hCQmid hCP2
            _ _ m hm₁ hm₀ Det hRoof hIdT2
        have hchain : Nonempty (Homotopy ((f1 ≫ m.hom) ≫ f2) f) := by
          exact affineCotangentChain_comp_homotopy U.extension T.extension T2.extension
            lift1 lift2 φ f1 m.hom f2 f
            hf1comp.1 hf1comp.2 hm₁ hm₀ hf2comp.1 hf2comp.2 hfcomp.1 hfcomp.2
        have hdet :
            ((affineTwoTermDetIso hCP hCQmid hT1 b1 c1 hb10 hb11 hc10 hc11).trans Dm).trans
              (affineTwoTermDetIso hCP2 hCQ2 hT2 b2 c2 hb20 hb21 hc20 hc21) =
            affineTwoTermDetIso hCP hCQ2 hT b c hb0 hb1 hc0 hc1 := by
          rw [← hRoof hCP hCQmid hT1 f1 hf1q b1 c1 hb10 hb11 hc10 hc11 hhom1,
            ← hRoof hCP2 hCQ2 hT2 f2 hf2q b2 c2 hb20 hb21 hc20 hc21 hhom2,
            ← hRoof hCP hCQ2 hT f hfQ b c hb0 hb1 hc0 hc1 hhom]
          change ((Det hCP hCQmid f1 hf1q).trans (Det hCQmid hCP2 m.hom _)).trans
            (Det hCP2 hCQ2 f2 hf2q) = _
          rw [← hComposition hCP hCQmid hCP2 f1 m.hom,
            ← hComposition hCP hCP2 hCQ2 (f1 ≫ m.hom) f2]
          exact hHomotopy hCP hCQ2 _ f inferInstance hfQ hchain.some
        -- Reassociation uses only the displayed identities, so keep these large
        -- local identifications abstract during the final categorical calculation.
        clear_value α1 β1 α2 β2 α β
        refine affCompTheta_comp_step2_aux α1 β1
          ((Scheme.Modules.pullbackCongr hIdT2).app Line[D]) α2 β2 α β
          _ _ _ _ hα hβ hmid ?_
        change F.map _ ≫ F.map _ ≫ F.map _ = F.map _
        rw [← F.map_comp, ← F.map_comp]
        apply congrArg F.map
        apply ModuleCat.hom_ext
        exact congrArg LinearEquiv.toLinearMap hdet

/-- The affine orientation comparison does not depend on the chosen lift of a
fixed affine setup. -/
theorem affCompTheta_lift_indep
    {S C : Scheme.{u}} {f : C ⟶ S} {A D : LCICurveChart f}
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (T : AffineLCIChartPresentation D (B := L) base)
    (r' : D.W ⟶ A.W)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ r')
    (lift lift' : U.extension.Hom T.extension) :
    affCompTheta U T r' hv lift = affCompTheta U T r' hv lift' := by
  exact (affCompTheta_eq_of_spec U T r' hv lift (affCompTheta U T r' hv lift')
    (affCompTheta_spec U T r' hv lift')).symm

/-- The affine orientation comparison does not depend on the comparison map
`r'` between the chart targets: its characterizing predicate does not mention
`r'`. -/
theorem affCompTheta_irrel_r'
    {S C : Scheme.{u}} {f : C ⟶ S} {A D : LCICurveChart f}
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (T : AffineLCIChartPresentation D (B := L) base)
    (r₁ r₂ : D.W ⟶ A.W)
    (hv₁ : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ r₁)
    (hv₂ : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ r₂)
    (lift : U.extension.Hom T.extension) :
    affCompTheta U T r₁ hv₁ lift = affCompTheta U T r₂ hv₂ lift := by
  exact (affCompTheta_eq_of_spec U T r₁ hv₁ lift (affCompTheta U T r₂ hv₂ lift)
    (affCompTheta_spec U T r₂ hv₂ lift)).symm

end HodgeAtoms
