module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_factors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1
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

/-- The affine comparison of two charts, when the lift of the coordinate rings is surjective on both
terms of the cotangent complexes, is given directly by the determinant isomorphism of the map of
cotangent complexes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.surjective_lift_comparison"]
theorem affCompTheta_eq_of_surjective
    {S C : Scheme.{u}} {f : C ⟶ S} {A D : LCICurveChart f}
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (T : AffineLCIChartPresentation D (B := L) base)
    (r' : D.W ⟶ A.W)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ r')
    (lift : U.extension.Hom T.extension)
    (m : ℕ) (hm : A.d = m + D.d) :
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
    ∀ (φ : U.extension.Hom T.extension) (g : CP ⟶ CQ) [QuasiIso g]
        (hg₀ : Function.Surjective (g.f 0).hom) (hg₁ : Function.Surjective (g.f (-1)).hom),
        isComparison φ g →
        affCompTheta U T r' hv lift =
          α ≪≫ F.mapIso (affineSurjectiveTwoTermDetIso hCP hCQ g hg₀ hg₁).toModuleIso
            ≪≫ β.symm := by
  intro hRel dP dQ CP CQ ρ αP αQ ΩP ΩQ EP₀ EP₁ EQ₀ EQ₁ hCP hCQ _ _ _ _ _ _ _ _
  intro isComparison srcTerms tgtTerms eP₀ eP₁ eQ₀ eQ₁ F pullbackTerm α β φ g _ hg₀ hg₁ hcmp
  have hp := D.positive
  have hs₀ : Function.Surjective ((𝟙 CP : CP ⟶ CP).f 0).hom := fun x => ⟨x, rfl⟩
  have hs₁ : Function.Surjective ((𝟙 CP : CP ⟶ CP).f (-1)).hom := fun x => ⟨x, rfl⟩
  have hH : Homotopy ((𝟙 CP) ≫ g) g := by
    simpa only [Category.id_comp] using Homotopy.refl g
  have h := affCompTheta_spec U T r' hv lift hCP hCQ φ g CP A.d (A.d - 1) hCP 0 m
    ⟨(Nat.zero_add _).symm, hm⟩ ⟨(Nat.zero_add _).symm, by omega⟩ (𝟙 CP) g hs₀ hs₁ hg₀ hg₁
    hcmp hH
  have hdet : affineTwoTermDetIso hCP hCQ hCP (𝟙 CP) g hs₀ hs₁ hg₀ hg₁ =
      affineSurjectiveTwoTermDetIso hCP hCQ g hg₀ hg₁ := by
    rw [affineTwoTermDetIso_eq, affineSurjectiveTwoTermDetIso_id]
    simp only [LinearEquiv.refl_symm, LinearEquiv.refl_trans]
  rw [hdet] at h
  exact h

end HodgeAtoms
