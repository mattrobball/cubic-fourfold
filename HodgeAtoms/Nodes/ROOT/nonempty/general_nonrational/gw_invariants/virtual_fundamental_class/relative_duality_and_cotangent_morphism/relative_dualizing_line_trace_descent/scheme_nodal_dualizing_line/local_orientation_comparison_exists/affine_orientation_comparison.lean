module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.relative_affine_cotangent_comparison
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_factors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.chart_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_prime_regular_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1
public import Mathlib.Algebra.Homology.Double
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.Topology.Sheaves.Flasque
import TauCeti.Algebra.Homology.EssentiallySmall
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.Sites.Continuous
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.RingTheory.Ideal.AssociatedGraded



@[expose] public section

namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory TensorProduct

universe u

set_option maxHeartbeats 2500000 in
/-- The uniquely normalized determinant map of the relative affine cotangent comparison.
The endpoint identifications are induced by the actual conormal and differential terms
and characterized on the affine generators. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison"]
theorem affine_orientation_comparison
    {R B B' : Type u} [CommRing R] [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    [Algebra.Etale B B']
    {S W W' P Q : Scheme.{u}}
    (aS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion aS]
    (r : W' ⟶ W)
    (p : P ⟶ S) (q : Q ⟶ S)
    (d d' : ℕ) [SmoothOfRelativeDimension d p] [SmoothOfRelativeDimension d' q]
    (hd : 1 ≤ d) (hd' : 1 ≤ d')
    (i : W ⟶ P) (j : W' ⟶ Q)
    (hi : IsRegularClosedImmersion i) (hj : IsRegularClosedImmersion j)
    (hI : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    (hJ : ∀ w : W', ∃ U : W'.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W'.ringCatSheaf.over U) (ULift.{u} (Fin (d' - 1))) ≅
        ((@Scheme.Hom.conormal _ _ j (@IsImmersion.instOfIsClosedImmersion _ _ _ hj.1)).obj).over U))
    (v : Spec (CommRingCat.of B) ⟶ W) (v' : Spec (CommRingCat.of B') ⟶ W')
    [IsOpenImmersion v] [IsOpenImmersion v']
    (hv : Spec.map (CommRingCat.ofHom (algebraMap B B')) ≫ v = v' ≫ r)
    (A : Algebra.Extension.{u} R B) (A' : Algebra.Extension.{u} R B')
    [Algebra.Smooth R A.Ring] [Algebra.Smooth R A'.Ring]
    (a : Spec (CommRingCat.of A.Ring) ⟶ P) (a' : Spec (CommRingCat.of A'.Ring) ⟶ Q)
    [IsOpenImmersion a] [IsOpenImmersion a']
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (ha' : a' ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R A'.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) i a)
    (hA' : IsPullback v' (Spec.map (CommRingCat.ofHom (algebraMap A'.Ring B'))) j a')
    (lift : A.Hom A') :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (A.cotangentComplex.baseChange B')
    let dQ := ModuleCat.ofHom A'.cotangentComplex
    let CP := HomologicalComplex.double dP hRel
    let CQ := HomologicalComplex.double dQ hRel
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap B B'))
    let αP := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let αQ := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat q.base).homEquiv
        S.sheaf Q.sheaf).symm ⟨q.c⟩
    let ΩP : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αP.hom)
    let ΩQ : Q.Modules :=
      (PresheafOfModules.sheafification (𝟙 Q.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αQ.hom)
    letI : IsClosedImmersion i := hi.1
    letI : IsClosedImmersion j := hj.1
    let EP₀ := (Scheme.Modules.pullback i).obj ΩP
    let EP₁ : Scheme.Modules _ := i.conormal.obj
    let EQ₀ := (Scheme.Modules.pullback j).obj ΩQ
    let EQ₁ : Scheme.Modules _ := j.conormal.obj
    (HasTwoTermProjectiveRanks CP d (d - 1) ∧
      HasTwoTermProjectiveRanks CQ d' (d' - 1) ∧
      EP₀.IsQuasicoherent ∧ EP₁.IsQuasicoherent ∧ EQ₀.IsQuasicoherent ∧ EQ₁.IsQuasicoherent ∧
      (((SheafOfModules.exteriorPower W.sheaf d).obj EP₀)).IsQuasicoherent ∧
      (((SheafOfModules.exteriorPower W'.sheaf d').obj EQ₀)).IsQuasicoherent ∧
      (((SheafOfModules.exteriorPower W.sheaf (d - 1)).obj EP₁)).IsFinitePresentation ∧
      (((SheafOfModules.exteriorPower W'.sheaf (d' - 1)).obj EQ₁)).IsFinitePresentation) ∧
    ∀ (hCP : HasTwoTermProjectiveRanks CP d (d - 1))
      (hCQ : HasTwoTermProjectiveRanks CQ d' (d' - 1))
      [EP₀.IsQuasicoherent] [EP₁.IsQuasicoherent] [EQ₀.IsQuasicoherent] [EQ₁.IsQuasicoherent]
      [(((SheafOfModules.exteriorPower W.sheaf d).obj EP₀)).IsQuasicoherent]
      [(((SheafOfModules.exteriorPower W'.sheaf d').obj EQ₀)).IsQuasicoherent]
      [(((SheafOfModules.exteriorPower W.sheaf (d - 1)).obj EP₁)).IsFinitePresentation]
      [(((SheafOfModules.exteriorPower W'.sheaf (d' - 1)).obj EQ₁)).IsFinitePresentation],
    letI := hCP.finite₁
    letI := hCP.projective₁
    letI := hCQ.finite₁
    letI := hCQ.projective₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hCP.rank₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hCQ.rank₁
    letI : Module.FinitePresentation B' ((CP.X (-1)).exteriorPower (d - 1)) :=
      Module.finitePresentation_of_projective B' (⋀[B']^(d - 1) (CP.X (-1)))
    letI : Module.FinitePresentation B' ((CQ.X (-1)).exteriorPower (d' - 1)) :=
      Module.finitePresentation_of_projective B' (⋀[B']^(d' - 1) (CQ.X (-1)))
    letI : Flat ρ :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    let isComparison (φ : A.Hom A') (f : CP ⟶ CQ) : Prop :=
      (HomologicalComplex.doubleXIso₀ dP hRel).inv ≫ f.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQ hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') ∧
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv ≫ f.f 0 ≫
          (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B')
    let srcTerms := affineChartCotangentFactors p aS A a v ha hA
    let tgtTerms := affineChartCotangentFactors q aS A' a' v' ha' hA'
    let eP₀ := Classical.choose (ExistsUnique.exists srcTerms.1)
    let eP₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec srcTerms.2))
    let eQ₀ := Classical.choose (ExistsUnique.exists tgtTerms.1)
    let eQ₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec tgtTerms.2))
    let F := tilde.functor (CommRingCat.of B')
    let pullbackTerm {M : W.Modules} {N : ModuleCat.{u} B}
        (e : (Scheme.Modules.pullback v).obj M ≅ tilde N) :
        (Scheme.Modules.pullback (ρ ≫ v)).obj M ≅
          F.obj (ModuleCat.of B' (B' ⊗[B] N)) :=
      ((Scheme.Modules.pullbackComp ρ v).symm.app M) ≪≫
        (Scheme.Modules.pullback ρ).mapIso e ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap B B'))).app N ≪≫
        F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := B') N)
    letI : Smooth p := SmoothOfRelativeDimension.smooth d p
    letI : Smooth q := SmoothOfRelativeDimension.smooth d' q
    let α := affineLocalDeterminantTildeIso p i d hi hd hI
      (ρ ≫ v) (CP.X 0) (CP.X (-1))
      (pullbackTerm eP₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm)
      (pullbackTerm eP₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dP hRel).symm)
    let β := affineLocalDeterminantTildeIso q j d' hj hd' hJ v' (CQ.X 0) (CQ.X (-1))
      (eQ₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm)
      (eQ₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dQ hRel).symm)
    let source := (Scheme.Modules.pullback (ρ ≫ v)).obj
      (localDeterminantLine p i d (inferInstance : SmoothOfRelativeDimension d p) hd hi hI)
    let target := (Scheme.Modules.pullback v').obj
      (localDeterminantLine q j d' (inferInstance : SmoothOfRelativeDimension d' q) hd' hj hJ)
    (∃ (f : CP ⟶ CQ), isComparison lift f ∧ QuasiIso f ∧
      ∃ (T : CochainComplex (ModuleCat.{u} B') ℤ) (t₀ t₁ : ℕ)
        (_ : HasTwoTermProjectiveRanks T t₀ t₁)
        (m_b m_c : ℕ)
        (_ : t₀ = m_b + d ∧ t₀ = m_c + d')
        (_ : t₁ = m_b + (d - 1) ∧ t₁ = m_c + (d' - 1))
        (b : T ⟶ CP) (c : T ⟶ CQ),
        QuasiIso b ∧ QuasiIso c ∧
        Function.Surjective (b.f 0).hom ∧ Function.Surjective (b.f (-1)).hom ∧
        Function.Surjective (c.f 0).hom ∧ Function.Surjective (c.f (-1)).hom ∧
        Nonempty (Homotopy (b ≫ f) c)) ∧
    (∃! θ : source ≅ target,
      ∀ (φ : A.Hom A') (f : CP ⟶ CQ) [QuasiIso f]
        (T : CochainComplex (ModuleCat.{u} B') ℤ) (t₀ t₁ : ℕ)
        (hT : HasTwoTermProjectiveRanks T t₀ t₁)
        (m_b m_c : ℕ)
        (hm_b : t₀ = m_b + d ∧ t₀ = m_c + d')
        (hm_c : t₁ = m_b + (d - 1) ∧ t₁ = m_c + (d' - 1))
        (b : T ⟶ CP) (c : T ⟶ CQ) [QuasiIso b] [QuasiIso c]
        (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
        (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom),
        isComparison φ f → Homotopy (b ≫ f) c →
        θ = α ≪≫ F.mapIso (affineTwoTermDetIso hCP hCQ hT b c hb₀ hb₁ hc₀ hc₁).toModuleIso
          ≪≫ β.symm) := by
  intro hRel dP dQ CP CQ ρ αP αQ ΩP ΩQ EP₀ EP₁ EQ₀ EQ₁
  constructor
  · have : IsClosedImmersion i := hi.1
    have : IsClosedImmersion j := hj.1
    have hHasRank : ∀ {X : Scheme.{u}} (F : X.Modules) (r : ℕ),
        (∀ x : X, ∃ U : X.Opens, x ∈ U ∧
          Nonempty (SheafOfModules.free (R := X.ringCatSheaf.over U)
            (ULift.{u} (Fin r)) ≅ F.over U)) →
        HodgeAtoms.FlagModuli.HasConstantRank F r := by
      intro X F r hF
      exact hasConstantRank_of_free_cover F r hF
    have hCP := affineOrientationComparisonAffineRanks
      (R := R) (B := B) (T := B') aS p d (d - 1) i (hHasRank _ _ hI) v A a ha hA
    have hCQ : HasTwoTermProjectiveRanks CQ d' (d' - 1) := by
      have h := affineOrientationComparisonAffineRanks
        (R := R) (B := B') (T := B') aS q d' (d' - 1) j (hHasRank _ _ hJ) v' A' a' ha' hA'
      let e₀ : (CQ.X 0) ≃ₗ[B']
          ((HomologicalComplex.double
            (ModuleCat.ofHom (A'.cotangentComplex.baseChange B')) hRel).X 0) :=
        (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).toLinearEquiv.trans
          ((TensorProduct.lid B' A'.CotangentSpace).symm.trans
            (HomologicalComplex.doubleXIso₁
              (ModuleCat.ofHom (A'.cotangentComplex.baseChange B')) hRel
              (by decide)).symm.toLinearEquiv)
      let e₁ : (CQ.X (-1)) ≃ₗ[B']
          ((HomologicalComplex.double
            (ModuleCat.ofHom (A'.cotangentComplex.baseChange B')) hRel).X (-1)) :=
        (HomologicalComplex.doubleXIso₀ dQ hRel).toLinearEquiv.trans
          ((TensorProduct.lid B' A'.Cotangent).symm.trans
            (HomologicalComplex.doubleXIso₀
              (ModuleCat.ofHom (A'.cotangentComplex.baseChange B')) hRel).symm.toLinearEquiv)
      letI := h.finite₀
      letI := h.projective₀
      letI := h.finite₁
      letI := h.projective₁
      exact { support := fun j hj₁ hj₀ => ModuleCat.isZero_iff_subsingleton.mp
                (HomologicalComplex.isZero_double_X dQ hRel j hj₁ hj₀)
              finite₀ := Module.Finite.equiv e₀.symm
              projective₀ := Module.Projective.of_equiv e₀.symm
              finite₁ := Module.Finite.equiv e₁.symm
              projective₁ := Module.Projective.of_equiv e₁.symm
              rank₀ := fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e₀) p).trans (h.rank₀ p)
              rank₁ := fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e₁) p).trans (h.rank₁ p) }
    obtain ⟨hEP₀, hEP₁, hExt₀, hFP₀⟩ :=
      affineOrientationComparisonChartCoherence p d (d - 1) i (hHasRank _ _ hI)
    obtain ⟨hEQ₀, hEQ₁, hExt₁, hFP₁⟩ :=
      affineOrientationComparisonChartCoherence q d' (d' - 1) j (hHasRank _ _ hJ)
    exact ⟨hCP, hCQ, hEP₀, hEP₁, hEQ₀, hEQ₁, hExt₀, hExt₁, hFP₀, hFP₁⟩
  · intro hCP hCQ _ _ _ _ _ _ _ _
      isComparison srcTerms tgtTerms eP₀ eP₁ eQ₀ eQ₁ F pullbackTerm α β source target
    obtain ⟨detMap, existsRoof, onRoof, homotopyInvariant, _, _⟩ :=
      affineTwoTermDetIso_coherence B'
    have comparisons :
        ∃ (f : CP ⟶ CQ) (_ : QuasiIso f),
          isComparison lift f ∧
          ∀ (φ : A.Hom A') (g : CP ⟶ CQ), isComparison φ g → Nonempty (Homotopy f g) := by
      have hAregular := affineOrientationComparisonPrimeRegularRestriction
        i hi (algebraMap A.Ring B) v a hA
      have hA'regular := affineOrientationComparisonPrimeRegularRestriction
        j hj (algebraMap A'.Ring B') v' a' hA'
      let cMap (φ : A.Hom A') : CP ⟶ CQ :=
        HomologicalComplex.mkHomFromDouble hRel (by decide)
          (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') ≫
            (HomologicalComplex.doubleXIso₀ dQ hRel).inv)
          (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') ≫
            (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).inv)
          (by
            rw [HomologicalComplex.double_d _ hRel (by decide)]
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
            rw [← Category.assoc, ← Category.assoc]
            congr 1
            refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
            induction x using TensorProduct.inductionOn with
            | tmul b y =>
                simp [dP, dQ, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
                  Algebra.Extension.CotangentSpace.map_cotangentComplex]
            | add x y hx hy => simp_all)
          (fun k hk => by
            rw [HomologicalComplex.double_d_eq_zero₀ _ hRel _ _ (by decide), Limits.comp_zero])
      have actual (φ : A.Hom A') : isComparison φ (cMap φ) := by
        dsimp only [isComparison, cMap]
        simp
      have uniqueMap (φ : A.Hom A') (g : CP ⟶ CQ) (hg : isComparison φ g) :
          cMap φ = g := by
        apply HomologicalComplex.hom_ext
        intro n
        by_cases hn₁ : n = -1
        · subst n
          simpa only [Category.assoc, cancel_epi, cancel_mono] using (actual φ).1.trans hg.1.symm
        by_cases hn₀ : n = 0
        · subst n
          simpa only [Category.assoc, cancel_epi, cancel_mono] using (actual φ).2.trans hg.2.symm
        let := hCQ.support n hn₁ hn₀
        exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      have h := RelativeAffineCotangentComparison.relativeAffineCotangentComparison
        R B B' A A' hAregular hA'regular lift
      refine ⟨cMap lift, h.1, actual lift, ?_⟩
      intro φ g hg
      rw [← uniqueMap φ g hg]
      obtain ⟨H, _⟩ := h.2.1 φ
      exact ⟨H⟩
    obtain ⟨f, hf, hLift, hLifts⟩ := comparisons
    let := hf
    obtain ⟨T, t₀, t₁, hT, b, c, hbc⟩ :=
      existsRoof hCP hCQ f
    rcases hbc with ⟨hb, hc, hb₀, hb₁, hc₀, hc₁, hroof⟩
    let H : Homotopy (b ≫ f) c := Classical.choice hroof
    let := hb
    let := hc
    obtain ⟨u₀, u₁, hU, m_b, m_c, hm_b, hm_c⟩ :
        ∃ (u₀ u₁ : ℕ) (_ : HasTwoTermProjectiveRanks T u₀ u₁) (m_b m_c : ℕ),
          (u₀ = m_b + d ∧ u₀ = m_c + d') ∧
          (u₁ = m_b + (d - 1) ∧ u₁ = m_c + (d' - 1)) := by
      cases subsingleton_or_nontrivial B' with
      | inl h =>
        letI := h
        refine ⟨d + d', d + d' - 1, { hT with
          rank₀ := fun x => isEmptyElim x
          rank₁ := fun x => isEmptyElim x }, d', d, ?_, ?_⟩ <;> constructor <;> omega
      | inr h =>
        letI := h
        obtain ⟨m_b, hb₀', hb₁', _⟩ :=
          (affineSurjectiveTwoTermKernel hT hCP b hb₀ hb₁).2.2.2.2
        obtain ⟨m_c, hc₀', hc₁', _⟩ :=
          (affineSurjectiveTwoTermKernel hT hCQ c hc₀ hc₁).2.2.2.2
        exact ⟨t₀, t₁, hT, m_b, m_c, ⟨hb₀'.symm, hc₀'.symm⟩, hb₁'.symm, hc₁'.symm⟩
    have hdet := onRoof hCP hCQ hU f hf b c hb₀ hb₁ hc₀ hc₁ H
    refine ⟨⟨f, hLift, hf, T, u₀, u₁, hU, m_b, m_c, hm_b, hm_c, b, c, hb, hc, hb₀, hb₁, hc₀, hc₁, ⟨H⟩⟩, ?_⟩
    refine ⟨α ≪≫ F.mapIso (detMap hCP hCQ f hf).toModuleIso ≪≫ β.symm, ?_, ?_⟩
    · intro φ g hg U u₀ u₁ hU m_b' m_c' hm_b' hm_c' b' c' _ _ hb'₀ hb'₁ hc'₀ hc'₁ hgLift H'
      obtain ⟨Hfg⟩ := hLifts φ g hgLift
      have hdet' := onRoof hCP hCQ hU g hg b' c' hb'₀ hb'₁ hc'₀ hc'₁ H'
      rw [homotopyInvariant hCP hCQ f g hf hg Hfg, hdet']
    · intro other hOther
      rw [hOther lift f T u₀ u₁ hU m_b m_c hm_b hm_c b c hb₀ hb₁ hc₀ hc₁ hLift H,
        hdet]

end HodgeAtoms
