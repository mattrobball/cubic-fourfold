module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import HodgeAtoms.Nodes.«def».concept.poincare_dual.cap_bijective
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.AlgebraicTopology.Cohomology.Manifold
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

public section

open CategoryTheory AlgebraicTopology.Singular Module

namespace HodgeAtoms

/-- Poincare duality turns preservation of the rational fundamental class into a
left inverse for pullback in every Betti cohomology degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.blowup_pullback_injective.left_inverse.fundamental_class_transfer"]
theorem fundamental_class_transfer
    (d n : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin (2 * d) → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin (2 * d) → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin (2 * d) → ℝ) (2 * d))
    (oX : TauCeti.HomologicalOrientation X (Fin (2 * d) → ℝ) (2 * d))
    (f : TopCat.of D ⟶ TopCat.of X)
    (hfund : AlgebraicTopology.Singular.homologyMap ℚ (2 * d) f
        (coefficientFundamentalClass ℚ (2 * d) D oD) =
      coefficientFundamentalClass ℚ (2 * d) X oX) :
    ∃ g : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n).obj (Opposite.op (TopCat.of D))) ⟶
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n).obj (Opposite.op (TopCat.of X))),
      g.hom.comp (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n).map f.op).hom) = LinearMap.id := by
  classical
  by_cases hle : n ≤ 2 * d
  · -- Complementary degree for cap product with the fundamental class.
    let p : ℕ := 2 * d - n
    have hpn : p + n = 2 * d := Nat.sub_add_cancel hle
    let chartD (m : ℕ) (h : 2 * d = m) : ChartedSpace (Fin m → ℝ) D :=
      h ▸ inferInstance
    let chartX (m : ℕ) (h : 2 * d = m) : ChartedSpace (Fin m → ℝ) X :=
      h ▸ inferInstance
    let oDm (m : ℕ) (h : 2 * d = m) :
        @TauCeti.HomologicalOrientation D (Fin m → ℝ) _ _ _ _ _ (chartD m h) m :=
      @Eq.rec ℕ (2 * d)
        (fun m h => @TauCeti.HomologicalOrientation D (Fin m → ℝ) _ _ _ _ _ (chartD m h) m)
        oD m h
    let oXm (m : ℕ) (h : 2 * d = m) :
        @TauCeti.HomologicalOrientation X (Fin m → ℝ) _ _ _ _ _ (chartX m h) m :=
      @Eq.rec ℕ (2 * d)
        (fun m h => @TauCeti.HomologicalOrientation X (Fin m → ℝ) _ _ _ _ _ (chartX m h) m)
        oX m h
    let oD' := oDm (p + n) hpn.symm
    let oX' := oXm (p + n) hpn.symm
    let TD := TopCat.of D
    let TX := TopCat.of X
    let fundD : Homology ℚ TD (p + n) :=
      @coefficientFundamentalClass ℚ _ (p + n) D _ _ (chartD (p + n) hpn.symm) _ oD'
    let fundX : Homology ℚ TX (p + n) :=
      @coefficientFundamentalClass ℚ _ (p + n) X _ _ (chartX (p + n) hpn.symm) _ oX'
    have hfund' : homologyMap ℚ (p + n) f fundD = fundX :=
      @Eq.rec ℕ (2 * d)
        (fun m h =>
          homologyMap ℚ m f
              (@coefficientFundamentalClass ℚ _ m D _ _ (chartD m h) _ (oDm m h)) =
            @coefficientFundamentalClass ℚ _ m X _ _ (chartX m h) _ (oXm m h))
        hfund (p + n) hpn.symm
    let capD : Cohomology ℚ TD p →ₗ[ℚ] Homology ℚ TD n :=
      (LinearMap.flip (standardCapCohomologyLinear ℚ TD p n)) fundD
    let capX : Cohomology ℚ TX p →ₗ[ℚ] Homology ℚ TX n :=
      (LinearMap.flip (standardCapCohomologyLinear ℚ TX p n)) fundX
    have hcapX : Function.Bijective capX := by
      have hPD := @standardCap_coefficientFundamentalClass_bijective ℚ _ p n X _ _
        (chartX (p + n) hpn.symm) _ oX'
      have hfun : (⇑capX) = fun α => standardCapCohomologyLinear ℚ TX p n α fundX := by
        ext α
        simp [capX, fundX, LinearMap.flip_apply]
      rw [hfun]
      exact hPD
    let PD_X : Cohomology ℚ TX p ≃ₗ[ℚ] Homology ℚ TX n :=
      LinearEquiv.ofBijective capX hcapX
    let push : Homology ℚ TD n →ₗ[ℚ] Homology ℚ TX n := homologyMap ℚ n f
    let pullHC : Cohomology ℚ TX p →ₗ[ℚ] Cohomology ℚ TD p := cohomologyMap ℚ p f
    -- Projection formula: f_* (f^* α ∩ [D]) = α ∩ f_*[D] = α ∩ [X].
    have hproj : push.comp (capD.comp pullHC) = capX := by
      ext α
      simp only [LinearMap.comp_apply, capD, capX, pullHC, push, LinearMap.flip_apply]
      rw [standardCapCohomologyLinear_naturality ℚ f p n α fundD, hfund']
    -- Right inverse of homology pushforward, then transpose to a cohomology left inverse.
    let r : Homology ℚ TX n →ₗ[ℚ] Homology ℚ TD n :=
      capD.comp (pullHC.comp PD_X.symm.toLinearMap)
    have hr : push.comp r = LinearMap.id := by
      ext x
      have hprojx := LinearMap.congr_fun hproj (PD_X.symm.toLinearMap x)
      simp only [r, LinearMap.comp_apply, LinearMap.id_apply] at hprojx ⊢
      rw [hprojx]
      exact PD_X.apply_symm_apply x
    let eD : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n ≃ₗ[ℚ]
        Dual ℚ (Homology ℚ TD n) :=
      TD.singularCohomologyDualEquiv n
    let eX : TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n ≃ₗ[ℚ]
        Dual ℚ (Homology ℚ TX n) :=
      TX.singularCohomologyDualEquiv n
    let gLin : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →ₗ[ℚ]
        TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n :=
      eX.symm.toLinearMap.comp ((Dual.transpose r).comp eD.toLinearMap)
    have hleft : gLin.comp (TopCat.singularCohomologyMap f n).hom = LinearMap.id := by
      ext α
      simp only [gLin, LinearMap.comp_apply, LinearMap.id_apply]
      have hnat := TD.singularCohomologyDualEquiv_singularCohomologyMap f n α
      have hnat' : eD.toLinearMap ((TopCat.singularCohomologyMap f n).hom α) =
          Dual.transpose push (eX α) := by
        simpa [eD, eX, push, homologyMap, LinearEquiv.coe_toLinearMap] using hnat
      rw [hnat', ← LinearMap.comp_apply (Dual.transpose r) (Dual.transpose push),
        ← Dual.transpose_comp, hr, Dual.transpose_apply, LinearMap.comp_id]
      exact eX.symm_apply_apply α
    refine ⟨ModuleCat.ofHom gLin, ?_⟩
    simp only [TauCeti.singularCohomologyFunctor_map, Opposite.unop_op]
    exact hleft
  · -- Above the manifold dimension both rational Betti groups vanish, so pullback is the
    -- unique map of zero modules and the zero map is a left inverse.
    have hlt : 2 * d < n := Nat.lt_of_not_ge hle
    have hX : CategoryTheory.Limits.IsZero ((TopCat.of X).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) :=
      TauCeti.isZero_singularCohomology_of_compactSpace (M := X) (E := Fin (2 * d) → ℝ)
        (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) (Module.finrank_fin_fun ℝ) hlt
    have : Subsingleton ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n).obj (Opposite.op (TopCat.of X))) := by
      simpa [TauCeti.singularCohomologyFunctor_obj] using ModuleCat.subsingleton_of_isZero hX
    refine ⟨0, ?_⟩
    ext x
    simp

end HodgeAtoms
