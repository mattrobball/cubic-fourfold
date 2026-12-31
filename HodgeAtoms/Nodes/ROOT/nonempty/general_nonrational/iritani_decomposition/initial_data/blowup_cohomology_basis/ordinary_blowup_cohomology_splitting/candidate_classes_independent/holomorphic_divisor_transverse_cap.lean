module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child4
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_cap
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
import TauCeti.Geometry.Manifold.Complex.Orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.gysin_pullback

public section

open CategoryTheory AlgebraicTopology.Singular Manifold MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Homology form of transverse pullback for the degree-two Betti Gysin image of a
closed holomorphic divisor. The normal-line isomorphism is complex linear, so in
adapted real charts it has degree `+1`. -/
@[blueprint "holomorphic_divisor_transverse_cap"]
theorem holomorphicDivisorTransverseCap
    (cP cD cX cY : ℕ) (hx : cX = cP + 1) (hy : cY = cD + 1)
    (P D X Y : Type)
    [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (Fin cP → ℂ) P] [IsManifold 𝓘(ℂ, Fin cP → ℂ) ω P]
    [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ChartedSpace (Fin cD → ℂ) D] [IsManifold 𝓘(ℂ, Fin cD → ℂ) ω D]
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin cX → ℂ) X] [IsManifold 𝓘(ℂ, Fin cX → ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (Fin cY → ℂ) Y] [IsManifold 𝓘(ℂ, Fin cY → ℂ) ω Y]
    (a : P → D) (b : P → X) (j : D → Y) (f : X → Y)
    (ha : ContMDiff 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cD → ℂ) ω a)
    (hf : ContMDiff 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) ω f)
    (hb : IsSmoothEmbedding 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cX → ℂ) ω b)
    (hj : IsSmoothEmbedding 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin cY → ℂ) ω j)
    (hcomm : j ∘ a = f ∘ b)
    (hexact : Set.range b = f ⁻¹' Set.range j)
    (hNormal : ∀ p : P, ∃ hcarry :
        hb.isImmersion.tangentRange p (by decide) ≤
          (hj.isImmersion.tangentRange (a p) (by decide)).comap
            (mfderiv 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) f (b p)).toLinearMap,
        Function.Bijective
          ((hb.isImmersion.tangentRange p (by decide)).mapQ
            (hj.isImmersion.tangentRange (a p) (by decide))
            ((mfderiv 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) f (b p)).toLinearMap)
            hcarry))
    (m : ℕ) (hmP : m ≤ 2 * cP) (hmD : m ≤ 2 * cD)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) :
    let orientedP := complexChartTauOrientation cP P
    let orientedD := complexChartTauOrientation cD D
    let orientedX := complexChartTauOrientation cX X
    let orientedY := complexChartTauOrientation cY Y
    letI := orientedP.choose
    letI := orientedD.choose
    letI := orientedX.choose
    letI := orientedY.choose
    let oP := orientedP.choose_spec.choose
    let oD := orientedD.choose_spec.choose
    let oX := orientedX.choose_spec.choose
    let oY := orientedY.choose_spec.choose
    let bTop : TopCat.of P ⟶ TopCat.of X :=
      TopCat.ofHom ⟨b, hb.isEmbedding.continuous⟩
    let jTop : TopCat.of D ⟶ TopCat.of Y :=
      TopCat.ofHom ⟨j, hj.isEmbedding.continuous⟩
    let aTop : TopCat.of P ⟶ TopCat.of D :=
      TopCat.ofHom ⟨a, ha.continuous⟩
    let fTop : TopCat.of X ⟶ TopCat.of Y :=
      TopCat.ofHom ⟨f, hf.continuous⟩
    (complexCoefficientCap (TopCat.of X) (m + 2) (2 * cP - m) (2 * cX) (by omega)
        ((TopCat.singularCohomologyMap fTop (m + 2)).hom
          (bettiOrientedGysinPushforward ℂ (2 * cD) (2 * cY) D Y oD oY jTop
            m (m + 2) (by omega) α))).hom
        (coefficientFundamentalClass ℂ (2 * cX) X oX) =
      homologyMap ℂ (2 * cP - m) bTop
        ((complexCoefficientCap (TopCat.of P) m (2 * cP - m) (2 * cP)
            (Nat.add_sub_cancel' hmP)
            ((TopCat.singularCohomologyMap aTop m).hom α)).hom
          (coefficientFundamentalClass ℂ (2 * cP) P oP)) := by
  subst hx hy
  have : IsManifold 𝓘(ℝ, Fin cP → ℂ) ω P := TauCeti.ComplexManifold.isManifold_real
  have : IsManifold 𝓘(ℝ, Fin (cP + 1) → ℂ) ω X := TauCeti.ComplexManifold.isManifold_real
  have : IsManifold 𝓘(ℝ, Fin cD → ℂ) ω D := TauCeti.ComplexManifold.isManifold_real
  have : IsManifold 𝓘(ℝ, Fin (cD + 1) → ℂ) ω Y := TauCeti.ComplexManifold.isManifold_real
  have : IsManifold 𝓘(ℝ, Fin cP → ℂ) ∞ P := .of_le (n := ω) le_top
  have : IsManifold 𝓘(ℝ, Fin (cP + 1) → ℂ) ∞ X := .of_le (n := ω) le_top
  have : IsManifold 𝓘(ℝ, Fin cD → ℂ) ∞ D := .of_le (n := ω) le_top
  have : IsManifold 𝓘(ℝ, Fin (cD + 1) → ℂ) ∞ Y := .of_le (n := ω) le_top
  have hP1 : IsManifold 𝓘(ℂ, Fin cP → ℂ) ∞ P := .of_le (n := ω) le_top
  have hD1 : IsManifold 𝓘(ℂ, Fin cD → ℂ) ∞ D := .of_le (n := ω) le_top
  have hX1 : IsManifold 𝓘(ℂ, Fin (cP + 1) → ℂ) ∞ X := .of_le (n := ω) le_top
  have hY1 : IsManifold 𝓘(ℂ, Fin (cD + 1) → ℂ) ∞ Y := .of_le (n := ω) le_top
  obtain ⟨b, rfl⟩ : ∃ e : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin cP → ℂ) 𝓘(ℝ, Fin (cP + 1) → ℂ) ∞ P X,
      ⇑e = b :=
    ⟨.ofIsSmoothEmbedding b ((hb.of_le (n := ∞) le_top).restrictScalars ℝ (by simp)),
      TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _⟩
  obtain ⟨j, rfl⟩ : ∃ e : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin cD → ℂ) 𝓘(ℝ, Fin (cD + 1) → ℂ) ∞ D Y,
      ⇑e = j :=
    ⟨.ofIsSmoothEmbedding j ((hj.of_le (n := ∞) le_top).restrictScalars ℝ (by simp)),
      TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _⟩
  let _ := (complexChartTauOrientation cP P).choose
  let _ := (complexChartTauOrientation cD D).choose
  let _ := (complexChartTauOrientation (cP + 1) X).choose
  let _ := (complexChartTauOrientation (cD + 1) Y).choose
  have hgys := singularCohomologyMap_gysin_of_transverse cP cD P D X Y a b j f ha.continuous hf
    hb.isImmersion hj.isImmersion (fun p ↦ (congrFun hcomm p).symm) hexact (by decide) hNormal m
    hmP hmD α
  refine Eq.trans ?_ (bettiDivisorGysin_cap (2 * cP) (2 * (cP + 1)) P X
    (complexChartTauOrientation cP P).choose_spec.choose
    (complexChartTauOrientation (cP + 1) X).choose_spec.choose
    (TopCat.ofHom ⟨b, hb.isEmbedding.continuous⟩) (by omega) m hmP
    (TopCat.singularCohomologyMap (TopCat.ofHom ⟨a, ha.continuous⟩) m α)).symm
  exact congrArg (fun β ↦ (complexCoefficientCap (TopCat.of X) (m + 2) (2 * cP - m)
    (2 * (cP + 1)) (by omega) β).hom (coefficientFundamentalClass ℂ (2 * (cP + 1)) X
      (complexChartTauOrientation (cP + 1) X).choose_spec.choose)) hgys

end HodgeAtoms
