module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
import all HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
import all HodgeAtoms.Nodes.change.«44bd4949e9d060d259ce68b3»
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.input
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.result

import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.degree

import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.weights.api

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over)) n))
    (deg : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)

local notation "Z" => PSigma.fst (masterCenterNormalData X I r hr hcodim)
local notation "Vcen" => masterCenterNormalWeightFamily X I r hr hcodim gKir
local notation "ψ" => φ.map (complexBettiToTauCeti (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Z))))
local notation "D" => (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z))
local notation "ρ" => (fun d : D => Prod.snd (Prod.snd (Prod.snd
  (masterFourierNovikovExponents X I r hr hcodim gKir)) d))

/-- A single completed finite input realizes every coefficient of the center
big J-function, with its Fourier shift. -/
theorem masterCenterTwistedBigJ_qrr
    (𝒜 : InvertibleSheaf (Z).over.left) (h𝒜 : IsAmple (Z).over.left 𝒜)
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) :
    let ω := energyOnEffectiveNumericalClasses (Z).over.hom 𝒜
    let wt := bulkWeightOfFinset deg U
    let pos := bulkPos (U := U)
    ∃ (hψ : ∀ i, ψ i ∈ DirectSum.summand ℂ (cohomologyPart Z) (deg i))
      (t : (qrrAdmissibleCompletion Z 𝒜 h𝒜 pos bulkPos_strictMono wt).admissibleInputs),
      (∀ n, t.1.1 n = centerQrrFinsetInputStage ω (V := cohomologyPart Z) ψ deg U n) ∧
      ∀ (d : D) (L : ℕ) (k : ℤ) (b : J)
        (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)}),
        (∀ u h, a ⟨u,h⟩ = m u) →
        (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) →
        ∃ N : ℕ, ∀ n ≥ N, ∀ f : Poly D wt,
          Ideal.Quotient.mk (filtration ω wt pos n) f =
            loopCoord ω wt pos ψ n k b
              (((qrrNormalizedTwist Z 𝒜 h𝒜 pos bulkPos_strictMono wt {-1,1} (by decide) Vcen).jFunction
                ψ deg hψ t).1 n) →
          (polyBasis D wt).repr f ((L,d),(a,s)) =
            (-1 : ℂ) ^ ρ d * (ψ).repr ((masterCenterTwistedBigJ X I r hr hcodim gKir φ deg hφ d
              (m.embDomain (Function.Embedding.subtype _)) k).coeff
                (m.sum (fun u c => (c : ℤ) * bulkLam u.1) - L - ρ d)) b := by
  intro ω wt pos
  obtain ⟨hm,hp⟩ := masterCenterNormalWeightFamily_iso_normal_and_trivial X I r hr hcodim gKir
  have hdeg := center_normal_degrees_of_iso X I r hr hcodim gKir hm hp
  have hψ : ∀ i, ψ i ∈ DirectSum.summand ℂ (cohomologyPart Z) (deg i) := by
    intro i
    obtain ⟨x,hx⟩ := hφ i
    rw [DirectSum.summand_def, Module.Basis.map_apply, hx]
    refine ⟨(complexBettiCompare (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Z))) (deg i)).symm x, ?_⟩
    rw [← LinearEquiv.symm_apply_eq]
    refine (complexBettiToTauCeti_symm_of Z (deg i)
      ((complexBettiCompare (TopCat.of (ComplexPoint (Z).over)) (deg i)).symm x)).trans ?_
    rw [LinearEquiv.apply_symm_apply]
  obtain ⟨t,ht⟩ := exists_centerQrrFinsetInput Z 𝒜 h𝒜 ψ deg hψ U
  refine ⟨hψ,t,ht,?_⟩
  intro d L k b m a s ha hs
  have hz (v : ({-1,1} : Finset ℤ)) (hv : v ≠ ⟨-1,by decide⟩) :
      bundleFirstChernDegree Z (Vcen v) d = 0 := by
    have he : v = ⟨1,by decide⟩ := by
      apply Subtype.ext
      exact (Finset.mem_singleton.mp ((Finset.mem_insert.mp v.2).resolve_left
        (fun h => hv (Subtype.ext h))))
    rw [he]
    exact (hdeg d).2
  have h := centerQrrJFunction_euler_coordinate Z 𝒜 h𝒜 (by decide : 0 ∉ ({-1,1} : Finset ℤ))
    Vcen ψ deg hψ U t ht ⟨-1,by decide⟩ rfl d L k b hz m a s ha hs
  dsimp only at h
  rw [(hdeg d).1] at h
  exact h

end HodgeAtoms
