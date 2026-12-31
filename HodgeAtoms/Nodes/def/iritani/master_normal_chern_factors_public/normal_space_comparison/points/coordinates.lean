module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.evaluate_derivative
import TauCeti.RingTheory.Derivation.FormallyEtale
import Mathlib.RingTheory.RingHom.Etale

public section

open AlgebraicGeometry CategoryTheory Topology
open scoped AlgebraicGeometry Manifold ContDiff Topology

namespace HodgeAtoms

/-- A derivation along a ring map which vanishes on the image of an étale map is zero. -/
theorem derivation_eq_zero_of_etale {P B K : Type} [CommRing P] [CommRing B] [CommRing K]
    (f : P →+* B) (hf : f.Etale) (φ : B →+* K) (δ : B → K)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = φ a * δ b + φ b * δ a)
    (h0 : ∀ p, δ (f p) = 0) (b : B) : δ b = 0 := by
  letI : Algebra P B := f.toAlgebra
  letI : Algebra B K := φ.toAlgebra
  letI : Algebra P K := (φ.comp f).toAlgebra
  haveI : IsScalarTower P B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FormallyUnramified P B := hf.formallyUnramified
  let D : Derivation P B K := Derivation.mk'
    { toFun := δ
      map_add' := hadd
      map_smul' := fun p b => by
        rw [Algebra.smul_def, hmul, RingHom.algebraMap_toAlgebra, h0, mul_zero, add_zero]
        rfl }
    (fun a b => hmul a b)
  have hD : D = 0 := Derivation.eq_of_formallyUnramified (S := P) fun p => h0 p
  exact DFunLike.congr_fun hD b

/-- The chosen étale coordinates at a complex point, as germs of regular functions. -/
noncomputable def coordinateGerm {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y) (a : Fin d) :
    Y.left.presheaf.stalk w.underlying :=
  Y.left.presheaf.germ _ w.underlying (ComplexPoint.localEtaleCoordinates Y d w).mem
    ((ComplexPoint.localEtaleCoordinates Y d w).coordinateAlgHom (MvPolynomial.X a))

/-- A derivation of the local ring at a complex point which vanishes on constants and on the
étale coordinates is zero. -/
theorem stalkDerivation_eq_zero_of_coordinates {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (δ : Y.left.presheaf.stalk w.underlying → ℂ)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = w.stalkHom a * δ b + w.stalkHom b * δ a)
    (hconst : ∀ c : ℂ, δ (@algebraMap ℂ (Y.left.presheaf.stalk w.underlying) _ _
      (Y.hom.stalkAlgebra w.underlying) c) = 0)
    (hcoord : ∀ a, δ (coordinateGerm d w a) = 0) (α : Y.left.presheaf.stalk w.underlying) :
    δ α = 0 := by
  let D := ComplexPoint.localEtaleCoordinates Y d w
  letI : Algebra ℂ Γ(Y.left, D.neighborhood) := overSpecAlgebra Y D.neighborhood
  let gm := (Y.left.presheaf.germ D.neighborhood w.underlying D.mem).hom
  have hpoly : ∀ p : MvPolynomial (Fin d) ℂ, δ (gm (D.coordinateAlgHom p)) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : gm (D.coordinateAlgHom (MvPolynomial.C c)) =
          @algebraMap ℂ (Y.left.presheaf.stalk w.underlying) _ _
            (Y.hom.stalkAlgebra w.underlying) c := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact germ_algebraMap w D.neighborhood D.mem c
      rw [hc, hconst]
    | add p q hp hq => rw [map_add, map_add, hadd, hp, hq, add_zero]
    | mul_X p a hp =>
      rw [map_mul, map_mul, hmul, hp, mul_zero, add_zero]
      exact (congrArg _ (hcoord a)).trans (mul_zero _)
  have hU : ∀ b, δ (gm b) = 0 := derivation_eq_zero_of_etale D.coordinateAlgHom.toRingHom D.etale
    (w.stalkHom.hom.comp gm) (fun b => δ (gm b)) (fun a b => by simp only [map_add, hadd])
    (fun a b => by simp only [map_mul, hmul]; rfl) hpoly
  letI := Y.left.presheaf.algebra_section_stalk ⟨w.underlying, D.mem⟩
  haveI := D.isAffine.isLocalization_stalk ⟨w.underlying, D.mem⟩
  obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.surj
    (D.isAffine.primeIdealOf ⟨w.underlying, D.mem⟩).asIdeal.primeCompl α
  have hg : (algebraMap Γ(Y.left, D.neighborhood) (Y.left.presheaf.stalk w.underlying)) = gm :=
    Y.left.presheaf.stalk_open_algebraMap ⟨w.underlying, D.mem⟩
  have hu : IsUnit (gm t.1) := by
    rw [← hg]
    exact IsLocalization.map_units (Y.left.presheaf.stalk w.underlying) t
  have h1 : δ (α * gm t.1) = 0 := by
    rw [← hg, hst, hg]
    exact hU s
  rw [hmul, hU, mul_zero, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_left (hu.map w.stalkHom.hom).ne_zero

/-- In the chosen chart at a complex point the derivative of the coordinate `a` is the
projection to the coordinate `a` of the tangent vector. -/
theorem germDerivFun_coordinateGerm {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) (a : Fin d) :
    germDerivFun d w v (coordinateGerm d w a) = (show Fin d → ℂ from v) a := by
  let D := ComplexPoint.localEtaleCoordinates Y d w
  have hle : D.ambientCoordinateOpen = D.neighborhood := D.neighborhood.ι_image_top
  have hw : w.underlying ∈ D.ambientCoordinateOpen := hle ▸ D.mem
  have hgerm : Y.left.presheaf.germ D.ambientCoordinateOpen w.underlying hw
      (D.ambientCoordinateSection a) = coordinateGerm d w a := by
    have hsec : D.ambientCoordinateSection a =
        Y.left.presheaf.map (homOfLE hle.le).op (D.coordinateAlgHom (MvPolynomial.X a)) := by
      first
      | rfl
      | (simp only [LocalEtaleCoordinates.ambientCoordinateSection,
          LocalEtaleCoordinates.coordinateRingHomOnOpen, Scheme.Opens.ι_appIso]
         rfl)
    rw [hsec]
    exact TopCat.Presheaf.germ_res_apply Y.left.presheaf (homOfLE hle.le) w.underlying hw _
  rw [← germDerivFun_eq d w v (coordinateGerm d w a) D.ambientCoordinateOpen hw
    (D.ambientCoordinateSection a) hgerm]
  have hsrc : w ∈ (ComplexPoint.localChart Y d w).source :=
    ComplexPoint.mem_localChart_source Y d w
  have hder : HasMFDerivAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
      (fun x => Point.evaluate D.ambientCoordinateOpen (D.ambientCoordinateSection a) x) w
      (ContinuousLinearMap.proj a : (Fin d → ℂ) →L[ℂ] ℂ) := by
    refine ⟨(mdifferentiableAt_evaluate (n := d) w _ hw _).continuousAt, ?_⟩
    have hev : writtenInExtChartAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) w
        (fun x => Point.evaluate D.ambientCoordinateOpen (D.ambientCoordinateSection a) x) =ᶠ[
          𝓝 (extChartAt 𝓘(ℂ, Fin d → ℂ) w w)]
        (ContinuousLinearMap.proj a : (Fin d → ℂ) →L[ℂ] ℂ) := by
      filter_upwards [(ComplexPoint.localChart Y d w).open_target.mem_nhds
        ((ComplexPoint.localChart Y d w).map_source hsrc)] with y hy
      have hq := (ComplexPoint.localChart Y d w).map_target hy
      have := ComplexPoint.localChart_apply_component_eq_evaluate Y d w _ hq a
      rw [(ComplexPoint.localChart Y d w).right_inv hy] at this
      exact this.symm
    exact ((ContinuousLinearMap.proj a : (Fin d → ℂ) →L[ℂ] ℂ).hasFDerivAt.congr_of_eventuallyEq
      hev).hasFDerivWithinAt
  rw [hder.mfderiv]
  rfl

end HodgeAtoms
