module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJPoint_restricts_to_twistedCone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterFixedNormalX
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterFixedNormalZ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterFixedNormalXt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterCenterLocalizedEuler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_line_twist_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.exceptional_line_twist_class

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- Fixed-locus twisted restriction (Iritani, Proposition 4.2). First part: for a smooth
projective variety `Y` with an action of `T = ℂˣ`, a component `F` of the fixed locus with normal
weight bundles `V`, and a point `f = J_Y(t)` of the equivariant Givental cone of `Y` given by a
family of rational coefficients, the expansion of `f|_F` at `z = 0` is the
`(N_F, e_T⁻¹)`-twisted `J`-function of `τ_F = [f|_F - z]_+`, with `Q_F^d ↦ Q^{i_* d}`.
Second part: for the master space `W` and `f = z J_W(θ)`, the same holds on the three fixed
components `X`, `Z` and `X̃`, whose normal weight bundles are `O_X` (weight `-1`), `N_{Z/X}`
(weight `-1`) with `O_Z` (weight `1`), and `O_{X̃}(-D)` (weight `1`), and whose equivariant normal
Euler classes are the master normal Chern factors at `c = 0`.

The function `pos` gives the finite stage at which a bulk variable enters: each stage has finitely
many variables (for `W`, `pos (i, k) = k` is an example). It need not be monotone: for `N ≥ 2` no
strictly monotone function from `Fin N ×ₗ ℕ` to `ℕ` exists. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction"]
theorem fixedLocusTwistedRestriction :
    (∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (A : InvertibleSheaf Y.over.left), IsAmple Y.over.left A →
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
      ∀ {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ),
        (∀ n, {j | pos j ≤ n}.Finite) →
      ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
        (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart F) (deg j)) →
      ∀ fam : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
          LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ,
        IsEquivariantBigJPoint Y A degx pos fam →
        RestrictsToInverseEulerTwistedCone Y F i hWt V A degx pos φ deg fam) ∧
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
      [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
      (r : ℕ) (hr : 2 ≤ r)
      (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
        (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
      (g : degenerationGeometry X.over I
        ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩),
      let W := masterEquivariantTarget X I
      letI : ModObj (T).X W.over := g.action
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint W.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := complexPoint_continuousSMul W.over
      let centre := masterCenterNormalData X I r hr hcodim
      let Z : SmoothProjectiveComplexVariety := centre.1
      let Xt := smoothCenterBlowupVariety X I r hr hcodim
      let iX : X.over ⟶ W.over := g.infinityComponent
      let iZ : Z.over ⟶ W.over := centre.2.1.hom ≫ g.centerComponent
      let iXt : Xt.over ⟶ W.over := g.special
      let VX : ({-1} : Finset ℤ) → FiniteLocallyFreeSheaf X.scheme :=
        fun _ => FiniteLocallyFreeSheaf.free X.scheme PUnit
      let VZ : ({-1, 1} : Finset ℤ) → FiniteLocallyFreeSheaf Z.scheme := fun α =>
        if α.1 = -1 then centre.2.2.2.2.2.2.1.1 else FiniteLocallyFreeSheaf.free Z.scheme PUnit
      let VXt : ({1} : Finset ℤ) → FiniteLocallyFreeSheaf Xt.scheme := fun _ =>
        (InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj g.ordinaryCartier.toInvertibleSheaf
      (IsTorusFixedComponent W X iX ∧ IsNormalWeightDecomposition W X iX {-1} VX ∧
        IsLocalizedLaurentClass (ComplexPoint X.over) (equivariantEulerClass X (by decide) VX)
          (masterNormalFactorX X.over 0)) ∧
      (IsTorusFixedComponent W Z iZ ∧ IsNormalWeightDecomposition W Z iZ {-1, 1} VZ ∧
        IsLocalizedLaurentClass (ComplexPoint Z[X.over, I])
          (equivariantEulerClass Z (by decide) VZ)
          (masterNormalFactorZNeg (ComplexPoint Z[X.over, I]) r
            (centerNormalChernClass X I r hcodim) 0 * masterNormalFactorZPos X.over I 0)) ∧
      (IsTorusFixedComponent W Xt iXt ∧ IsNormalWeightDecomposition W Xt iXt {1} VXt ∧
        IsLocalizedLaurentClass (ComplexPoint Bl[X.over, I])
          (equivariantEulerClass Xt (by decide) VXt) (masterNormalFactorXt X.over I g 0)) ∧
      ∀ [IsClosedImmersion iX.left] [IsClosedImmersion iZ.left] [IsClosedImmersion iXt.left]
        (A : InvertibleSheaf W.over.left), IsAmple W.over.left A →
      ∀ {N : ℕ} (frame : MasterEquivariantFrame X I g N) (pos : Fin N ×ₗ ℕ → ℕ),
        (∀ n, {a | pos a ≤ n}.Finite) →
      ∀ Jfam : effectiveNumericalCurveClasses W.over.hom → ((Fin N ×ₗ ℕ) →₀ ℕ) →
          LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ,
        MasterEquivariantJFunction X I g frame Jfam →
        let degx : Fin N ×ₗ ℕ → ℤ := fun a =>
          2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
        let fam := fun d m => localizedZ (ComplexPoint W.over) * Jfam d m
        (∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing X))
          (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart X) (deg j)) →
          RestrictsToInverseEulerTwistedCone W X iX (by decide) VX A degx pos φ deg fam) ∧
        (∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing Z))
          (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart Z) (deg j)) →
          RestrictsToInverseEulerTwistedCone W Z iZ (by decide) VZ A degx pos φ deg fam) ∧
        (∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing Xt))
          (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart Xt) (deg j)) →
          RestrictsToInverseEulerTwistedCone W Xt iXt (by decide) VXt A degx pos φ deg fam) := by
  refine ⟨bigJPoint_restricts_to_twistedCone, ?_⟩
  intro X I hI hs r hr hc g
  letI : ModObj (T).X (masterEquivariantTarget X I).over := g.action
  have hx := masterFixedNormalX X I r hr hc g
  have hz := masterFixedNormalZ X I r hr hc g
  have ht := masterFixedNormalXt X I r hr hc g
  refine ⟨⟨hx.1, hx.2, isLocalizedLaurentClass_masterNormalFactorX X⟩,
    ⟨hz.1, hz.2, masterCenterLocalizedEuler X I r hr hc⟩,
    ⟨ht.1, ht.2, isLocalizedLaurentClass_masterNormalFactorXt X I r hr hc g⟩, ?_⟩
  refine fun _ _ _ A hA {N} frame pos hp Jfam hJ => ?_
  have hj := masterJ_isBigJPoint X I r hr hc g A hA frame pos hp Jfam hJ
  refine ⟨?_, ?_, ?_⟩
  · refine fun {_} _ _ φ deg hd =>
      bigJPoint_restricts_to_twistedCone (masterEquivariantTarget X I) A hA _ _ hx.1
        (Wt := {-1}) (by decide) _ hx.2 _ pos hp φ deg hd _ hj
  · refine fun {_} _ _ φ deg hd =>
      bigJPoint_restricts_to_twistedCone (masterEquivariantTarget X I) A hA _ _ hz.1
        (Wt := {-1, 1}) (by decide) _ hz.2 _ pos hp φ deg hd _ hj
  · refine fun {_} _ _ φ deg hd =>
      bigJPoint_restricts_to_twistedCone (masterEquivariantTarget X I) A hA _ _ ht.1
        (Wt := {1}) (by decide) _ ht.2 _ pos hp φ deg hd _ hj

end HodgeAtoms
