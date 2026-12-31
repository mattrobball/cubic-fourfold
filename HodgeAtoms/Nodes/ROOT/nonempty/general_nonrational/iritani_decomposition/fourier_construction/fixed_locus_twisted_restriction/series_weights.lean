module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_absent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_nonzero
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


local notation "wt" => TauCeti.SplitTorus.characterGroup (Fin 1)
local notation "T₁" S:max => (splitTorusOver S (ULift.{0} (Fin 1)))
open scoped ZeroObject

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))

/-- At the point two, a spectral splitting for an action pulled through
a torus endomorphism provides retracts for all target characters. -/
theorem bigJFixed_series_weights (F : FppfSliceStack SpecC)
    (hF : IsDeligneMumford (OnBase F).X) {N : D[(OnBase F).X]}
    {e : EquivariantActionGroupoidDescent SpecC (T₁ SpecC).X hF (trivialDmStackGroupAction (T₁ SpecC) F)
        N (groupSchemeActionProduct_isDeligneMumford (T₁ SpecC) (OnBase F) hF) (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (T₁ SpecC) (OnBase F) hF) (smallEtaleHasDerivedCategory _)}
    (W : SplitTorusWeightSummandsObjData 1 F hF N e)
    {Q : StackOver SpecC} (hQ : IsDeligneMumford Q.X)
    (w : StackOver.Hom Q (OnBase F)) {Y : D[Q.X]}
    (cmp : (dmStackDerivedPullback w.left hF hQ).obj N ≅ Y) (A : Y ⟶ Y)
    (z : Over.mk (𝟙 SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X)
    (hz : ∀ χ : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC χ) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ χ 0))
    (τ : Torus ⟶ Torus) (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) :
    let liftWt := fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    (∀ i, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (liftWt i) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (liftWt (emb i))) →
    let t := z ≫ (((Iso₀).hom.hom.hom ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom)
    let J := dmStackDerivedPullback w.left hF hQ
    let g₁ := w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap t.left))
    let Z (χ : Fin 1 →₀ ℤ) := derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) χ) Y
    let P (χ : wt) := ((W.split χ).map J).trans cmp.retract
    (∀ χ : wt, bigJFixed_spectral_retract (A - derivedUnitAction (Z := Q.X) (dmMonomialEndo g₁ χ) Y) (P χ)) →
    ∀ i : Fin 1 →₀ ℤ, ∃ (D₀ : D[Q.X]) (R : Retract D₀ Y),
      bigJFixed_spectral_retract (A - Z i) R ∧
      (∀ j, emb j = i → Nonempty (J.obj (W.summand (Multiplicative.ofAdd j)) ≅ D₀)) ∧
      (i ∉ Set.range emb → IsZero D₀) := by
  intro liftWt he t J g₁ Z P H
  apply bigJFixed_series_absent F hF W hQ w cmp A t z _ emb (bigJFixed_series_character z τ emb he) H
  intro χ hχ
  rw [hz]
  have hn : (2 : ℂ) ^ χ.toAdd 0 ≠ 1 := by
    intro h
    have hr : (2 : ℝ) ^ χ.toAdd 0 = (2 : ℝ) ^ (0 : ℤ) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_zpow,Complex.ofReal_ofNat,zpow_zero,Complex.ofReal_one] using h
    have h0 := (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective hr
    exact hχ (congrArg Multiplicative.ofAdd (show χ.toAdd = (0 : Fin 1 →₀ ℤ) from
      Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact h0))
  let g := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map g
  rw [map_sub,map_one] at hu
  exact hu

end HodgeAtoms.Stack
