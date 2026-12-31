module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_embedding
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack TauCeti.AlgebraicGeometry
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

/-- Pull any line character through the isogeny using the same signed lattice map. -/
theorem bigJFixed_cap_character (ρ : T' ⟶ T') (hρ : TauCeti.GroupScheme.IsIsogeny ρ)
    (a : Wt) : ∃ b : Wt, ρ ≫ ch a = ch b := by
  obtain ⟨s,_,hs⟩ := bigJFixed_weight_embedding ρ hρ
  let i := Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-a)
  have eq : Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i) = a := by
    apply Finsupp.ext
    rintro ⟨j⟩
    change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding j) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply]
    change -Finsupp.embDomain _ _ (Equiv.ulift.toEmbedding (ULift.up j)) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply, neg_neg]
  have h := hs i
  dsimp only at h
  rw [eq] at h
  exact ⟨_,h⟩

/-- The new character twist of a line has rank one and the prescribed Euler cap. -/
theorem bigJFixed_cap_twist (X : AffineEquivariantDMStack ℂ 1)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X)
    (hV : ∀ y t, (V.pullback y).rank t = 1) (a : Wt) :
    let q := (stackActionQuotientForget T' X.stack X.action).left
    let M := stackFiniteLocallyFree_tensor V (stackFiniteLocallyFree_pullback q
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm a))
    (∀ y t, (M.pullback y).rank t = 1) ∧
    localizedEquivariantChernCap X M 1 =
      localizedEquivariantChowCap X (characterWeightEulerFactor X V 1 a) := by
  intro q M
  exact ⟨stackFiniteLocallyFree_tensor_rank_one V _ 1 hV
    (stackFiniteLocallyFree_pullback_rank q _ 1 (fun y t => torusCharacterLine_rank a y t)),
    localizedEquivariantChernCap_tensor_line_character X V 1 hV a⟩

end HodgeAtoms
