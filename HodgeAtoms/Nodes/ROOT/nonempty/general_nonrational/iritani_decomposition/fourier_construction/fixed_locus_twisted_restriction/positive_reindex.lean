module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reweight_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_mark
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_match
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ
local notation "dn[" b "]" => Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) b
local notation "tw(" Q "," π "," E "," b ")" => stackFiniteLocallyFree_tensor (PB π E)
    (PB (stackActionQuotientForget Tgrp (Q).stack (Q).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm b))


local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open MarkedCurveSections CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "G₀" => splitTorusOver Ground (ULift.{0} (Fin 1))
local notation "ρ" => (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom
local notation "mon(" Q "," z "," κ ")" => fun R u =>
    (Scheme.Γ.map ((((Q).toBase.vcomp (schemeStackMap (Over.Hom.left z))).app
      ⟨op (Spec R)⟩).toFunctor.obj u).down.as.op) (splitTorusMonomial Ground κ)

/-- Translate the ordered arm survivors and the free central survivors to
the marking order and character indices of the cap calculation. -/
theorem bigJFixed_positive_reindex {Q : StackOver Ground} {A D : StackInGroupoids.{0}}
    {m n h : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h → Fin m)
    (inc : StackInGroupoids.Hom Q.X A) (x : St Q.X ⟶ St D) (v : x ≅ x)
    (b : St D ⟶ markedCurveStack (h+1))
    (z : Over.mk (𝟙 Ground) ⟶ (G₀).X)
    (C : Fin (m+1) → StackFiniteLocallyFreeModule A)
    (B : Fin h → StackFiniteLocallyFreeModule A) (χ : Fin h → Wt) :
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let count := fun j => (slots (u j)).card
    let free := (Finset.univ.map u)ᶜ
    ∀ (E : ∀ j, Fin (count j) → StackFiniteLocallyFreeModule A)
      (w : ∀ j, Fin (count j) → Wt),
    (∀ j i, B (ord (u j) i) = E j i ∧ χ (ord (u j) i) = w j i) →
    (∀ i, σ i ∈ free → B i = C (σ i).castSucc ∧ χ i = 0) →
    (∀ i : Fin h, σ i ∈ free →
      BigJFixedSurvivor x v b i.castSucc (PB inc (C (σ i).castSucc)) (fun _ _ => 1)) →
    (∀ j i, BigJFixedSurvivor x v b (ord (u j) i).castSucc (PB inc (E j i))
      (mon(Q,z,dn[w j i]))) →
    ∀ i : Fin h, BigJFixedSurvivor x v b i.castSucc (PB inc (B i)) (mon(Q,z,dn[χ i])) := by
  intro slots ord count free E w arm cen hc he i
  by_cases hi : σ i ∈ free
  · rw [(cen i hi).1,(cen i hi).2]
    refine (congrArg (BigJFixedSurvivor x v b i.castSucc (PB inc (C (σ i).castSucc))) ?_).mpr (hc i hi)
    funext R t
    simp only [Finsupp.embDomain_zero,Finsupp.coe_zero,splitTorusMonomial_zero_eq_one,map_one]
    rfl
  obtain ⟨j,hj⟩ : ∃ j, u j = σ i := by simpa [free] using hi
  have hit : i ∈ Set.range (ord (u j)) := by
    rw [show Set.range (ord (u j)) = ↑(slots (u j)) from Finset.range_orderEmbOfFin _ rfl]
    simp [slots,hj]
  obtain ⟨l,rfl⟩ := hit
  rw [(arm j l).1,(arm j l).2]
  exact he j l
end HodgeAtoms.Stack
