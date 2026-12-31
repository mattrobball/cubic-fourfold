module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_padding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_sum_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.padded_fold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_sum
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

local notation "Idx" => (Fin 1 →₀ ℤ)

/-- On the cover, the padded normal weight bundles realize the actual
normal insertion for any enlargement of the common support. -/
theorem bigJFixed_normal_stage {W : Finset ℤ} (hw : 0 ∉ W)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (X Q : AffineEquivariantDMStack ℂ 1) (f : X.action.action ⟶ Q.action.action)
    {U Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom (Quo[X]).X U)
    (π : StackInGroupoids.Hom (Quo[Q]).X Y) (inc : StackInGroupoids.Hom U Y)
    (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
      ((equivariantQuotientMap X Q f).vcomp π))
    (l : List W) (hl : l.Nodup) (hall : l.toFinset = Finset.univ)
    (B : W → StackFiniteLocallyFreeModule Y) (d : W → ℕ)
    (hr : ∀ a x t, ((B a).pullback x).rank t = d a) :
    let κ := fun a : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • χ))
    let wt := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let V := fun a => stackFiniteLocallyFree_pullback π (B a)
    let R := Twist[Q, l, V, (fun a : W => a.val • χ)]
    let N := Function.extend κ (fun a => stackFiniteLocallyFree_pullback inc (B a))
      (fun _ => stackFiniteLocallyFree_zero _)
    let n := Function.extend κ d (fun _ => 0)
    (∀ x t, (R.pullback x).rank t = (l.map d).sum) ∧
    localizedEquivariantChernCap Q R (l.map d).sum =
      localizedEquivariantChowCap Q (l.map (fun a => characterWeightEulerFactor Q
        (V a) (d a) (a.val • χ))).prod ∧
    0 ∉ l.map κ ∧ (∀ i x t, ((N i).pullback x).rank t = n i) ∧ (∀ i ∉ l.map κ, n i = 0) ∧
    ∀ L : List Idx, L.Nodup → l.map κ ⊆ L → (L.map n).sum = (l.map d).sum ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (N i)), wt].carrier ≅
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q f) R).carrier) := by
  classical
  intro κ wt V R N n
  have top := bigJFixed_twisted_sum Q l V d
    (fun a => stackFiniteLocallyFree_pullback_rank π _ _ (hr a)) (fun a => a.val • χ)
  obtain ⟨h0,hrank,hout,_⟩ := bigJFixed_central_padding hw χ hχ X q
    (fun a => stackFiniteLocallyFree_pullback inc (B a)) d
    (fun a => stackFiniteLocallyFree_pullback_rank inc _ _ (hr a)) l hl hall
  refine ⟨top.1,top.2,h0,hrank,hout,fun L hL hs => ?_⟩
  obtain ⟨hinj,_,hwt⟩ := bigJFixed_central_character hw χ hχ
  change Function.Injective κ at hinj
  change ∀ a, wt (κ a) = a.val • χ at hwt
  constructor
  · have hsum : (L.map n).sum = ((l.map κ).map n).sum := by
      rw [← List.sum_toFinset _ hL, ← List.sum_toFinset _ (hl.map hinj)]
      exact (Finset.sum_subset (fun _ h => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp h)))
        (fun i _ hi => hout i (fun h => hi (List.mem_toFinset.mpr h)))).symm
    rw [hsum, List.map_map]
    simp only [Function.comp_def, n, hinj.extend_apply]
  let J := fun i => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q (N i))
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (wt i)))
  have hz (i : Idx) (hi : i ∉ l.map κ) : IsZero (J i).carrier := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply stackFiniteLocallyFree_id_eq_zero_of_rank_zero
    apply stackFiniteLocallyFree_tensor_rank_one
    · exact stackFiniteLocallyFree_pullback_rank q _ _ (fun x t => (hrank i x t).trans (hout i hi))
    · exact stackFiniteLocallyFree_pullback_rank _ _ 1 (fun y s => torusCharacterLine_rank (wt i) y s)
  have iso := (bigJFixed_padded_fold J _ _ (hl.map hinj) hL hs hz).some
  refine ⟨iso ≪≫ ?_⟩
  simp only [List.map_map, Function.comp_def, J, N, hinj.extend_apply, hwt]
  exact (bigJFixed_normal_sum_pullback X Q f q π inc cell l B (fun a => a.val • χ)).some
end HodgeAtoms
