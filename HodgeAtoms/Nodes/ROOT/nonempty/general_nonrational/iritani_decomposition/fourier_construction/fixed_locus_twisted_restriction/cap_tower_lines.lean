module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_attachment
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_line
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators.{0} 1))
  (LocalizedEquivariantChow X)

/-- Use the actual central lines and extend the twisted arm lines over the
unused slots. The central caps remain nilpotent and each attachment is a unit. -/
theorem bigJFixed_cap_tower_lines
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (Base(G)))
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc)
    (Q : AffineEquivariantDMStack ℂ 1) {Z : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom (Quo[Q]).X Z) (inc : StackInGroupoids.Hom (Base(G)).X Z)
    {m n : ℕ} (u : Fin n ↪ Fin m)
    (C : Fin (m+1) → StackFiniteLocallyFreeModule Z) (hc : ∀ j x t, ((C j).pullback x).rank t = 1)
    (D : Fin n → StackFiniteLocallyFreeModule Z) (hD : ∀ j x t, ((D j).pullback x).rank t = 1)
    (b : Fin n → ULift.{0} (Fin 1) →₀ ℤ) (hb : ∀ j, b j ≠ 0) :
    let X := trivialEquivariantDMStack G hg 1
    let q := (trivialActionQuotientProjection Tgrp G desc hd).left
    let V := fun i => stackFiniteLocallyFree_pullback π (C i)
    let T := fun j => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback π (D j))
      (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp Q.stack Q.action).left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (b j)))
    let U := Function.extend u T (fun i => V i.castSucc)
    let free := (Finset.univ.map u)ᶜ
    ∀ (f : X.action.action ⟶ Q.action.action)
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
        ((equivariantQuotientMap X Q f).vcomp π))
      (units : Fin m → (EndCap[Q])ˣ),
    (∀ j, (units (u j) : EndCap[Q]) = localizedEquivariantChowCap Q
      (characterWeightEulerFactor Q (stackFiniteLocallyFree_pullback π (D j)) 1 (b j))) →
    let p := equivariantQuotientMap X Q f
    (∀ j, U (u j) = T j) ∧
    (∀ i ∉ free, (units i : EndCap[Q]) = localizedEquivariantChernCap Q (U i) 1) ∧
    (∀ i ∉ free, ∀ x t, ((U i).pullback x).rank t = 1) ∧
    (∀ i x t, ((V i).pullback x).rank t = 1) ∧
    (∀ i, IsNilpotent (localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback p (V i)) 1)) ∧
    ∃ a : Fin m → (EndCap[X])ˣ, ∀ i ∉ free,
      (a i : EndCap[X]) = localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback p (U i)) 1 := by
  classical
  intro X q V T U free f sq units he p
  have hu (j) : U (u j) = T j := u.injective.extend_apply _ _ _
  have hit (i) (hi : i ∉ free) : ∃ j, u j = i := by
    simpa [free] using hi
  have ht (j) := bigJFixed_cap_twist Q _ (stackFiniteLocallyFree_pullback_rank π _ 1 (hD j)) (b j)
  have hv (i) := stackFiniteLocallyFree_pullback_rank π _ 1 (hc i)
  refine ⟨hu, ?_, ?_, hv, fun i => ?_, ?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := hit i hi
    rw [hu]
    exact (he j).trans (ht j).2.symm
  · intro i hi
    obtain ⟨j,rfl⟩ := hit i hi
    rw [hu]
    exact (ht j).1
  · exact (bigJFixed_centre_line G hg hd π inc p sq (C i) (hc i) (V i) (hv i) (Iso.refl _)).2.2
  · let a := fun j => (bigJFixed_cap_attachment G hg hd Q π inc (D j) (hD j) (b j) (hb j) f sq).unit
    refine ⟨Function.extend u a (fun _ => 1), fun i hi => ?_⟩
    obtain ⟨j,rfl⟩ := hit i hi
    rw [hu, u.injective.extend_apply]
    rfl

end HodgeAtoms
