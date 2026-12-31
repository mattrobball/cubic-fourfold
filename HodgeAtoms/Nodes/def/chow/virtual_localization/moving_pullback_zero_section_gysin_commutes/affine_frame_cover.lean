module

public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.sigma_basis
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.free_frame
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A constant rank finite locally free sheaf on a compact scheme has
a free basis after an affine surjective étale cover. -/
theorem affineFrameCover {X : Scheme.{0}} [CompactSpace X] (E : FiniteLocallyFreeSheaf X)
    {r : ℕ} (hr : ∀ x, E.rank x = r) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X), IsAffine Y ∧ Etale g ∧ Surjective g ∧
      Nonempty (Module.Basis (Fin r) Γ(Y, ⊤) Γ((Scheme.Modules.pullback g).obj E.obj, ⊤)) := by
  classical
  have loc (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      Nonempty (Module.Basis (Fin r) Γ(U.toScheme, ⊤)
        Γ((Scheme.Modules.pullback U.ι).obj E.obj, ⊤)) := by
    obtain ⟨V, hx, σ, hσ, hfin⟩ := E.exists_generatingSections x
    obtain ⟨U, hU, hu, huv⟩ := exists_isAffineOpen_mem_and_subset hx
    refine ⟨U, hU, hu, ?_⟩
    let L := (Scheme.Modules.pullback U.ι).obj E.obj
    have ht : U.ι ⁻¹ᵁ V = ⊤ := eq_top_iff.mpr fun t _ => huv t.property
    have gen : ∃ τ : (L.over ⊤).GeneratingSections, IsIso τ.π ∧ Finite τ.I ∧ Nat.card τ.I = r := by
      rw [← ht]
      let τ := σ.mapIso (Scheme.Modules.pullbackOver U.ι V) (Scheme.Modules.pullbackOverUnitIso U.ι V)
        (Scheme.Modules.pullbackOverObjIso U.ι V E.obj)
      refine ⟨τ, SheafOfModules.GeneratingSections.isIso_mapIso_π _ _ _ _, ?_⟩
      unfold τ
      rw [SheafOfModules.GeneratingSections.mapIso_I]
      exact ⟨hfin, (E.rank_apply_eq_natCard hx σ).symm.trans (hr x)⟩
    obtain ⟨τ, hτ, fin, card⟩ := gen
    let _ := Fintype.ofFinite τ.I
    let w : τ.I → Γ(L, ⊤) := fun i => (τ.s i).eval (op (Over.mk (𝟙 ⊤)))
    have hw : Function.Bijective (Fintype.linearCombination Γ(U.toScheme, ⊤) w) :=
      TauCeti.SheafOfModules.bijective_linearCombination_of_isIso
        (R := U.toScheme.sheaf.over ⊤) (M := L.over ⊤) τ.s (hs := hτ) (op (Over.mk (𝟙 ⊤)))
    rw [Nat.card_eq_fintype_card] at card
    exact ⟨(Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ hw).symm).reindex
      (Fintype.equivFinOfCardEq card)⟩
  choose U hU hu hb using loc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i => (U i : Set X))
    (fun i => (U i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hu x⟩)
  let Y : s → Scheme.{0} := fun i => (U i.val).toScheme
  let j : ∀ i, Y i ⟶ X := fun i => (U i.val).ι
  have : ∀ i, IsAffine (Y i) := fun i => hU i.val
  have : ∀ i, IsOpenImmersion (j i) := fun i => inferInstanceAs (IsOpenImmersion (U i.val).ι)
  refine ⟨∐ Y, Sigma.desc j, inferInstance, Stacks.AlgebraicGeometry.etale_sigmaDesc j
    (fun i => inferInstance), ?_, sigmaFrameBasis Y j E.obj (fun i => (hb i.val).some)⟩
  constructor
  intro x
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  let k : s := ⟨i, hi⟩
  let y : Y k := ⟨x, hx⟩
  exact ⟨Sigma.ι Y k y, (Scheme.Hom.comp_apply _ _ _).symm.trans
    (congrArg (fun f : Y k ⟶ X => f y) (Sigma.ι_comp_desc j k))⟩
end HodgeAtoms.Stack
