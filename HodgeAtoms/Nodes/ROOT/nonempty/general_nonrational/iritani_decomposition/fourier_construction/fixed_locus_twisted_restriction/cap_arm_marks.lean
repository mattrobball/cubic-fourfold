module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_twist
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack
set_option quotPrecheck false


local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)
set_option cleanup.letToHave false
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "Char" => (ULift.{0} (Fin 1) →₀ ℤ)

/-- Gather the ordered arm markings into one family on the tower. Its character
twists have the prescribed caps at all markings on occupied slots. -/
theorem capArmMarks (Q : AffineEquivariantDMStack ℂ 1) {Z : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom (Quo[Q]).X Z)
    {m n h : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h → Fin m)
    (C : Fin (m+1) → StackFiniteLocallyFreeModule Z)
    (hc : ∀ i x t, ((C i).pullback x).rank t = 1) :
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let count := fun j => (slots (u j)).card
    let free := (Finset.univ.map u)ᶜ
    let twist := fun B b => stackFiniteLocallyFree_tensor (PB π B)
      (PB (stackActionQuotientForget Tgrp Q.stack Q.action).left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm b))
    ∀ (D : ∀ j, Fin (count j) → StackFiniteLocallyFreeModule Z)
      (b : ∀ j, Fin (count j) → Char)
      (_ : ∀ j i x t, ((D j i).pullback x).rank t = 1)
      (mark : Fin h → EndCap[Q]),
    (∀ j i, mark (ord (u j) i) = localizedEquivariantChowCap Q
      (characterWeightEulerFactor Q (PB π (D j i)) 1 (b j i))) →
    ∃ (B : Fin h → StackFiniteLocallyFreeModule Z) (χ : Fin h → Char),
      (∀ j i, B (ord (u j) i) = D j i ∧ χ (ord (u j) i) = b j i) ∧
      (∀ i, σ i ∈ free → B i = C (σ i).castSucc ∧ χ i = 0) ∧
      (∀ i x t, ((B i).pullback x).rank t = 1) ∧
      (∀ i x t, ((twist (B i) (χ i)).pullback x).rank t = 1) ∧
      (∀ i, σ i ∉ free → mark i = localizedEquivariantChernCap Q (twist (B i) (χ i)) 1) := by
  intro slots ord count free twist D b hd mark hm
  let I := Σ j, Fin (count j)
  let e : I → Fin h := fun a => ord (u a.1) a.2
  have law (j i) : σ (ord (u j) i) = u j :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (slots (u j)) rfl i)).2
  have inj : Function.Injective e := by
    rintro ⟨j,i⟩ ⟨k,l⟩ eq
    have jk := u.injective (((law j i).symm.trans (congrArg σ eq)).trans (law k l))
    subst k
    exact congrArg (Sigma.mk j) ((ord (u j)).injective eq)
  let B := Function.extend e (fun a => D a.1 a.2) (fun i => C (σ i).castSucc)
  let χ := Function.extend e (fun a => b a.1 a.2) (fun _ => 0)
  have arm (j i) : B (ord (u j) i) = D j i ∧ χ (ord (u j) i) = b j i :=
    ⟨inj.extend_apply _ _ ⟨j,i⟩, inj.extend_apply _ _ ⟨j,i⟩⟩
  have cen (i) (hi : σ i ∈ free) : B i = C (σ i).castSucc ∧ χ i = 0 := by
    have miss : ¬ ∃ a, e a = i := by
      rintro ⟨⟨j,l⟩,rfl⟩
      exact (Finset.mem_compl.mp hi) (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,(law j l).symm⟩)
    exact ⟨Function.extend_apply' _ _ _ miss, Function.extend_apply' _ _ _ miss⟩
  have hit (i) (hi : σ i ∉ free) : ∃ j l, ord (u j) l = i := by
    obtain ⟨j,hj⟩ : ∃ j, u j = σ i := by simpa [free] using hi
    refine ⟨j, show i ∈ Set.range (ord (u j)) from ?_⟩
    rw [show Set.range (ord (u j)) = ↑(slots (u j)) from Finset.range_orderEmbOfFin _ rfl]
    simp [slots, hj]
  have rank (i x t) : ((B i).pullback x).rank t = 1 := by
    by_cases hi : σ i ∈ free
    · rw [(cen i hi).1]; exact hc _ _ _
    obtain ⟨j,l,rfl⟩ := hit i hi
    rw [(arm j l).1]
    exact hd _ _ _ _
  have key (i) := bigJFixed_cap_twist Q _ (stackFiniteLocallyFree_pullback_rank π _ 1 (rank i)) (χ i)
  refine ⟨B, χ, arm, cen, rank, fun i => (key i).1, ?_⟩
  intro i hi
  refine Eq.trans ?_ (key i).2.symm
  obtain ⟨j,l,rfl⟩ := hit i hi
  rw [(arm j l).1, (arm j l).2]
  exact hm j l

end HodgeAtoms.BigJAssembly
