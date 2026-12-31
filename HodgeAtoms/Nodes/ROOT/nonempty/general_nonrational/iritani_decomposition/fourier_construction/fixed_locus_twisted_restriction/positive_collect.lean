module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reweight_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_mark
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

/-- The individual line comparisons supply the entire marked part of the
positive cap identity, including its last unweighted marking. -/
theorem bigJFixed_positive_collect (F : FppfSliceStack Ground)
    (hF : IsSeparatedDMFiniteType (OnBase F)) [ConnectedSpace (StackPoints (OnBase F).X)]
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) d)
    (τ : Tgrp ⟶ Tgrp) (hτ : TauCeti.GroupScheme.IsIsogeny τ)
    (X R : AffineEquivariantDMStack ℂ 1)
    {D Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom (Quo[X]).X D)
    (πQ : StackInGroupoids.Hom (Quo[R]).X Y)
    (inc : StackInGroupoids.Hom D Y) (g : StackInGroupoids.Hom D (OnBase F).X) :
    let Z := trivialEquivariantDMStack F hF 1
    let π := (trivialActionQuotientProjection Tgrp F d hd).left
    ∀ (i : X.action.action ⟶ R.action.action) (f : X.action.action ⟶ Z.action.action)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
      ((equivariantQuotientMap X R i).vcomp πQ))
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g)
      ((equivariantQuotientMap X Z f).vcomp π)),
    ∀ {m h : ℕ} (σ : Fin h → Fin m) (free : Finset (Fin m))
    (C : Fin (m+1) → StackFiniteLocallyFreeModule Y)
    (B : Fin h → StackFiniteLocallyFreeModule Y) (χ : Fin h → Wt),
    (∀ l, σ l ∈ free → B l = C (σ l).castSucc ∧ χ l = 0) →
    (∀ l x t, ((B l).pullback x).rank t = 1) →
    (∀ x t, ((C (Fin.last m)).pullback x).rank t = 1) →
    ∀ (M : Fin (h+1) → StackFiniteLocallyFreeModule (Quo[Z]).X),
    (∀ l x t, ((M l).pullback x).rank t = 1) →
    let comp := fun l (N : StackFiniteLocallyFreeModule Y) (w : Wt) =>
      ∀ (E : StackFiniteLocallyFreeModule (OnBase F).X) (a b : Wt),
      τ ≫ ch a = ch b → Nonempty ((M l).carrier ≅ tw(Z,π,E,a).carrier) →
      b = w ∧ Nonempty ((PB g E).carrier ≅ (PB inc N).carrier)
    (∀ l : Fin h, comp l.castSucc (B l) (χ l)) →
    comp (Fin.last h) (C (Fin.last m)) 0 →
    let eu := fun E a => localizedEquivariantChowCap Z (characterWeightEulerFactor Z (PB π E) 1 a)
    ∃ L₀ : Fin (h+1) → StackFiniteLocallyFreeModule (Quo[Z]).X,
    (∀ l x t, ((L₀ l).pullback x).rank t = 1) ∧
    let pb := fun l => PB (equivariantQuotientMap X Z f) (L₀ l)
    let p := equivariantQuotientMap X R i
    (∀ l : Fin h, σ l ∈ free →
      Nonempty ((pb l.castSucc).carrier ≅ (PB p (PB πQ (C (σ l).castSucc))).carrier)) ∧
    Nonempty ((pb (Fin.last h)).carrier ≅ (PB p (PB πQ (C (Fin.last m)))).carrier) ∧
    (∀ l : Fin h, σ l ∉ free →
      Nonempty ((pb l.castSucc).carrier ≅ (PB p tw(R,πQ,B l,χ l)).carrier)) ∧
    ∀ l, ∃ E a b, τ ≫ ch a = ch b ∧ localizedEquivariantChernCap Z (M l) 1 = eu E a ∧
      localizedEquivariantChernCap Z (L₀ l) 1 = eu E b := by
  intro Z π i f sq sf m h σ free C B χ hc hB hC M hM comp cmp last eu
  have line := bigJFixed_positive_mark F hF hd τ hτ X R q πQ inc g i f sq sf
  choose L hL using fun l : Fin h => line (M l.castSucc) (hM _) (B l) (hB l) (χ l) (cmp l)
  obtain ⟨L',hl,_,hz,he⟩ := line (M (Fin.last h)) (hM _) (C (Fin.last m)) hC 0 last
  refine ⟨Fin.snoc L L',?_,?_⟩
  · intro l
    induction l using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hl
    | cast i => rw [Fin.snoc_castSucc]; exact (hL i).1
  intro pb p
  refine ⟨?_,?_,?_,?_⟩
  · intro l hfree
    dsimp only [pb]
    rw [Fin.snoc_castSucc,← (hc l hfree).1]
    exact (hL l).2.2.1 (hc l hfree).2
  · dsimp only [pb]
    rw [Fin.snoc_last]
    exact hz rfl
  · intro l _
    dsimp only [pb]
    rw [Fin.snoc_castSucc]
    exact (hL l).2.1
  · intro l
    induction l using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact he
    | cast i => rw [Fin.snoc_castSucc]; exact (hL i).2.2.2
end HodgeAtoms.Stack
