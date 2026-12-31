module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reweight_line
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

/-- Reweight a single ambient marking and compare its pullback to both the
specified twisted line and, when its weight vanishes, the ordinary pullback. -/
theorem bigJFixed_positive_mark (F : FppfSliceStack Ground)
    (hF : IsSeparatedDMFiniteType (OnBase F)) [ConnectedSpace (StackPoints (OnBase F).X)]
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) d)
    (τ : Tgrp ⟶ Tgrp) (hτ : TauCeti.GroupScheme.IsIsogeny τ)
    (X Q : AffineEquivariantDMStack ℂ 1)
    {D Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom (Quo[X]).X D)
    (πQ : StackInGroupoids.Hom (Quo[Q]).X Y)
    (inc : StackInGroupoids.Hom D Y) (g : StackInGroupoids.Hom D (OnBase F).X) :
    let Z := trivialEquivariantDMStack F hF 1
    let π := (trivialActionQuotientProjection Tgrp F d hd).left
    ∀ (i : X.action.action ⟶ Q.action.action) (f : X.action.action ⟶ Z.action.action)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
      ((equivariantQuotientMap X Q i).vcomp πQ))
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g)
      ((equivariantQuotientMap X Z f).vcomp π)),
    ∀ (M : StackFiniteLocallyFreeModule (Quo[Z]).X) (_ : ∀ x t, (M.pullback x).rank t = 1)
      (B : StackFiniteLocallyFreeModule Y) (_ : ∀ x t, (B.pullback x).rank t = 1) (χ : Wt),
    (∀ (E : StackFiniteLocallyFreeModule (OnBase F).X) (a b : Wt),
      τ ≫ ch a = ch b → Nonempty (M.carrier ≅ tw(Z,π,E,a).carrier) →
      b = χ ∧ Nonempty ((PB g E).carrier ≅ (PB inc B).carrier)) →
    let eu := fun E a => localizedEquivariantChowCap Z (characterWeightEulerFactor Z (PB π E) 1 a)
    ∃ L : StackFiniteLocallyFreeModule (Quo[Z]).X,
      (∀ x t, (L.pullback x).rank t = 1) ∧
      Nonempty ((PB (equivariantQuotientMap X Z f) L).carrier ≅
        (PB (equivariantQuotientMap X Q i) tw(Q,πQ,B,χ)).carrier) ∧
      (χ = 0 → Nonempty ((PB (equivariantQuotientMap X Z f) L).carrier ≅
        (PB (equivariantQuotientMap X Q i) (PB πQ B)).carrier)) ∧
      ∃ E a b, τ ≫ ch a = ch b ∧ localizedEquivariantChernCap Z M 1 = eu E a ∧
        localizedEquivariantChernCap Z L 1 = eu E b := by
  dsimp only
  let Z := trivialEquivariantDMStack F hF 1
  let π := (trivialActionQuotientProjection Tgrp F d hd).left
  intro i f sq sf M hM B hB χ comp
  obtain ⟨E,a,b,hE,hz,hc,dec,L,hL,hr,ho,hn⟩ := bigJFixed_reweight_line F hF hd τ hτ M hM
  obtain ⟨eχ,⟨w⟩⟩ := comp E a b hc dec
  subst χ
  refine ⟨L,hr,?_,?_,E,a,b,hc,ho,hn⟩
  · subst L
    exact bigJFixed_twist_square X Q Z q πQ π inc g i f sq sf B E hB hE b w
  subst L
  intro hb
  obtain ⟨ha,⟨v⟩⟩ := hz hb
  have he : b = a := hb.trans ha.symm
  clear hb ha
  subst b
  exact bigJFixed_cap_line_square q g inc (equivariantQuotientMap X Q i) πQ
    (equivariantQuotientMap X Z f) π sq sf B tw(Z,π,E,a) E (dec.some.symm ≪≫ v) w
end HodgeAtoms.Stack
