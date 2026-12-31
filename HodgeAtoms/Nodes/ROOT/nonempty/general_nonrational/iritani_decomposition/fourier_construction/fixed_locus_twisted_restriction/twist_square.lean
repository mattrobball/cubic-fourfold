module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_twist_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_line_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_sum_dual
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

/-- Reading a lifted weight on the ordinary index and lifting again preserves it. -/
theorem bigJFixed_up_down (b : Wt) : up[dn[b]] = b := by
  apply Finsupp.ext
  rintro ⟨i⟩
  change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding i) = _
  rw [Finsupp.embDomain_apply_self]
  change Finsupp.embDomain _ _ (Equiv.ulift.toEmbedding (ULift.up i)) = _
  rw [Finsupp.embDomain_apply_self]

/-- Equal ordinary lines and equal characters give isomorphic twists on the common quotient. -/
theorem bigJFixed_twist_square (X Q Z : AffineEquivariantDMStack ℂ 1)
    {D Y W : StackInGroupoids.{0}} (q : StackInGroupoids.Hom (Quo[X]).X D)
    (πQ : StackInGroupoids.Hom (Quo[Q]).X Y) (π : StackInGroupoids.Hom (Quo[Z]).X W)
    (inc : StackInGroupoids.Hom D Y) (g : StackInGroupoids.Hom D W)
    (i : X.action.action ⟶ Q.action.action) (f : X.action.action ⟶ Z.action.action)
    (sq : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
      ((equivariantQuotientMap X Q i).vcomp πQ))
    (sf : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g)
      ((equivariantQuotientMap X Z f).vcomp π))
    (B : StackFiniteLocallyFreeModule Y) (E : StackFiniteLocallyFreeModule W)
    (hB : ∀ x t, (B.pullback x).rank t = 1) (hE : ∀ x t, (E.pullback x).rank t = 1)
    (χ : Wt) (w : (PB g E).carrier ≅ (PB inc B).carrier) :
    Nonempty ((PB (equivariantQuotientMap X Z f) tw(Z,π,E,χ)).carrier ≅
      (PB (equivariantQuotientMap X Q i) tw(Q,πQ,B,χ)).carrier) := by
  obtain ⟨u⟩ := (bigJFixed_arm_twist_pull X Z q π g f sf E hE χ dn[χ] (bigJFixed_up_down χ)).2
  obtain ⟨v⟩ := (bigJFixed_arm_twist_pull X Q q πQ inc i sq B hB χ dn[χ] (bigJFixed_up_down χ)).2
  refine ⟨u ≪≫ ?_ ≪≫ v.symm⟩
  exact (stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso
    ⟨stackFiniteLocallyFree_pullbackCarrierIso q (A := PB g E) (B := PB inc B) w⟩ ⟨Iso.refl _⟩).some
end HodgeAtoms.Stack
