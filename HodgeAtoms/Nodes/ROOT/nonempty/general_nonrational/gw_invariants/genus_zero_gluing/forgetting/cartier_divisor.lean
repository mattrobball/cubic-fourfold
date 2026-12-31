module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.canonicalSection_zero_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks

public section

open CategoryTheory TauCeti.AlgebraicGeometry MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

universe u

/-- For a Deligne–Mumford stack `X`, invertible sheaves of modules `P` and `N` on its
étale site, and a monomorphism `f : P ⟶ N`, the Cartier ideal `P ⊗ N∨`, with its inclusion
into `O_X` given by `f` followed by evaluation, is the ideal sheaf of an effective Cartier
divisor on `X`. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_divisor_of_mono"]
theorem forgettingCartier_divisor_of_mono
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (P N : SheafOfModules.{u + 1, u + 1, u + 1, u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    [TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) P]
    [TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) N]
    (f : P ⟶ N) [Mono f] :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := TauCeti.SheafOfModules.ringCatSheaf R
    let bridge (M N : SheafOfModules.{u + 1, u + 1, u + 1, u + 1} S) :
        TauCeti.SheafOfModules.tensorProduct R M N ≅ M ⊗ N :=
      TauCeti.SheafOfModules.tensorProductIso R M N ≪≫
        (SheafOfModules.tensorUnderlyingIso M N).symm
    let eEvalN : N ⊗ N.dual ≅ SheafOfModules.unit S :=
      letI : IsIso ((ihom.ev N).app (SheafOfModules.unit S)) :=
        SheafOfModules.isIso_evaluation_dual_of_isInvertible.{u + 1} (R := R) N
      asIso ((ihom.ev N).app (SheafOfModules.unit S))
    let I := TauCeti.SheafOfModules.tensorProduct R P N.dual
    let u := (bridge P N.dual).hom ≫ (f ▷ N.dual) ≫ eEvalN.hom
    ∃ D : StackEffectiveCartierDivisor X hX, ∃ e : D.ideal ≅ I, D.inclusion = e.hom ≫ u := by
  dsimp only
  let R := structureSheafCommRing X.toSchPseudofunctor
  let S := TauCeti.SheafOfModules.ringCatSheaf R
  let bridge (M N : SheafOfModules.{u + 1, u + 1, u + 1, u + 1} S) :
      TauCeti.SheafOfModules.tensorProduct R M N ≅ M ⊗ N :=
    TauCeti.SheafOfModules.tensorProductIso R M N ≪≫
      (SheafOfModules.tensorUnderlyingIso M N).symm
  let eEvalN : N ⊗ N.dual ≅ SheafOfModules.unit S :=
    letI : IsIso ((ihom.ev N).app (SheafOfModules.unit S)) :=
      SheafOfModules.isIso_evaluation_dual_of_isInvertible.{u + 1} (R := R) N
    asIso ((ihom.ev N).app (SheafOfModules.unit S))
  let I := TauCeti.SheafOfModules.tensorProduct R P N.dual
  let u := (bridge P N.dual).hom ≫ (f ▷ N.dual) ≫ eEvalN.hom
  have hPb := etaleSite_hasPullbacks X.toSchPseudofunctor
  have hMono : Mono u :=
    forgettingCartier_inclusion_of_mono hX P N f
  have hInvDual := SheafOfModules.IsInvertible.dual N
  have hInvI := TauCeti.SheafOfModules.IsInvertible.tensorProduct (R := R) (M := P) (N := N.dual)
  let D₀ : StackEffectiveCartierDivisor X hX :=
    { ideal := I
      inclusion := u
      mono_inclusion := hMono
      isInvertible_ideal := hInvI }
  change ∃ D : StackEffectiveCartierDivisor X hX, ∃ e : D.ideal ≅ I, D.inclusion = e.hom ≫ u
  refine ⟨D₀, Iso.refl I, ?_⟩
  exact (Category.id_comp u).symm

end HodgeAtoms.Stack
