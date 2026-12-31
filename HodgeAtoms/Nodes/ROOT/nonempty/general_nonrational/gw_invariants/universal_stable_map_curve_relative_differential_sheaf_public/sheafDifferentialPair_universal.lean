module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Differentials.Presheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf

/-!
On the small étale site of a Deligne–Mumford stack, apply this construction
to the structure map of the induced étale ringed-topos morphism. The compatible scheme chart identification is stated in
`HodgeAtoms.Stack.etaleDifferentialPair_chartComparison`.
-/

@[expose] public noncomputable section

open CategoryTheory
open PresheafOfModulesOfCommRing PresheafOfModulesOfCommRing.DifferentialsConstruction

universe u v w

namespace HodgeAtoms

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {S R : Sheaf J CommRingCat.{u}}


/-- Composition with the relative derivation gives the universal bijection. -/
theorem sheafDifferentialPair_universal (α : S ⟶ R)
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :
    Function.Bijective (fun g : (sheafDifferentialPair α).1 ⟶ M =>
      (sheafDifferentialPair α).2.postcomp g.val) := by
  let P := relativeDifferentials' α.hom
  let β := 𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj
  let e : ((sheafDifferentialPair α).1 ⟶ M) ≃ Derivation' M.val α.hom :=
    ((PresheafOfModules.sheafificationAdjunction β).homEquiv P M).trans
      ((isUniversal' α.hom).homEquiv _)
  have he (g : (sheafDifferentialPair α).1 ⟶ M) :
      e g = (sheafDifferentialPair α).2.postcomp g.val := by
    refine (Equiv.trans_apply _ _ _).trans ?_
    refine (Derivation.Universal.homEquiv_apply _ _).trans ?_
    refine (congrArg _ (Adjunction.homEquiv_unit _ _ _ _)).trans ?_
    rfl
  rw [← funext he]
  exact e.bijective

end HodgeAtoms
