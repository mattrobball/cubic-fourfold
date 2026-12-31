module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Differentials.Presheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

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

/-- The relative differential sheaf and derivation of a morphism of sheaves of
commutative rings on a site. The sheaf and derivation come from sheafifying
the sectionwise Kähler differentials and composing with the unit. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf"]
def sheafDifferentialPair (α : S ⟶ R) :
    Σ M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R),
      Derivation' M.val α.hom :=
  let P := relativeDifferentials' α.hom
  let β := 𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj
  ⟨(PresheafOfModules.sheafification β).obj P,
    (derivation' α.hom).postcomp ((PresheafOfModules.sheafificationAdjunction β).unit.app P)⟩


end HodgeAtoms
