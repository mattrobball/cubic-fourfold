module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

section

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]


variable {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')
  (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')

local notation "Simp" φ:arg => cotangentSimplicialModuleOfSheafMap φ
local notation "Poly" φ:arg n:arg =>
  Functor.obj (presheafCotangentAugmentedStages (Sheaf.homEquiv φ)) (op (SimplexCategory.mk n))

set_option maxHeartbeats 700000 in
/-- The image of the presheaf cotangent generator under the sheafification unit
for the degree-`n` augmented polynomial stage of the underlying map of `φ`. -/
def cotangentSheafGenerator
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B) (n : ℕ) (V : C)
    (x : (((PresheafPolynomial.resolution A.obj).obj (Under.mk φ.hom)).left.obj
      (op (SimplexCategory.mk n))).right.obj (op V)) :
    ((cotangentSimplicialModuleOfSheafMap φ).obj (op (SimplexCategory.mk n))).val.obj (op V) := by
  let resolution := (PresheafPolynomial.resolution A.obj).obj (Under.mk φ.hom)
  let P := Over.mk (resolution.hom.app (op (SimplexCategory.mk n)))
  let sheafification := PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)
  let unit := sheafification.unit.app (PresheafCotangent.augmentedModule P)
  exact unit.app (op V) (PresheafCotangent.generator P (op V) x)




end

end HodgeAtoms.Stack
