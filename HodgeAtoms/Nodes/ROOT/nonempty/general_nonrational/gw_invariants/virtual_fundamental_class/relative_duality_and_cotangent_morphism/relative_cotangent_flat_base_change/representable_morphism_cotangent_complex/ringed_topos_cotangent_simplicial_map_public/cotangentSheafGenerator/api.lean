module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex

public section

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

/-- The sheaf cotangent generator is the sheafification unit applied to the presheaf
cotangent generator of the degree-`n` polynomial stage. -/
theorem cotangentSheafGenerator_eq
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B) (n : ℕ) (V : C)
    (x : (((PresheafPolynomial.resolution A.obj).obj (Under.mk φ.hom)).left.obj
      (op (SimplexCategory.mk n))).right.obj (op V)) :
    cotangentSheafGenerator φ n V x =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit.app
        (PresheafCotangent.augmentedModule
          (Over.mk (((PresheafPolynomial.resolution A.obj).obj (Under.mk φ.hom)).hom.app
            (op (SimplexCategory.mk n)))))).app (op V)
        (PresheafCotangent.generator
          (Over.mk (((PresheafPolynomial.resolution A.obj).obj (Under.mk φ.hom)).hom.app
            (op (SimplexCategory.mk n)))) (op V) x) := by
  rfl

end

end HodgeAtoms.Stack
