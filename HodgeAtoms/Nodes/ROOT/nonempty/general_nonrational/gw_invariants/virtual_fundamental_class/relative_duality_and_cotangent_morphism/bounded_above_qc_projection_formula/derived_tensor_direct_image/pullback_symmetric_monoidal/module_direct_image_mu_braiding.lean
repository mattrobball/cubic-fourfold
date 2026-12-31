module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.module_tensor_pairing_braiding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import Mathlib.Algebra.Category.Grp.FilteredColimits

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For the geometric direct image on underlying sheaves of types, the lax monoidal tensor
comparison intertwines the module tensor pairing followed by the underlying module braiding
with the pushforward braiding, the swapped comparison, and the swapped module tensor pairing. -/
@[blueprint "module_direct_image_mu_braiding"]
theorem moduleDirectImageMuBraiding
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (φ : RingedToposMorphism R S)
    (A B : SheafOfModules.{w} (ringCatSheaf S)) :
    let under := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    letI : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
      φ.geometric.adj.rightAdjoint_preservesLimits
    letI : CategoryTheory.Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
    letI : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
    Functor.LaxMonoidal.μ φ.geometric.R (under.obj A) (under.obj B) ≫
      φ.geometric.R.map (moduleTensorBilinearSheafMap S A B ≫
        under.map (β_ A B).hom) =
    (β_ (φ.geometric.R.obj (under.obj A))
        (φ.geometric.R.obj (under.obj B))).hom ≫
      Functor.LaxMonoidal.μ φ.geometric.R (under.obj B) (under.obj A) ≫
        φ.geometric.R.map (moduleTensorBilinearSheafMap S B A) := by
  dsimp only
  set under := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w}) with hunder
  set ρ := φ.geometric.R with hρ
  set_option linter.style.haveILetI false in
  letI : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0} ρ :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  set_option linter.style.haveILetI false in
  letI : CategoryTheory.Limits.PreservesFiniteProducts ρ := inferInstance
  set_option linter.style.haveILetI false in
  letI : ρ.Monoidal := Functor.Monoidal.ofChosenFiniteProducts ρ
  set_option linter.style.haveILetI false in
  letI : ρ.Braided := Functor.Braided.ofChosenFiniteProducts ρ
  -- The sectionwise pairing intertwines the module braiding.
  have h1 : moduleTensorBilinearSheafMap S A B ≫ under.map (β_ A B).hom =
      (β_ (under.obj A) (under.obj B)).hom ≫
        moduleTensorBilinearSheafMap S B A :=
    moduleTensorPairingBraiding S A B
  -- The pushforward on underlying sheaves of types is braided.
  have h2 : Functor.LaxMonoidal.μ ρ (under.obj A) (under.obj B) ≫
        ρ.map (β_ (under.obj A) (under.obj B)).hom =
      (β_ (ρ.obj (under.obj A)) (ρ.obj (under.obj B))).hom ≫
        Functor.LaxMonoidal.μ ρ (under.obj B) (under.obj A) :=
    (inferInstance : ρ.Braided).braided _ _
  rw [h1, Functor.map_comp, ← Category.assoc, h2, Category.assoc]

end CategoryTheory.Sheaf
