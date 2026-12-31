module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_local_chart_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_over_isFinitePresentation

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
  [∀ X, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For a geometric morphism of sites from `(D, K)` to `(C, J)`, module inverse image takes a
sheaf of modules on `(C, J)` to one on `(D, K)` and preserves finite presentation. -/
  @[blueprint "module_inverse_image_isFinitePresentation"]
  theorem moduleInverseImage_isFinitePresentation
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (hM : SheafOfModules.IsFinitePresentation M) :
    SheafOfModules.IsFinitePresentation ((moduleInverseImage f R).obj M) := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  haveI : q.IsFinitePresentation := hq
  obtain ⟨I, Y, index, p, hY⟩ :=
    HodgeAtoms.Stack.moduleInverseImageLocalChartCover f q.X q.coversTop
  refine SheafOfModules.IsFinitePresentation.mk ⟨{
    I := I
    X := Y
    coversTop := hY
    presentation := fun i => Classical.choose
      (moduleInverseImage_over_isFinitePresentation f R M (p i) (q.presentation (index i))) }, ?_⟩
  refine { isFinite_presentation := fun i => ?_ }
  exact Classical.choose_spec
    (moduleInverseImage_over_isFinitePresentation f R M (p i) (q.presentation (index i)))

end CategoryTheory.Sheaf
