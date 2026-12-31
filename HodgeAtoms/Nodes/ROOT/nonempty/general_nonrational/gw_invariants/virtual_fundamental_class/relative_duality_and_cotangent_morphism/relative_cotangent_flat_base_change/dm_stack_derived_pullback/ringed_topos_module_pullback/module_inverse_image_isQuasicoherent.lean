module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_local_chart_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_over_isQuasicoherent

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

/-- For a geometric morphism of sites from `(D, K)` to `(C, J)`, module inverse image
takes a quasi-coherent sheaf of modules on `(C, J)` to a quasi-coherent sheaf of modules
on `(D, K)`. This is the quasi-coherent analogue of
`module_inverse_image_isFinitePresentation`, without the finiteness clause. -/
@[blueprint "module_inverse_image_isQuasicoherent"]
theorem moduleInverseImage_isQuasicoherent
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf R) M) :
    SheafOfModules.isQuasicoherent (ringCatSheaf ((ringedInverseImage f).obj R))
      ((moduleInverseImage f R).obj M) := by
  haveI : M.IsQuasicoherent := hM
  obtain ⟨q⟩ := SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := M)
  obtain ⟨I, Y, index, p, hY⟩ :=
    HodgeAtoms.Stack.moduleInverseImageLocalChartCover f q.X q.coversTop
  exact ⟨⟨{
    I := I
    X := Y
    coversTop := hY
    presentation := fun i => (moduleInverseImage_over_isQuasicoherent f R M (p i)
      (q.presentation (index i))).some }⟩⟩

end CategoryTheory.Sheaf
