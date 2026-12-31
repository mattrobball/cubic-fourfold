module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_free_over_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_over_transport_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- A local free rank-one frame pulls back over any target chart mapping to its inverse image. -/
@[blueprint "module_inverse_image_local_chart_iso"]
theorem moduleInverseImageLocalChartIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (t : TauCeti.SheafOfModules.LocalTrivializations M)
    {I : Type w} (Y : I → D) (index : I → t.I)
    (p : ∀ i, (f.L.obj ((presheafToSheaf J (Type w)).obj
      (yoneda.obj (t.X (index i))))).obj.obj (op (Y i))) :
    ∀ i, Nonempty
      (_root_.SheafOfModules.free
        (R := (ringCatSheaf ((CategoryTheory.Sheaf.ringedInverseImage f).obj R)).over (Y i))
          PUnit ≅ ((CategoryTheory.Sheaf.moduleInverseImage f R).obj M).over (Y i)) := by
  intro i
  have e_unit : _root_.SheafOfModules.unit ((ringCatSheaf R).over (t.X (index i))) ≅
      M.over (t.X (index i)) :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm.trans (t.iso (index i))
  have h1 := Classical.choice (moduleInverseImageFreeOverIso f R (Y i))
  have h2 := Classical.choice (moduleInverseImageOverTransportIso f R (p i) e_unit)
  have hfreeY : _root_.SheafOfModules.free
      (R := (ringCatSheaf ((CategoryTheory.Sheaf.ringedInverseImage f).obj R)).over (Y i)) PUnit ≅
      _root_.SheafOfModules.unit ((ringCatSheaf ((CategoryTheory.Sheaf.ringedInverseImage f).obj R)).over (Y i)) :=
    TauCeti.SheafOfModules.freePUnitIsoUnit _
  exact ⟨hfreeY.trans (h1.trans h2)⟩

end HodgeAtoms.Stack
