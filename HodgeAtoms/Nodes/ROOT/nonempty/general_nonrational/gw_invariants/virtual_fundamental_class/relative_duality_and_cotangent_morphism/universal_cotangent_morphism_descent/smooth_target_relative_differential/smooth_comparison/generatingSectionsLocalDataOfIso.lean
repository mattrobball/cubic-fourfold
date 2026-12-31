module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

/-- A finite free generating family with invertible presentation gives finite locally free
local generator data, via the free local data transported along the presentation isomorphism. -/
@[blueprint "generating_sections_local_data_of_iso"]
theorem generatingSectionsLocalDataOfIso
    {C : Type w} [Category.{w} C] [HasBinaryProducts C]
    {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {N : SheafOfModules.{w} R}
    (G : N.GeneratingSections) (hIso : IsIso G.π) (hFin : Finite G.I) :
    ∃ q : N.LocalGeneratorsData.{w}, q.IsLocallyFreeData ∧ q.IsFiniteType := by
  haveI : IsIso G.π := hIso
  haveI : Finite G.I := hFin
  let qfree := (SheafOfModules.free.generatingSections (R := R) G.I).localGeneratorsData
  haveI : qfree.IsLocallyFreeData := inferInstance
  haveI : qfree.IsFiniteType := ⟨fun _ => ⟨hFin⟩⟩
  exact ⟨qfree.ofIsIso G.π, inferInstance, inferInstance⟩

end HodgeAtoms.Stack
