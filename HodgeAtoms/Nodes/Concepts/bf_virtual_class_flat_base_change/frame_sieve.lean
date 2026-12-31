module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
import StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.CrystalValuesProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Trivialize both terms on every arrow of a single covering sieve. -/
theorem exists_double_finiteFree {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u}} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{u}]
    [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M)
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N) (U : C) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      Stacks.SheafOfModules.IsFiniteFree ((ringCatSheaf R).over V) (M.over V) ∧
      Stacks.SheafOfModules.IsFiniteFree ((ringCatSheaf R).over V) (N.over V) := by
  obtain ⟨I, V, f, hf, hV⟩ := exists_cover_isColimitCofan_of_isFiniteLocallyFree M hM U
  obtain ⟨K, W, g, hg, hW⟩ := exists_cover_isColimitCofan_of_isFiniteLocallyFree N hN U
  refine ⟨_, J.intersection_covering hf hg, ?_⟩
  intro Z a ha
  obtain ⟨i, b, _⟩ := (Sieve.mem_ofArrows_iff V f a).mp ha.1
  obtain ⟨k, c, _⟩ := (Sieve.mem_ofArrows_iff W g a).mp ha.2
  exact ⟨Stacks.SheafOfModules.isFiniteFree_over_of_hom M b
      ((Stacks.SheafOfModules.isFiniteFree_iff_exists_isColimit _ _).mpr (hV i)),
    Stacks.SheafOfModules.isFiniteFree_over_of_hom N c
      ((Stacks.SheafOfModules.isFiniteFree_iff_exists_isColimit _ _).mpr (hW k))⟩

end HodgeAtoms.Stack
