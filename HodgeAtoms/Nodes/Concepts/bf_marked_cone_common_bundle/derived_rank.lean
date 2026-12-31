module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.derived_extension
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.kernel_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.extension_rank
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankExtension

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

theorem rankData_of_twoTermDerivedExtension {B : Type u} [Category.{u} B]
    {J : GrothendieckTopology B} {R : Sheaf J CommRingCat.{u}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ V : B, HasSheafify (J.over V) AddCommGrpCat.{u}]
    [∀ V : B, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (C D : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    [C.IsStrictlyGE 0] [C.IsStrictlyLE 1] [D.IsStrictlyGE 0] [D.IsStrictlyLE 1]
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D)
    (hC : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (C.X 0))
    {a c : ℕ}
    (hc : ∃ q : (C.X 1).LocalGeneratorsData.{u}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin c))
    (hd : ∃ q : (D.X 1).LocalGeneratorsData.{u}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin c))
    (ha : ∃ q : (D.X 0).LocalGeneratorsData.{u}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin a)) :
    ∃ q : (C.X 0).LocalGeneratorsData.{u}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin a) := by
  obtain ⟨W, p, q, i, j, hi, hj, hp, hq, -⟩ := twoTermDerivedExtension C D e
  obtain ⟨t, ht, rt⟩ := ha
  obtain ⟨s, hs, rs⟩ := hc
  obtain ⟨u, hu, ru⟩ := hd
  obtain ⟨w, hw, rw⟩ := exists_frames_of_cover_isColimitCofan_unit W (n := a + c)
    (Stacks.SheafOfModules.exists_cover_isColimitCofan_of_shortExact hp
      (exists_cover_isColimitCofan_unit_of_frames (D.X 0) t ht rt)
      (exists_cover_isColimitCofan_unit_of_frames (C.X 1) s hs rs))
  exact rankData_of_shortExact_kernel (R := R) (ShortComplex.mk j q hj) hq hC
    (a := a) (c := c) w hw rw u hu ru

end HodgeAtoms.Stack
