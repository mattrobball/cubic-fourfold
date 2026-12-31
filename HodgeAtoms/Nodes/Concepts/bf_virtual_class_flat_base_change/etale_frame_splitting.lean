module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
import StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.CrystalValuesProjective

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Let `X` be a stack in groupoids in universe `0`, let `Z` and `V` be objects of the small
étale site of `X`, and let `f : Z ⟶ V` be a morphism. Let `Y` be a sheaf of modules on the
small étale site of `X`. If the restriction of `Y` to `V` is finite free, then there are a
natural number `n`, maps `ι k` from the structure sheaf at `Z` to the restriction of `Y` to
`Z`, and maps `π k` from the restriction of `Y` to `Z` to the structure sheaf at `Z`, such
that the composite of `π k` and `ι k` summed over `k` is the identity of the restriction of
`Y` to `Z`. -/
theorem exists_etaleFrameSplitting {X : StackInGroupoids.{0}}
    {Z V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : Z ⟶ V)
    (Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hY : Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over V) (Y.over V)) :
    ∃ (n : ℕ)
      (ι : Fin n → (𝟙_ (SheafOfModules.{1}
          (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z))) ⟶
        (SheafOfModules.overFunctor.{1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z).obj Y))
      (π : Fin n → ((SheafOfModules.overFunctor.{1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z).obj Y ⟶
        𝟙_ (SheafOfModules.{1}
          (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z))))),
      ∑ k, π k ≫ ι k = 𝟙 _ := by
  let Rc := structureSheafCommRing X.toSchPseudofunctor
  let R : Sheaf ((etaleTopology X.toSchPseudofunctor).over Z) RingCat.{1} :=
    (ringCatSheaf Rc).over Z
  have hZ : Stacks.SheafOfModules.IsFiniteFree R (Y.over Z) :=
    Stacks.SheafOfModules.isFiniteFree_over_of_hom Y f hY
  rw [Stacks.SheafOfModules.isFiniteFree_iff_exists_isColimit R (Y.over Z)] at hZ
  obtain ⟨n, ι, ⟨hι⟩⟩ := hZ
  let u : SheafOfModules.{1} R := SheafOfModules.unit R
  let π : Fin n → ((SheafOfModules.overFunctor.{1}
      (ringCatSheaf Rc) Z).obj Y ⟶ u) :=
    fun k => Cofan.IsColimit.desc hι (fun j => if j = k then 𝟙 u else 0)
  refine ⟨n, ι, π, ?_⟩
  apply Cofan.IsColimit.hom_ext hι
  intro i
  simp only [cofan_mk_inj]
  rw [Preadditive.comp_sum]
  have hfac : ∀ k : Fin n, ι i ≫ π k = (if i = k then 𝟙 u else 0) := by
    intro k
    dsimp only [π]
    exact Cofan.IsColimit.fac hι (fun j => if j = k then 𝟙 u else 0) i
  have hterm : ∀ k : Fin n, ι i ≫ (π k ≫ ι k) = (if i = k then ι i else 0) := by
    intro k
    rw [← Category.assoc, hfac k]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact Category.id_comp _
    · rw [ite_eq_right hik, ite_eq_right hik]
      exact zero_comp
  have h1 : (∑ k : Fin n, ι i ≫ (π k ≫ ι k)) =
      ∑ k : Fin n, (if i = k then ι i else 0) :=
    Finset.sum_congr rfl (fun k _ => hterm k)
  have h2 : (∑ k : Fin n, (if i = k then ι i else 0)) = ι i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun h => hb h.symm)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact h1.trans (h2.trans (Category.comp_id _).symm)

end HodgeAtoms.Stack
