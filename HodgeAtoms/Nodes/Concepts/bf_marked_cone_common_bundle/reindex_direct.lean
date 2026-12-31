module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

public section
open CategoryTheory

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The counit computes the direct image of a reindexing equivalence on
every test. Evaluation takes a transposed arrow to the original arrow
after the inverse-image identification. -/
theorem markedReindexDirect
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (φ : GeometricMorphism J K)
    (F : D ⥤ C) [F.IsContinuous K J]
    [(F.sheafPushforwardContinuous (Type w) K J).IsEquivalence]
    (e : φ.L ≅ F.sheafPushforwardContinuous (Type w) K J) :
    ∃ d : φ.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj F.op ≅ sheafToPresheaf K (Type w),
      ∀ M N (f : φ.L.obj M ⟶ N) V z,
        (d.hom.app N).app V ((φ.adj.homEquiv M N f).hom.app (F.op.obj V) z) =
          f.hom.app V ((e.inv.app M).hom.app V z) := by
  have : φ.L.IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have : φ.R.IsEquivalence := Functor.isEquivalence_of_iso
    (φ.L.asEquivalence.toAdjunction.rightAdjointUniq φ.adj)
  let c : φ.R ⋙ F.sheafPushforwardContinuous (Type w) K J ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft φ.R e.symm ≪≫ asIso φ.adj.counit
  refine ⟨Functor.isoWhiskerRight c (sheafToPresheaf K (Type w)), ?_⟩
  intro M N f V z
  let t := φ.adj.homEquiv M N f
  have h : (F.sheafPushforwardContinuous (Type w) K J).map t ≫ c.hom.app N =
      e.inv.app M ≫ f := by
    change _ ≫ e.inv.app (φ.R.obj N) ≫ φ.adj.counit.app N = _
    unfold t
    rw [← Category.assoc, e.inv.naturality, Category.assoc,
      ← φ.adj.homEquiv_counit (X := M) (Y := N) ((φ.adj.homEquiv M N) f), Equiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun k : (F.sheafPushforwardContinuous (Type w) K J).obj M ⟶ N => k.hom) h) V) z

end HodgeAtoms.Stack
