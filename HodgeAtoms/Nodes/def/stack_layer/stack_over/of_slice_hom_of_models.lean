module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.«def».stack_layer.fiberwise_equiv_of_total_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-!
# Maps of extended stacks from a common model of the total categories
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory

universe u u₁ v₁

namespace HodgeAtoms.Stack

/-- If three sides of a square of functors commuting up to isomorphism are equivalences, so is
the fourth. -/
private theorem isEquivalence_of_square_iso {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] (m : A ⥤ B) (q : B ⥤ D) (p : A ⥤ C) (a : C ⥤ D)
    (hq : q.IsEquivalence) (hp : p.IsEquivalence) (ha : a.IsEquivalence) (i : m ⋙ q ≅ p ⋙ a) :
    m.IsEquivalence := by
  have : (m ⋙ q).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_right m q

/-- An equivalence over the base between the total category of a stack in groupoids on the slice
and a model `T`, together with one for a second stack, gives a map of the ambient extensions which
is an equivalence on every fibre. -/
theorem StackOver.exists_ofSlice_hom_of_models {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    {T : Type u₁} [Category.{v₁} T] (π : T ⥤ Over S)
    (c : F.CoGrothendieck ⥤ T) [c.IsEquivalence]
    (hc : c ⋙ π = Pseudofunctor.CoGrothendieck.forget F)
    (d : H.CoGrothendieck ⥤ T) [d.IsEquivalence]
    (hd : d ⋙ π = Pseudofunctor.CoGrothendieck.forget H) :
    ∃ e : StackOver.Hom (StackOver.ofSlice F hFG hFS) (StackOver.ofSlice H hHG hHS),
      ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence := by
  obtain ⟨α, i, -⟩ := exists_strongTrans_of_model hHG π d hd c hc
  have hα : (Pseudofunctor.CoGrothendieck.map α).IsEquivalence :=
    isEquivalence_of_square_iso _ d c (𝟭 T) inferInstance inferInstance inferInstance
      (i ≪≫ c.rightUnitor.symm)
  obtain ⟨f, j, -⟩ := StackOver.ofSlice_map_exists hFG hHG hFS hHS α
  have hf : (Pseudofunctor.CoGrothendieck.map f.left).IsEquivalence :=
    isEquivalence_of_square_iso _ _ _ _ (sliceExtensionTotalComparison_isEquivalence H)
      (sliceExtensionTotalComparison_isEquivalence F) hα j
  refine ⟨f, fun U => ?_⟩
  exact (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1
    (isFiberwiseEquiv_of_map_isEquivalence f.left hf) U.unop

end HodgeAtoms.Stack
