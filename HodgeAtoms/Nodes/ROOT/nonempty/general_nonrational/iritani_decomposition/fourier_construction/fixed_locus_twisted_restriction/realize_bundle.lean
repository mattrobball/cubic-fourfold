module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.scheme_maps_module.api
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_hyperplane_preimage_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A vector bundle on an integral scheme presenting a stack by an equivalence
is realized by a cartesian bundle of the same constant rank. -/
theorem bigJFixed_realize_bundle {S : Scheme.{0}} {Z : StackOver S}
    {D : Scheme.{0}} [IsIntegral D] (p : D ⟶ S)
    (w : StackOver.Hom ⟨schemeStack D, schemeStackMap p⟩ Z)
    (hw : w.left.IsFiberwiseEquiv) (V : FiniteLocallyFreeSheaf D) :
    ∃ C : StackFiniteLocallyFreeModule Z.X,
      Nonempty (((stackFiniteLocallyFree_pullback w.left C).pullback
        ⟨D, ⟨⟨𝟙 D⟩⟩⟩).obj ≅ V.obj) ∧
      ∀ x, ∀ t : x.base, (C.pullback x).rank t = V.rank (genericPoint D) := by
  obtain ⟨v, _, _, ⟨e⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv w hw
  let P := Pseudofunctor.CoGrothendieck.map v.left
  let c (x : Z.X.toSchPseudofunctor.CoGrothendieck) : x.base ⟶ D := (P.obj x).fiber.down.as
  have hc : ∀ {x y : Z.X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      f.base ≫ c y = c x := fun {x y} f =>
    (hom_eq (yoneda.obj D) (P.map f).fiber).symm
  refine ⟨stackFiniteLocallyFree_ofSchemeMaps V c hc, ?_, ?_⟩
  · let y : (schemeStack D).toSchPseudofunctor.CoGrothendieck := ⟨D, ⟨⟨𝟙 D⟩⟩⟩
    have hy : c ((Pseudofunctor.CoGrothendieck.map w.left).obj y) = 𝟙 D :=
      hom_eq (yoneda.obj D) ((e.hom.as.app ⟨op D⟩).toNatTrans.app y.fiber)
    rw [stackFiniteLocallyFree_pullback_pullback, stackFiniteLocallyFree_ofSchemeMaps_pullback_eq,
      hy, FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact ⟨(Scheme.Modules.pullbackId D).app V.obj⟩
  · intro x t
    rw [stackFiniteLocallyFree_ofSchemeMaps_rank, FiniteLocallyFreeSheaf.rank_pullback_apply]
    exact V.rank.isLocallyConstant.apply_eq_of_preconnectedSpace _ _

end HodgeAtoms
