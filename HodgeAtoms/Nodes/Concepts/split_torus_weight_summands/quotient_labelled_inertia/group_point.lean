module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The group point extracted from an object of the total category of `T ×_S X` is compatible
with every arrow: the point at the source is the restriction of the point at the target along
the base arrow of the image of the arrow in the total category of `F`. -/
@[blueprint "slice_extension_action_group_point_total"]
theorem sliceExtensionActionGroupPoint_total {S : Scheme.{u}} (T : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {a b : (groupSchemeActionProduct T.X
      (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.CoGrothendieck}
    (f : a ⟶ b) :
    sliceExtensionActionGroupPoint hG hS a.base a.fiber =
      (yonedaGrp.obj T).map
        ((sliceExtensionTotalComparison F).map
          ((Pseudofunctor.CoGrothendieck.map
            (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F hG hS))).map f)).base.op
        (sliceExtensionActionGroupPoint hG hS b.base b.fiber) := by
  have h₁ := sliceExtensionActionGroupPoint_comp hG hS a.base f.fiber
  have h₂ := sliceExtensionActionGroupPoint_pull hG hS f.base b.fiber
  have hnat := (sliceExtensionTotalComparisonProjection F).hom.naturality
    ((Pseudofunctor.CoGrothendieck.map
      (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F hG hS))).map f)
  have hc : ∀ {U V W : (Over S)ᵒᵖ} (u : U ⟶ V) (v : V ⟶ W) (x : (yonedaGrp.obj T).obj U),
      (yonedaGrp.obj T).map v ((yonedaGrp.obj T).map u x) = (yonedaGrp.obj T).map (u ≫ v) x :=
    fun u v x => by rw [Functor.map_comp]; rfl
  rw [← h₁, ← h₂]
  refine (hc _ _ _).trans (congrArg (fun k => (yonedaGrp.obj T).map k
    (sliceExtensionActionGroupPoint hG hS b.base b.fiber)) ?_)
  refine congrArg Quiver.Hom.op ?_
  apply Over.OverMorphism.ext
  have hfib : f.fiber.snd.1.base.left = eqToHom a.fiber.snd.2 := by
    have := f.fiber.snd.2
    have h := IsHomLift.fac' (totalProj F) (𝟙 a.base) f.fiber.snd.1
    change f.fiber.snd.1.base.left = _ ≫ 𝟙 _ ≫ _ at h
    rw [Category.id_comp, eqToHom_trans] at h
    exact h
  change f.fiber.snd.1.base.left ≫ (f.base ≫ eqToHom b.fiber.snd.2.symm) = _
  refine (congrArg (· ≫ (f.base ≫ eqToHom b.fiber.snd.2.symm)) hfib).trans ?_
  have hbase : ((sliceExtensionTotalComparison F).map
        ((Pseudofunctor.CoGrothendieck.map
          (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F hG hS))).map f)).base.left
        ≫ eqToHom b.fiber.snd.2 = eqToHom a.fiber.snd.2 ≫ f.base := hnat
  refine Eq.trans ?_ (show (eqToHom a.fiber.snd.2 ≫ f.base) ≫ eqToHom b.fiber.snd.2.symm = _ by
    rw [← hbase, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  exact (Category.assoc _ _ _).symm

end HodgeAtoms.Stack
