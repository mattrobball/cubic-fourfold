module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_zero_atlas_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chart_fppf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift.square

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The identity scheme map followed by `p` is isomorphic to `p`. -/
private def schemeStackMapIdVcompIso {S : StackInGroupoids.{0}} {P : Scheme.{0}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    (schemeStackMap (𝟙 P) ≫ p) ≅ p := by
  have hid : schemeStackMap (𝟙 P) =
      Pseudofunctor.StrongTrans.id (schemeStack P).toSchPseudofunctor :=
    HodgeAtoms.Stack.strongTrans_ofPresheaf_ext (P := yoneda.obj P) _ _
      fun _ φ => Category.comp_id φ.down.as
  rw [hid]
  exact Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p

/-- Two maps of modules on a closed subscheme `U` of `P` agree if they agree after pullback to
the preimage of `U` in every affine étale chart of every smooth base change of `p : P ⟶ S`. -/
theorem modules_hom_ext_of_smooth_base_change_charts
    {S : StackInGroupoids.{0}} {P U : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack P) S)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (i : U ⟶ P) [IsClosedImmersion i] {M N : U.Modules} (d₁ d₂ : M ⟶ N)
    (h : ∀ (R : CommRingCat.{0}) (V : Scheme.{0}) (_ : V ≅ Spec R)
      (v : StackInGroupoids.Hom (schemeStack V) S)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
      (W : Scheme.{0}) [IsAffine W]
      (x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v))
      (_ : IsRepresentableWith (HoldsViaSome @Etale) x)
      (r : W ⟶ P) (s : W ⟶ V)
      (_ : x ≫ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v) ≅ schemeStackMap r)
      (_ : x ≫ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) ≅ schemeStackMap s),
      (Scheme.Modules.pullback (pullback.snd r i)).map d₁ =
        (Scheme.Modules.pullback (pullback.snd r i)).map d₂) :
    d₁ = d₂ := by
  have hcover := relativeAmbientDifferenceZeroAtlasCover (p := p) (p' := p) (i := i) (i' := i)
    (h := 𝟙 U) a (𝟙 P) (schemeStackMapIdVcompIso p) (by simp)
  have hchart : ∀ z : U, ∃ (W : Scheme.{0}) (r : W ⟶ P), Flat (pullback.snd r i) ∧
      z ∈ Set.range (pullback.snd r i) ∧
      (Scheme.Modules.pullback (pullback.snd r i)).map d₁ =
        (Scheme.Modules.pullback (pullback.snd r i)).map d₂ := by
    intro z
    obtain ⟨R, V, eV, k, hk, v, ev, hv, W, W', hW, hW', x, x', hx, hx', r, s,
        er, es, r', er', f₀, f₁, hf₀, hf₁, hV, hj, hsquare, hz⟩ := hcover.exists_chart z
    have hfr := relativeAmbientAtlasLift_fst_eq p p v (𝟙 P) (schemeStackMapIdVcompIso p)
      x x' r s er r' er' f₀ hf₀
    rw [Category.comp_id] at hfr
    have hflat := (relativeAmbientDifferenceChartFppf (i' := i) v hv x hx r er).2.1
    refine ⟨W, r, hflat, ?_, h R V eV v hv W x hx r s er es⟩
    obtain ⟨w, hw⟩ := hz
    have hw' : (pullback.fst r' i ≫ f₀) ≫ r = pullback.snd r' i ≫ i := by
      rw [Category.assoc, hfr, pullback.condition]
    refine ⟨(pullback.lift (pullback.fst r' i ≫ f₀) (pullback.snd r' i) hw') w, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
    exact hw
  choose W r hflat hz heq using hchart
  have : ∀ z, Flat (pullback.snd (r z) i) := hflat
  exact hom_ext_of_flat_family_addCompose (fun z => pullback.snd (r z) i)
    (fun z => ⟨z, hz z⟩) d₁ d₂ heq

end HodgeAtoms.Stack
