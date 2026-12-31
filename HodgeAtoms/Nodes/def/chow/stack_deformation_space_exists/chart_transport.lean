module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.fibre_product_chart
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.rigid_affine_comparison_descent
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The composite of a chart `j` of a stack `Y` over `h_P` with maps to schemes is given by the
composite of the morphisms of schemes. -/
private theorem vcomp_vcomp_eq_of_isTwoCartesian {S V P A : Scheme.{u}} {Y : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom (schemeStack S) Y} {π : S ⟶ V}
    {y : StackInGroupoids.Hom Y (schemeStack P)} {d : V ⟶ P}
    (h : IsTwoCartesian j (schemeStackMap π) y (schemeStackMap d)) (z : P ⟶ A) :
    j.vcomp (y.vcomp (schemeStackMap z)) = schemeStackMap (π ≫ d ≫ z) := by
  obtain ⟨e⟩ := h.twoCell
  have h1 : j.vcomp y = (schemeStackMap π).vcomp (schemeStackMap d) := hom_schemeStack_eq_of_iso e
  have h2 : (j.vcomp y).vcomp (schemeStackMap z) = schemeStackMap ((π ≫ d) ≫ z) :=
    (congrArg (fun m : StackInGroupoids.Hom (schemeStack S) (schemeStack P) =>
      m.vcomp (schemeStackMap z)) (h1.trans (schemeStackMap_comp_eq π d).symm)).trans
      (schemeStackMap_comp_eq (π ≫ d) z).symm
  exact (vcomp_assoc_schemeStack j y (schemeStackMap z)).trans
    (h2.trans (congrArg schemeStackMap (Category.assoc π d z)))

/-- Let `ν : D ⟶ L` be a morphism of stacks whose base change along `τ : h_P ⟶ L` is the scheme `S`,
let `τ' : h_{P'} ⟶ L` be another morphism and `S'` a scheme over `P'`. Suppose that over an étale
cover `V` of `P'`, which maps to `P` compatibly with `τ` and `τ'`, there is an isomorphism `k` of the
base changes of `S'` and `S`, and that `k` is the only morphism over `V` after any flat base change.
Then `S'` is the base change of `ν` along `τ'`. -/
theorem exists_chart_of_rigid_comparison {D L : StackInGroupoids.{u}} {S P S' P' V : Scheme.{u}}
    {ν : StackInGroupoids.Hom D L} {τ : StackInGroupoids.Hom (schemeStack P) L} {q : S ⟶ P}
    {a : StackInGroupoids.Hom (schemeStack S) D} (ha : IsTwoCartesian a (schemeStackMap q) ν τ)
    (τ' : StackInGroupoids.Hom (schemeStack P') L) (q' : S' ⟶ P') (d : V ⟶ P) (d' : V ⟶ P')
    (β : @Iso ((schemeStack V).toSchPseudofunctor ⟶ L.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap d).vcomp τ)
      ((schemeStackMap d').vcomp τ'))
    (het : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap d'))
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) (schemeStackMap d'))
    (k : pullback q' d' ≅ pullback q d) (hk : k.hom ≫ pullback.snd q d = pullback.snd q' d')
    (hrigid : ∀ {E : Type u} [CommRing E] (r : Spec (CommRingCat.of E) ⟶ pullback q' d')
      (g : Spec (CommRingCat.of E) ⟶ pullback q d), AlgebraicGeometry.Flat r →
        g ≫ pullback.snd q d = r ≫ pullback.snd q' d' → g = r ≫ k.hom) :
    ∃ a' : StackInGroupoids.Hom (schemeStack S') D,
      IsTwoCartesian a' (schemeStackMap q') ν τ' := by
  have hq : IsTwoCartesian ((schemeStackMap (pullback.fst q d)).vcomp a)
      (schemeStackMap (pullback.snd q d)) ν ((schemeStackMap d).vcomp τ) :=
    isTwoCartesian_paste_left ha
      (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback q d)) rfl rfl
  obtain ⟨j, hj⟩ := exists_twoFibreProduct_chart hq τ' (schemeStackMap d') β
  let z : P' ⟶ 𝔸(PUnit.{u + 1}; P') := AffineSpace.homOfVector (𝟙 P') fun _ => 0
  let Zs : StackOver P' := ⟨schemeStack P', schemeStackMap (𝟙 P')⟩
  let X : StackOver P' := ⟨schemeStack S', (schemeStackMap q').vcomp Zs.toBase⟩
  let sn : StackInGroupoids.Hom (twoFibreProductStack ν τ') (schemeStack P') :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν τ'
  let Y : StackOver P' := ⟨twoFibreProductStack ν τ', sn.vcomp Zs.toBase⟩
  let x : StackOver.Hom X Zs := Over.homMk (schemeStackMap q') rfl
  let y : StackOver.Hom Y Zs := Over.homMk sn rfl
  have hi : IsTwoCartesian (schemeStackMap (pullback.fst q' d'))
      (schemeStackMap (pullback.snd q' d')) (schemeStackMap q') (schemeStackMap d') :=
    schemePullbackIsTwoCartesian (IsPullback.of_hasPullback q' d')
  obtain ⟨e, -, he⟩ := rigidComparison_descent x y ((schemeStackMap q').vcomp (schemeStackMap z))
    (sn.vcomp (schemeStackMap z)) (pullback.snd q' d') (pullback.snd q d) k (schemeStackMap d')
    het hsur (schemeStackMap (pullback.fst q' d')) j hi hj hk (pullback.snd q' d' ≫ d' ≫ z)
    (pullback.snd q d ≫ d' ≫ z) (vcomp_vcomp_eq_of_isTwoCartesian hi z)
    (vcomp_vcomp_eq_of_isTwoCartesian hj z) (by rw [← Category.assoc, hk])
    (fun r g hr hg _ => hrigid r g hr hg)
  let t' : (schemeStack P').toSchPseudofunctor ⟶ L.toSchPseudofunctor := τ'
  exact ⟨_, isTwoCartesian_of_iso_bottom (λ_ t')
    (isTwoCartesian_paste_left (stackTwoFibreProductCartesianCell_isTwoCartesian ν τ') he rfl rfl)⟩

end HodgeAtoms.Stack
