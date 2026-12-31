module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_proper_both
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

/-- Proper pushforward of an exterior product along a map of products that covers a proper map on
each factor, up to 2-isomorphism, is the exterior product of the pushforwards. -/
theorem trrProduct_push {K : Type} [Field K]
    {X Y V W P U : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hV : IsSeparatedDMFiniteType V) (hW : IsSeparatedDMFiniteType W)
    (hP : IsSeparatedDMFiniteType P) (hU : IsSeparatedDMFiniteType U)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (v : StackOver.Hom U V) (w : StackOver.Hom U W)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (vw : IsTwoCartesian v.left w.left V.toBase W.toBase)
    (f : StackOver.Hom V X) (g : StackOver.Hom W Y) (m : StackOver.Hom U P)
    (e₁ : (m.left ≫ x.left : U.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ v.left ≫ f.left)
    (e₂ : (m.left ≫ y.left : U.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ w.left ≫ g.left)
    (hf : IsProperMorphismDMStacks hV hX f) (hg : IsProperMorphismDMStacks hW hY g)
    (hm : IsProperMorphismDMStacks hU hP m)
    (a b : ℤ) (α : rationalChowGroup V.X a) (β : rationalChowGroup W.X b) :
    chowProperPushforward K (a+b) hU hP m hm
      ((bigJFixed_chow_product hV hW hU v w vw a b).exists.choose α β) =
    (bigJFixed_chow_product hX hY hP x y xy a b).exists.choose
      (chowProperPushforward K a hV hX f hf α)
      (chowProperPushforward K b hW hY g hg β) := by
  let Q := StackOver.twoFibreProduct x f
  have hQ : IsSeparatedDMFiniteType Q := twoFibreProduct_dmFiniteType hV hX hP f x
  let p : StackOver.Hom Q P := StackOver.twoFibreProductFst x f
  let t : StackOver.Hom Q V := StackOver.twoFibreProductSnd x f
  let z : StackOver.Hom Q Y := show Q.toOver ⟶ Y.toOver from p ≫ y
  have cp : IsTwoCartesian t.left p.left f.left x.left := isTwoCartesian_snd_fst x.left f.left
  have zt : IsTwoCartesian z.left t.left Y.toBase V.toBase :=
    isTwoCartesian_paste_left (isTwoCartesian_swap xy) (isTwoCartesian_swap cp) rfl (Over.w f).symm
  have tz : IsTwoCartesian t.left z.left V.toBase Y.toBase := isTwoCartesian_swap zt
  let q := StackOver.twoFibreProductLiftWithCells x f m v e₁
  have em : (q.1.left ≫ p.left : U.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor) ≅ m.left := q.2.1
  have ev : (q.1.left ≫ t.left : U.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor) ≅ v.left := q.2.2
  have outer : IsTwoCartesian (q.1.left.vcomp t.left) w.left V.toBase W.toBase :=
    isTwoCartesian_of_iso_top_bot ev.symm (Iso.refl _) vw
  let qL : U.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := q.1.left
  let pL : Q.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor := p.left
  let yL : P.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := y.left
  let mL : U.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor := m.left
  have em' : qL ≫ pL ≅ mL := em
  have cell : qL ≫ (pL ≫ yL) ≅ w.left ≫ g.left :=
    (α_ qL pL yL).symm ≪≫ Bicategory.whiskerRightIso em' yL ≪≫ e₂
  have hz : z.left = pL.vcomp yL := rfl
  have cq : IsTwoCartesian q.1.left w.left z.left g.left := by
    rw [hz] at tz ⊢
    exact isTwoCartesian_paste_cancel_scheme (Spec (CommRingCat.of K)) rfl (Over.w g).symm tz
      outer cell
  exact bigJFixed_product_proper_both hX hY hV hW hP hQ hU x y t z v w xy tz vw f g p q.1 m cp
    (isTwoCartesian_swap cq) (Iso.refl _) ev em hf hg hm a b α β

/-- Pushing a refined Gysin class forward to a subscheme: for the stack map of a monomorphism of
schemes W → T, the refined Gysin map tested on a proper map g to T, followed by pushforward to W,
is pushforward along g followed by the refined Gysin map tested on the identity of T. -/
theorem trrGysin_push {K : Type} [Field K] {W T : Over (Spec (CommRingCat.of K))}
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hW : IsSeparatedDMFiniteType (schemeOverStack W))
    (hT : IsSeparatedDMFiniteType (schemeOverStack T)) (hZ : IsSeparatedDMFiniteType Z)
    (inc : W.left ⟶ T.left) [Mono inc]
    (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T)) (hι : ι.left = schemeStackMap inc)
    (d : ℕ) (reg : IsStackRegularClosedImmersionOfCodimension d ι.left)
    (g : StackOver.Hom Z (schemeOverStack T)) (hg : IsProperMorphismDMStacks hZ hT g) :
    let t : StackOver.Hom (schemeOverStack T) (schemeOverStack T) := 𝟙 (schemeOverStack T).toOver
    ∀ (hv : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hZ ι g) hW
        (StackOver.twoFibreProductSnd g ι))
      (hv₀ : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hT ι t) hW
        (StackOver.twoFibreProductSnd t ι)) (n : ℤ) (z : rationalChowGroup Z.X n),
      chowProperPushforward K _ _ hW (StackOver.twoFibreProductSnd g ι) hv
          (refinedGysin hW hT hZ ι g d reg n z) =
        chowProperPushforward K _ _ hW (StackOver.twoFibreProductSnd t ι) hv₀
          (refinedGysin hW hT hT ι t d reg n (chowProperPushforward K n hZ hT g hg z)) := by
  intro t hv hv₀ n z
  have key : ∀ g₁ : StackOver.Hom Z (schemeOverStack T), g₁ = g →
      (∃ (q : StackOver.Hom (StackOver.twoFibreProduct g₁ ι) (StackOver.twoFibreProduct t ι))
        (hq : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hZ ι g₁)
          (twoFibreProduct_dmFiniteType hW hT hT ι t) q),
        IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ ι).left
          (StackOver.twoFibreProductFst t ι).left g.left ∧
        (refinedGysin hW hT hT ι t d reg n).comp (chowProperPushforward K n hZ hT g hg) =
          (chowProperPushforward K (n - (d : ℤ)) _ _ q hq).comp
            (refinedGysin hW hT hZ ι g₁ d reg n)) →
      chowProperPushforward K _ _ hW (StackOver.twoFibreProductSnd g ι) hv
          (refinedGysin hW hT hZ ι g d reg n z) =
        chowProperPushforward K _ _ hW (StackOver.twoFibreProductSnd t ι) hv₀
          (refinedGysin hW hT hT ι t d reg n (chowProperPushforward K n hZ hT g hg z)) := by
    intro g₁ h₁ h
    subst h₁
    obtain ⟨q, hq, sq, e⟩ := h
    obtain ⟨χ⟩ := sq.twoCell
    obtain ⟨c₀⟩ := (isTwoCartesian_snd_fst t.left ι.left).twoCell
    obtain ⟨c⟩ := (isTwoCartesian_snd_fst g₁.left ι.left).twoCell
    let A := StackOver.twoFibreProduct g₁ ι
    let u₀ : (StackOver.twoFibreProduct t ι).X.toSchPseudofunctor ⟶ _ :=
      (StackOver.twoFibreProductFst t ι).left
    let v₀ : (StackOver.twoFibreProduct t ι).X.toSchPseudofunctor ⟶ (schemeStack W.left).toSchPseudofunctor :=
      (StackOver.twoFibreProductSnd t ι).left
    let v : A.X.toSchPseudofunctor ⟶ (schemeStack W.left).toSchPseudofunctor :=
      (StackOver.twoFibreProductSnd g₁ ι).left
    let j : (schemeStack W.left).toSchPseudofunctor ⟶ (schemeStack T.left).toSchPseudofunctor := ι.left
    let k : A.X.toSchPseudofunctor ⟶ (StackOver.twoFibreProduct t ι).X.toSchPseudofunctor := q.left
    have E : (k ≫ v₀) ≫ j ≅ v ≫ j :=
      α_ k v₀ j ≪≫ Bicategory.whiskerLeftIso k (c₀ ≪≫ ρ_ u₀) ≪≫ χ ≪≫ c.symm
    have ff : ∀ {X : StackInGroupoids.{0}}
        (f f' : X.toSchPseudofunctor ⟶ (schemeStack W.left).toSchPseudofunctor)
        (_ : f ≫ schemeStackMap inc ≅ f' ≫ schemeStackMap inc), f = f' := by
      intro X f f' e
      obtain ⟨e', -⟩ := IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF
        (show (schemeStack W.left).toSchPseudofunctor ⟶ (schemeStack T.left).toSchPseudofunctor from
          schemeStackMap inc)
        (fun b => ⟨⟨fun {x y} k => ⟨Discrete.Hom.mk ((cancel_mono inc).mp
          (show x.down.as ≫ inc = y.down.as ≫ inc from Discrete.Hom.eq k)), Discrete.hom_eq⟩⟩,
          ⟨fun {x y f g} _ => Discrete.hom_eq⟩⟩)
        (F := f) (G := f') e
      exact hom_schemeStack_eq_of_iso e'
    have hj : j = schemeStackMap inc := hι
    have hE : k ≫ v₀ = v := by
      rw [hj] at E
      exact ff _ _ E
    have cmp := chowProperPushforward_comp_eq_of_iso (twoFibreProduct_dmFiniteType hW hT hZ ι g₁)
      (twoFibreProduct_dmFiniteType hW hT hT ι t) hW q (StackOver.twoFibreProductSnd t ι)
      (StackOver.twoFibreProductSnd g₁ ι) hq hv₀ hv ⟨eqToIso hE⟩ (n - (d : ℤ))
    refine (LinearMap.congr_fun cmp _).trans ?_
    exact congrArg (chowProperPushforward K _ _ hW (StackOver.twoFibreProductSnd t ι) hv₀)
      (LinearMap.congr_fun e z).symm
  exact key _ (Category.comp_id _) (refinedGysin_proper hW hT hT hZ ι t d reg g hg n)

end HodgeAtoms
