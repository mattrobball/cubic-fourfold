module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks.of_representable
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.ambient
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_cancel_full
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.centre_chart
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.centre_map
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.common_centre
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.etale_flat
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.section_injective
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.representable_etale_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.etale_smooth_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.centre_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.common_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.flat_base_change_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.flat_pullback_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
local notation "res(" X "," f ")" => Cat.Hom.toFunctor
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.toLoc (Quiver.Hom.op f)))
local notation "Iso(" A "," B ";" f "," g ")" => @Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g
/-- The composite of two maps over the base. -/
local notation "cmp(" f "," g ";" A "," B "," C ")" =>
  (@CategoryStruct.comp _ _ (StackOver.toOver A) (StackOver.toOver B) (StackOver.toOver C) f g :
    StackOver.Hom A C)
/-- The identity of `S` as a map over the base. -/
local notation "one(" S ")" => (𝟙 (StackOver.toOver S) : StackOver.Hom S S)

/-- **Refined Gysin pullback along a locus that comes from the base, when the base covers the locus.** This is
the case of `exists_refinedGysin_eq_of_smoothBase` in which every object of `N` comes locally from
`S ×_B B'`. -/
theorem exists_refinedGysin_eq_of_covered {X B S N B' Q : StackOver S₀} {b b' s : ℤ} {c r₁ r₀ l : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hQ : IsSeparatedDMFiniteType Q) (hN : IsSeparatedDMFiniteType N)
    (hS : IsSeparatedDMFiniteType S) (hB : SmoothAlgebraicStackOfDimension B b)
    (hB' : SmoothAlgebraicStackOfDimension B' b') (hb : b' + c = b) (hSs : SmoothAlgebraicStackOfDimension S s)
    (hl : b + l = s) (hNs : SmoothAlgebraicStackOfDimension N (s - (c : ℤ)))
    (p : StackOver.Hom X B) (x : StackOver.Hom X S) (h : StackOver.Hom S B)
    (hh : IsRepresentableWith (HoldsViaSome @Smooth) h.left) (hsep : IsRepresentableWith IsSeparatedHom h.left)
    (hpl : IsPureRelativeDimensionDMStacks h.left l) (hY : IsSeparatedDMFiniteType (StackOver.twoFibreProduct h h))
    (ep : Nonempty (Iso(X.X, B.X; x.left.vcomp h.left, p.left)))
    (i : StackOver.Hom N S) (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (j : StackOver.Hom B' B) (n : StackInGroupoids.Hom (twoFibreProductStack h.left j.left) N.X)
    (hnE : IsRepresentableWith (HoldsViaSome @Etale) n)
    (hn : Nonempty (Iso(twoFibreProductStack h.left j.left, S.X; n.vcomp i.left,
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} h.left j.left)))
    (cov : ∀ (T : Scheme.{0}) (ν : N.X.toSchPseudofunctor.obj ⟨op T⟩), ∃ σ ∈ Scheme.fppfTopology T,
      ∀ (W : Scheme.{0}) (f : W ⟶ T), σ f →
        ∃ y : (twoFibreProductStack h.left j.left).toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty (at(n,W).obj y ≅ res(N.X,f).obj ν))
    (g : StackOver.Hom Q X) (q : StackOver.Hom Q B')
    (hm : ∃ m : StackInGroupoids.Hom Q.X (StackOver.twoFibreProduct p j).X,
      IsRepresentableWith (HoldsViaSome @Etale) m ∧
      Nonempty (Iso(Q.X, X.X; m.vcomp (StackOver.twoFibreProductFst p j).left, g.left)) ∧
      Nonempty (Iso(Q.X, B'.X; m.vcomp (StackOver.twoFibreProductSnd p j).left, q.left)))
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := B'.X) q.left hQ.1 hB'.1)
    (θ : Nonempty (@Iso (DerivedCategory.{1} (DifferentialStackModules Q.X)) inferInstance
      (DerivedCategory.Q.obj E'.resolution)
      ((dmStackDerivedPullback g.left hX.1 hQ.1).obj (DerivedCategory.Q.obj E.resolution))))
    (hE' : BehrendFantechiConeWitness (E := E') hQ hB' q r₁ r₀) :
    let Z := StackOver.twoFibreProduct x i
    let hZ : IsSeparatedDMFiniteType Z := twoFibreProduct_dmFiniteType hN hS hX i x
    ∃ (u : StackOver.Hom Q Z)
      (_ : Nonempty (Iso(Q.X, X.X; u.left.vcomp (StackOver.twoFibreProductFst x i).left, g.left)))
      (flat : IsFlatMorphismDMStacks u.left) (pure : IsPureRelativeDimensionDMStacks u.left 0)
      (hd : b + (r₀ : ℤ) - r₁ - (c : ℤ) + ((0 : ℕ) : ℤ) = b' + (r₀ : ℤ) - r₁),
      rationalChowReindex hd (rationalChowFlatPullback hQ hZ u flat 0 pure _
        (refinedGysin hN hS hX i x c hi _ (behrendFantechiVirtualClass hX hB p E hE))) =
          behrendFantechiVirtualClass hQ hB' q E' hE' := by
  intro Z hZ
  have hic := ((isStackRegularClosedImmersionOfCodimension_iff c _).1 hi).1
  obtain ⟨ep⟩ := ep
  obtain ⟨d⟩ : Nonempty (Iso(Q.X, B.X; g.left.vcomp p.left, q.left.vcomp j.left)) := by
    obtain ⟨m, -, ⟨e₁⟩, ⟨e₂⟩⟩ := hm
    obtain ⟨c⟩ := nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian p j)
    exact ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e₁.symm p.left ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) m _ p.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) m _ j.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e₂ j.left⟩
  let z := StackOver.twoFibreProductFst x i
  have hz : IsClosedImmersion z.left := isClosedImmersion_twoFibreProductFst i x hic
  have zff := isClosedImmersion_fibrewise_fullyFaithful z.left hz
  -- the map from `Q` to the inverse image of the centre
  obtain ⟨u, hu, huE⟩ := exists_etale_centre_map p x h ⟨ep⟩ i hic j n hnE hn g
    (hm.imp fun _ h => ⟨h.1, h.2.1⟩)
  obtain ⟨huf, hup⟩ := flat_pure_zero_of_representableEtale u.left huE
  refine ⟨u, hu, huf, hup, by push_cast; linarith, ?_⟩
  have hhF := isRepresentableWith_flat_of_smooth hh
  have hhf := isFlatMorphismDMStacks_of_isRepresentableWith h.left hhF
  -- the two projections of `S ×_B S` and the common centre
  let Y := StackOver.twoFibreProduct h h
  let v₁ := StackOver.twoFibreProductFst h h
  let v₂ := StackOver.twoFibreProductSnd h h
  have cY : IsTwoCartesian v₁.left v₂.left h.left h.left := twoFibreProduct_cartesian h h
  obtain ⟨v₁f, v₁l⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap cY) hhf hpl
  obtain ⟨v₂f, v₂l⟩ := isFlat_and_pure_of_isTwoCartesian_left cY hhf hpl
  let C := StackOver.twoFibreProduct v₁ i
  let iC := StackOver.twoFibreProductFst v₁ i
  have hC : IsSeparatedDMFiniteType C := twoFibreProduct_dmFiniteType hN hS hY i v₁
  have hiC : IsStackRegularClosedImmersionOfCodimension c iC.left :=
    isStackRegularClosedImmersionOfCodimension_twoFibreProductFst_of_flat hS.1 hY i hi v₁ v₁f
  have hiCc := ((isStackRegularClosedImmersionOfCodimension_iff c _).1 hiC).1
  obtain ⟨v', hv'⟩ := exists_isTwoCartesian_common_centre h j i hic n hn cov
  -- the base change `W` of `X` to `S`
  let W := StackOver.twoFibreProduct p h
  let a := StackOver.twoFibreProductFst p h
  let bW := StackOver.twoFibreProductSnd p h
  have cW : IsTwoCartesian a.left bW.left p.left h.left := twoFibreProduct_cartesian p h
  obtain ⟨af, al⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap cW) hhf hpl
  obtain ⟨g₁, hg₁, ⟨eg₂⟩⟩ := exists_testMap (isTwoCartesian_swap cY) (isTwoCartesian_swap cW) x ⟨ep⟩
  have hW : IsSeparatedDMFiniteType W := isSeparatedDM_of_cartesian hY hX hS hg₁
  obtain ⟨eg₁⟩ := nonempty_iso_of_isTwoCartesian hg₁
  let r := cmp(bW,one(S);W,S,S)
  let D := StackOver.twoFibreProduct g₁ iC
  have hD : IsSeparatedDMFiniteType D := twoFibreProduct_dmFiniteType hC hY hW iC g₁
  let dW := StackOver.twoFibreProductFst g₁ iC
  have hdW : IsClosedImmersion dW.left := isClosedImmersion_twoFibreProductFst iC g₁ hiCc
  have dff := isClosedImmersion_fibrewise_fullyFaithful dW.left hdW
  obtain ⟨w, hwf, hwl, hwc, hwe⟩ := refinedGysin_flat_change_of_ambient hN hS hC hY hX hW i iC x g₁ c a v₁
    (StackOver.twoFibreProductSnd v₁ i) v₁f l v₁l (isTwoCartesian_swap (twoFibreProduct_cartesian v₁ i))
    ⟨eg₁⟩ hi hiC af l al (b + (r₀ : ℤ) - r₁)
  have oneE : IsRepresentableWith (HoldsViaSome @Etale) (one(W)).left :=
    isRepresentableEtale_of_isFiberwiseEquiv (X := W.X) (Y := W.X) _ (StackInGroupoids.Hom.isFiberwiseEquiv_id W.X)
  obtain ⟨onef, one₀⟩ := flat_pure_zero_of_representableEtale (X := W.X) (Y := W.X) _ oneE
  obtain ⟨w', hw'f, hw'₀, hw'c, hw'e⟩ := refinedGysin_flat_change_of_ambient hN hS hC hY hW hW i iC r g₁ c one(W) v₂
    v' v₂f l v₂l hv' ⟨eg₂.symm ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) bW.left).symm ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) r.left).symm⟩ hi hiC onef 0 one₀ (s + (r₀ : ℤ) - r₁)
  -- the classes over `S` and over the centre
  obtain ⟨eW, EW, ⟨θW, -⟩, hEW, hdW', clW⟩ := exists_flatBaseChange_class hX hW hB hSs p bW a h cW hhF af al hl E hE
  have hNs' := (smooth_identity_centre hS hN hNs i).2
  let y := StackOver.twoFibreProductFst one(S) i
  have hy : IsClosedImmersion y.left := isClosedImmersion_twoFibreProductFst i one(S) hic
  obtain ⟨p₂, e₂, E₂, ⟨θ₂, -⟩, hE₂, cl₂⟩ := exists_centre_class hW hS hN hSs bW i hi hNs' EW hEW
  let Z₂ := StackOver.twoFibreProduct r i
  have hZ₂ : IsSeparatedDMFiniteType Z₂ := twoFibreProduct_dmFiniteType hN hS hW i r
  let z₂ := StackOver.twoFibreProductFst r i
  -- the base change of `Q` to `S`
  let t := cmp(q,j;Q,B',B)
  let P := StackOver.twoFibreProduct t h
  let f := StackOver.twoFibreProductFst t h
  let pS := StackOver.twoFibreProductSnd t h
  have cP : IsTwoCartesian f.left pS.left t.left h.left := twoFibreProduct_cartesian t h
  let M := StackOver.twoFibreProduct j h
  let m₁ := StackOver.twoFibreProductFst j h
  let m₂ := StackOver.twoFibreProductSnd j h
  have cM : IsTwoCartesian m₁.left m₂.left j.left h.left := twoFibreProduct_cartesian j h
  obtain ⟨k, hk, ⟨ek⟩⟩ := exists_testMap (isTwoCartesian_swap cW) (isTwoCartesian_swap cP) g ⟨d⟩
  obtain ⟨pM, hpM, ⟨epM⟩⟩ := exists_testMap (isTwoCartesian_swap cM) (isTwoCartesian_swap cP) q ⟨Iso.refl _⟩
  have hP : IsSeparatedDMFiniteType P := isSeparatedDM_of_cartesian hW hQ hX hk
  obtain ⟨ff, fl⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap cP) hhf hpl
  have fs := isRepresentableWith_fst_of_isTwoCartesian cP hh
  obtain ⟨ekc⟩ := nonempty_iso_of_isTwoCartesian hk
  obtain ⟨hu'⟩ := hu
  -- the map from `P` to the inverse image of the common centre
  obtain ⟨ewc⟩ := nonempty_iso_of_isTwoCartesian hwc
  obtain ⟨L₀, ⟨eL⟩⟩ := exists_lift_of_closed k.left dW.left hdW fun T o => by
    obtain ⟨e₁⟩ := nonempty_iso_at ⟨hu'⟩ T (at(f.left,T).obj o)
    obtain ⟨e₂⟩ := nonempty_iso_at ⟨ekc⟩ T o
    obtain ⟨o', -, ho'⟩ := hwc.exists_obj_of_iso (at(u.left,T).obj (at(f.left,T).obj o)) (at(k.left,T).obj o)
      (e₁ ≪≫ e₂.symm)
    exact ⟨o', ho'⟩
  obtain ⟨L, rfl⟩ := exists_over_hom dW k one(W) L₀
    ⟨eL ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) k.left).symm⟩
  have cL : IsTwoCartesian L.left f.left w.left u.left :=
    isTwoCartesian_cancel_full (fun b => ⟨(dff b.as.unop).2, (dff b.as.unop).1⟩)
      (fun b => ⟨(zff b.as.unop).2, (zff b.as.unop).1⟩) ewc.symm
      (isTwoCartesian_of_iso_top_bot eL.symm hu'.symm hk)
  have LE := isRepresentableWith_fst_of_isTwoCartesian cL huE
  obtain ⟨Lf, L₀⟩ := flat_pure_zero_of_representableEtale L.left LE
  have w'E := isRepresentableWith_fst_of_isTwoCartesian hw'c oneE
  let v := cmp(L,w';P,D,Z₂)
  have vE : IsRepresentableWith (HoldsViaSome @Etale) v.left := compositionRepresentableEtale L.left w'.left LE w'E
  obtain ⟨vf, v₀⟩ := flat_pure_zero_of_representableEtale v.left vE
  obtain ⟨ew'c⟩ := nonempty_iso_of_isTwoCartesian hw'c
  have ev : Nonempty (Iso(P.X, W.X; v.left.vcomp z₂.left, k.left)) :=
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) L.left w'.left z₂.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) L.left (ew'c ≪≫
        Bicategory.rightUnitor (B := SchPseudofunctor.{0}) dW.left) ≪≫ eL⟩
  obtain ⟨ev⟩ := ev
  -- the étale map between the bases
  obtain ⟨m, ⟨em⟩, mE⟩ := exists_etale_centre_chart h i hic j n hnE hn
  have hM : IsAlgebraicStack M.X := (isDeligneMumford_of_representable m.left
    ⟨mE.1, mE.2.1, fun T t => (mE.2.2 T t).imp fun _ _ => trivial⟩
    (twoFibreProduct_dmFiniteType hN hS hS i one(S)).1).isAlgebraicStack
  have hMs : SmoothAlgebraicStackOfDimension M (s - (c : ℤ)) :=
    smoothAlgebraicStackOfDimension_of_representableEtale m.left ⟨eqToIso (Over.w m)⟩ mE hM hNs'
  obtain ⟨eP, EP, ⟨θP, -⟩, hEP, hdP, clP⟩ := exists_flatBaseChange_class hQ hP hB' hMs q pM f m₁
    (isTwoCartesian_swap hpM) (isRepresentableWith_fst_of_isTwoCartesian cM hhF) ff fl (by linarith) E' hE'
  obtain ⟨cell⟩ := nonempty_iso_of_comp_closed (v.left.vcomp p₂.left) (pM.left.vcomp m.left) y.left hy
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) v.left p₂.left y.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v.left e₂.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) v.left z₂.left bW.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ev bW.left ≪≫ ek.symm ≪≫ epM ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) pM.left em.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) pM.left m.left y.left).symm⟩
  have het : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p₂.left m.left v.left pM.left cell) :=
    isRepresentableEtale_of_comp _ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₂.left m.left)
      (isRepresentableWith_fst_of_isTwoCartesian
        (stackTwoFibreProductCartesianCell_isTwoCartesian p₂.left m.left) mE)
      (isRepresentableWith_of_iso
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} p₂.left m.left v.left pM.left cell).symm vE)
  have θv := nonempty_pulled_complex hP.1 hQ.1 hX.1 hW.1 hZ₂.1 f.left g.left a.left z₂.left v.left
    ⟨ekc.symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ev.symm a.left⟩ θ θW θ₂ θP
  have clv := behrendFantechiVirtualClass_flatPullback_of_complex hZ₂ hP hNs' hMs p₂ pM v m cell het
    (isRepresentableFlat_of_isRepresentableEtale mE) vf v₀ (by simp) E₂ hE₂ EP hEP θv (by simp)
  -- pullback from `Q` to `P` is injective
  obtain ⟨σ, hσ, eσ⟩ := exists_closed_section t h hsep cmp(g,x;Q,X,S)
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) g.left x.left h.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g.left ep ≪≫ d⟩
  have inj := rationalChowFlatPullback_injective_of_section hP hQ f fs ff fl σ hσ eσ
  -- the comparison of classes
  obtain ⟨eLw⟩ := nonempty_iso_of_isTwoCartesian cL
  have h₁ := LinearMap.congr_fun hwe (behrendFantechiVirtualClass hX hB p E hE)
  have h₂ := LinearMap.congr_fun hw'e (behrendFantechiVirtualClass hW hSs bW EW hEW)
  simp only [LinearMap.comp_apply] at h₁ h₂
  rw [rationalChowFlatPullback_id_eq_reindex] at h₂
  have gysin : ∀ {m m' : ℤ} (_ : m = m') {α : rationalChowGroup W.X m} {α' : rationalChowGroup W.X m'},
      HEq α α' → HEq (refinedGysin hC hY hW iC g₁ c hiC m α) (refinedGysin hC hY hW iC g₁ c hiC m' α') := by
    rintro m _ rfl α _ ⟨⟩
    rfl
  have pull : ∀ {m m' : ℤ} (_ : m = m') {α : rationalChowGroup Z₂.X m} {α' : rationalChowGroup Z₂.X m'},
      HEq α α' → HEq (rationalChowFlatPullback hD hZ₂ w' hw'f 0 hw'₀ m α)
        (rationalChowFlatPullback hD hZ₂ w' hw'f 0 hw'₀ m' α') := by
    rintro m _ rfl α _ ⟨⟩
    rfl
  refine eq_of_heq ((rationalChowReindex_heq _ _).trans ?_)
  refine flatPullback_heq_of_common hP hQ hD hZ hZ₂ f ff fl inj u huf hup L Lf L₀ w hwf hwl w' hw'f hw'₀ v vf v₀
    ⟨eLw⟩ ⟨Iso.refl _⟩ (by push_cast; linarith) (by linarith) _
    (behrendFantechiVirtualClass hZ₂ hNs' p₂ E₂ hE₂) _ ?_ ?_
  · refine (rationalChowReindex_heq _ _).symm.trans ((heq_of_eq h₁.symm).trans ?_)
    refine (gysin (by push_cast; linarith) ?_).trans ((heq_of_eq h₂).trans ((rationalChowReindex_heq _ _).trans
      (pull (by ring) ((rationalChowReindex_heq _ _).symm.trans (heq_of_eq cl₂)))))
    exact (rationalChowReindex_heq _ _).symm.trans ((heq_of_eq clW).trans (rationalChowReindex_heq _ _).symm)
  · exact (rationalChowReindex_heq _ _).symm.trans ((heq_of_eq clv).trans
      ((heq_of_eq clP).symm.trans (rationalChowReindex_heq _ _)))

end HodgeAtoms.Stack
