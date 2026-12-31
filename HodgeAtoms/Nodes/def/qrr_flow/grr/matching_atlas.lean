module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)

/-- The first projection of a transported composite: in a diagram of strong transformations
where `eS` is transported along an equivalence `L2` to a map `mS` whose first projection is
`π1map`, and `f1` followed by `a` is isomorphic to `s1` followed by `p`, the composite
`eS` followed by `f2` and `f1` followed by `a` is isomorphic to `π1map` followed by `p`.
This is pure associator and whiskering algebra, proved over abstract strong transformations
so that the application to the concrete fibre-product maps is cheap. -/
def matchingAtlasFstIso {S F2 F1 Uu Xx Pp G2 : SchPseudofunctor.{0}}
    (eS : S ⟶ F2) (f2 : F2 ⟶ F1) (f1 : F1 ⟶ Uu) (a : Uu ⟶ Xx) (s1 : F1 ⟶ Pp)
    (p : Pp ⟶ Xx) (L2 : F2 ⟶ G2) (fstG : G2 ⟶ Pp) (mS : S ⟶ G2) (π1map : S ⟶ Pp)
    (ieS : eS ≫ L2 ≅ mS) (hfst2 : L2 ≫ fstG ≅ f2 ≫ s1) (hfstS : mS ≫ fstG ≅ π1map)
    (ι1 : f1 ≫ a ≅ s1 ≫ p) :
    (eS ≫ (f2 ≫ f1)) ≫ a ≅ π1map ≫ p :=
  let ι2 : (eS ≫ f2) ≫ s1 ≅ π1map :=
    α_ eS f2 s1 ≪≫ Bicategory.whiskerLeftIso eS hfst2.symm ≪≫
      (α_ eS L2 fstG).symm ≪≫ Bicategory.whiskerRightIso ieS fstG ≪≫ hfstS
  α_ eS (f2 ≫ f1) a ≪≫ Bicategory.whiskerLeftIso eS (α_ f2 f1 a) ≪≫
    (α_ eS f2 (f1 ≫ a)).symm ≪≫ Bicategory.whiskerLeftIso (eS ≫ f2) ι1 ≪≫
    (α_ (eS ≫ f2) s1 p).symm ≪≫ Bicategory.whiskerRightIso ι2 p

/-- Stack-level matching atlas: base-changing two atlases `p` and `q` along the projections
of a 2-Cartesian square and pasting the squares identifies the double base change with the
scheme pullback of the two structure maps to `Zs`; transporting the composite atlas along
that equivalence gives an étale surjective atlas of `U` from `P ×_Zs Q`. -/
theorem qrrMatchingAtlasAux {U X Y : StackInGroupoids.{0}} {P Q Zs : Scheme.{0}}
    {a : StackInGroupoids.Hom U X} {b : StackInGroupoids.Hom U Y}
    {x : StackInGroupoids.Hom X (schemeStack Zs)} {y : StackInGroupoids.Hom Y (schemeStack Zs)}
    {p : StackInGroupoids.Hom (schemeStack P) X} {q : StackInGroupoids.Hom (schemeStack Q) Y}
    {i : P ⟶ Zs} {j : Q ⟶ Zs}
    (cart : IsTwoCartesian a b x y)
    (pet : IsRepresentableWith (HoldsViaSome @Etale) p)
    (psu : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (qet : IsRepresentableWith (HoldsViaSome @Etale) q)
    (qsu : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (hp : p.vcomp x = schemeStackMap i) (hq : q.vcomp y = schemeStackMap j) :
    ∃ w : StackInGroupoids.Hom (schemeStack (pullback i j)) U,
      IsRepresentableWith (HoldsViaSome @Etale) w ∧
      IsRepresentableWith (HoldsViaSome @Surjective) w ∧
      Nonempty (@Iso ((schemeStack (pullback i j)).toSchPseudofunctor ⟶
          X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (w.vcomp a) ((schemeStackMap (pullback.fst i j)).vcomp p)) := by
  -- First base change: `p` along `a`, by the stack fibre product.
  have cart1 := stackTwoFibreProductCartesianCell_isTwoCartesian a p
  have hf1E := isRepresentableWith_fst_of_isTwoCartesian cart1 pet
  have hf1S := isRepresentableWith_fst_of_isTwoCartesian cart1 psu
  -- Pasting the swapped square with this base change identifies the first base change
  -- with `P ×_Zs Y`.
  have cartF1 : @IsTwoCartesian (twoFibreProductStack a p) _ _ _
      ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b)
      (TauCeti.Stack.twoFiberProduct.snd a p) y (schemeStackMap i) :=
    isTwoCartesian_paste_left (isTwoCartesian_swap cart) cart1 rfl hp.symm
  have cartF1s := isTwoCartesian_swap cartF1
  -- Second base change: `q` along the projection of the first base change to `Y`.
  have cart2 := @stackTwoFibreProductCartesianCell_isTwoCartesian
    (twoFibreProductStack a p) Y (schemeStack Q)
    ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b :
      StackInGroupoids.Hom (twoFibreProductStack a p) Y) q
  have hf2E := isRepresentableWith_fst_of_isTwoCartesian cart2 qet
  have hf2S := isRepresentableWith_fst_of_isTwoCartesian cart2 qsu
  -- Pasting again identifies the double base change with `P ×_Zs Q`.
  have cartF2 : @IsTwoCartesian
      (@twoFibreProductStack (twoFibreProductStack a p) Y (schemeStack Q)
        ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b) q) _ _ _
      ((TauCeti.Stack.twoFiberProduct.fst ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b) q).vcomp
        (TauCeti.Stack.twoFiberProduct.snd a p))
      (TauCeti.Stack.twoFiberProduct.snd ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b) q)
      (schemeStackMap i) (schemeStackMap j) :=
    isTwoCartesian_paste_left cartF1s cart2 rfl hq.symm
  -- The composite of the two base-change projections is the matching atlas.
  have hcE := compositionRepresentableEtale _ _ hf2E hf1E
  have hcS := compositionRepresentableSurjective _ _ hf2E hf2S hf1S
  -- The scheme pullback also presents `P ×_Zs Q`; lift the scheme map through the
  -- equivalence from the double base change to the canonical fibre product.
  obtain ⟨cell2, hcell2⟩ := cartF2.exists_lift_isEquivalence
  have hL2 : @StackInGroupoids.Hom.IsFiberwiseEquiv
      (@twoFibreProductStack (twoFibreProductStack a p) Y (schemeStack Q)
        ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b) q)
      (twoFibreProductStack (schemeStackMap i) (schemeStackMap j))
      (TauCeti.Stack.twoFiberProduct.lift (schemeStackMap i) (schemeStackMap j)
      ((TauCeti.Stack.twoFiberProduct.fst ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b) q).vcomp
        (TauCeti.Stack.twoFiberProduct.snd a p))
      (TauCeti.Stack.twoFiberProduct.snd ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b) q)
      cell2) :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => hcell2 (op T)
  have sq : IsPullback (pullback.fst i j) (pullback.snd i j) i j :=
    IsPullback.of_hasPullback i j
  obtain ⟨eCart, ep, eq, -⟩ :=
    schemeStackCartesianComparison i j (pullback.snd i j) (pullback.fst i j) sq
  have heCart : @StackInGroupoids.Hom.IsFiberwiseEquiv (schemeStack (pullback i j))
      (twoFibreProductStack (schemeStackMap i) (schemeStackMap j)) eCart.hom :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => by
    have η := Iso.mk (eCart.unit.hom.as.app ⟨op T⟩) (eCart.unit.inv.as.app ⟨op T⟩)
      (congrArg (fun z => z.as.app ⟨op T⟩) eCart.unit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨op T⟩) eCart.unit.inv_hom_id)
    have ε := Iso.mk (eCart.counit.hom.as.app ⟨op T⟩) (eCart.counit.inv.as.app ⟨op T⟩)
      (congrArg (fun z => z.as.app ⟨op T⟩) eCart.counit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨op T⟩) eCart.counit.inv_hom_id)
    apply Functor.IsEquivalence.mk' (eCart.inv.app ⟨op T⟩).toFunctor
    · simpa using CategoryTheory.Cat.Hom.toNatIso η
    · simpa using CategoryTheory.Cat.Hom.toNatIso ε
  have hmS : @StackInGroupoids.Hom.IsFiberwiseEquiv (schemeStack (pullback i j))
      (twoFibreProductStack (schemeStackMap i) (schemeStackMap j))
      (TauCeti.Stack.twoFiberProduct.lift (schemeStackMap i) (schemeStackMap j)
      (schemeStackMap (pullback.fst i j)) (schemeStackMap (pullback.snd i j))
      (schemeStackSquareCell i j (pullback.snd i j) (pullback.fst i j) sq)) :=
    @isFiberwiseEquiv_of_iso (schemeStack (pullback i j))
      (twoFibreProductStack (schemeStackMap i) (schemeStackMap j)) _ eCart.hom
      (TauCeti.Stack.twoFiberProduct.isoMk (schemeStackMap i) (schemeStackMap j)
        (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _ ≪≫ ep.symm)
        (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _ ≪≫ eq.symm)
        (by ext i' x; exact Discrete.hom_eq)) heCart
  obtain ⟨eS, ⟨ieS⟩⟩ := @exists_lift_of_isFiberwiseEquiv
    (@twoFibreProductStack (twoFibreProductStack a p) Y (schemeStack Q)
      ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b) q)
    (twoFibreProductStack (schemeStackMap i) (schemeStackMap j))
    (TauCeti.Stack.twoFiberProduct.lift (schemeStackMap i) (schemeStackMap j)
      ((TauCeti.Stack.twoFiberProduct.fst ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b) q).vcomp
        (TauCeti.Stack.twoFiberProduct.snd a p))
      (TauCeti.Stack.twoFiberProduct.snd ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b) q)
      cell2) hL2 (pullback i j)
    (TauCeti.Stack.twoFiberProduct.lift (schemeStackMap i) (schemeStackMap j)
      (schemeStackMap (pullback.fst i j)) (schemeStackMap (pullback.snd i j))
      (schemeStackSquareCell i j (pullback.snd i j) (pullback.fst i j) sq))
  have heS : eS.IsFiberwiseEquiv :=
    StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_right hL2 (isFiberwiseEquiv_of_iso ieS hmS)
  have hwE := IsRepresentableWith.precomp_fiberwiseEquiv eS heS _ hcE
  have hwS := IsRepresentableWith.precomp_fiberwiseEquiv eS heS _ hcS
  refine ⟨eS.vcomp ((TauCeti.Stack.twoFiberProduct.fst
    ((TauCeti.Stack.twoFiberProduct.fst a p).vcomp b) q).vcomp
    (TauCeti.Stack.twoFiberProduct.fst a p)), hwE, hwS, ⟨?_⟩⟩
  -- The first projection of the transported atlas is the given atlas `p` after the
  -- first pullback projection.
  exact matchingAtlasFstIso eS _ _ a _ p _ _ _ _
    ieS (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ cell2)
    (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _)
    (TauCeti.Stack.twoFiberProduct.iso a p)

/-- Matching atlas for ordered gluing: given a 2-Cartesian square of stacks over `B₀`
and étale surjective atlases of the two sides over a common scheme `Z` lying over `Z`,
there is an étale surjective atlas of the apex from the scheme pullback `P ×_Z Q`. -/
theorem qrrMatchingAtlas {X Y U : StackOver B₀} {Z P Q : Over B₀}
    {a : StackOver.Hom U X} {b : StackOver.Hom U Y}
    {x : StackInGroupoids.Hom X.X (schemeStack Z.left)}
    {y : StackInGroupoids.Hom Y.X (schemeStack Z.left)}
    (cart : IsTwoCartesian a.left b.left x y)
    (p : StackOver.Hom (schemeOverStack P) X) (q : StackOver.Hom (schemeOverStack Q) Y)
    (i : P ⟶ Z) (j : Q ⟶ Z)
    (pet : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    (psu : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (qet : IsRepresentableWith (HoldsViaSome @Etale) q.left)
    (qsu : IsRepresentableWith (HoldsViaSome @Surjective) q.left)
    (hp : p.left.vcomp x = schemeStackMap i.left)
    (hq : q.left.vcomp y = schemeStackMap j.left) :
    ∃ w : StackOver.Hom (schemeOverStack (Over.mk (pullback.fst i.left j.left ≫ P.hom))) U,
      IsRepresentableWith (HoldsViaSome @Etale) w.left ∧
      IsRepresentableWith (HoldsViaSome @Surjective) w.left := by
  obtain ⟨w, hwE, hwS, ⟨iw⟩⟩ := qrrMatchingAtlasAux cart pet psu qet qsu hp hq
  refine ⟨Over.homMk w ?_, hwE, hwS⟩
  -- Over `B₀` via the first projection: both sides become the structure map of the
  -- pullback composed with the structure map of `P`.
  have hwa : a.left ≫ X.toBase = U.toBase := Over.w a
  have hwp : p.left ≫ X.toBase = schemeStackMap P.hom := Over.w p
  have iw' : @Iso ((schemeStack (pullback i.left j.left)).toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (w ≫ a.left) ((schemeStackMap (pullback.fst i.left j.left)) ≫ p.left) := iw
  have h1 : w ≫ U.toBase = (w ≫ a.left) ≫ X.toBase := by
    rw [← hwa, Category.assoc]
  have h2 : ((schemeStackMap (pullback.fst i.left j.left)) ≫ p.left) ≫ X.toBase =
      schemeStackMap (pullback.fst i.left j.left ≫ P.hom) := by
    rw [Category.assoc, hwp]
    exact (schemeStackMap_comp_eq _ _).symm
  have iOver : @Iso ((schemeStack (pullback i.left j.left)).toSchPseudofunctor ⟶
        (schemeStack B₀).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (w ≫ U.toBase) (schemeStackMap (pullback.fst i.left j.left ≫ P.hom)) :=
    eqToIso h1 ≪≫ Bicategory.whiskerRightIso iw' X.toBase ≪≫ eqToIso h2
  apply strongTrans_eq_of_pt
  intro T x
  exact hom_eq (yoneda.obj B₀) ((iOver.hom.as.app ⟨op T⟩).toNatTrans.app x)

end HodgeAtoms
