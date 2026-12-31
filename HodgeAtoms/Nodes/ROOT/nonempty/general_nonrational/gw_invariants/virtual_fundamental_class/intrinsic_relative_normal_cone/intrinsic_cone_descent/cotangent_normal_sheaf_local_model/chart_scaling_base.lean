module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.a1_of_x
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_domain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_on_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.homOfVector_comp_a1BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import Mathlib.AlgebraicGeometry.AffineSpace

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

attribute [local instance] CategoryTheory.uliftCategory

/-- The fibres of a scheme stack are discrete categories. -/
private instance stackIsDiscrete {T : Scheme.{0}} (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    IsDiscrete ((schemeStack T).toSchPseudofunctor.obj V) :=
  StackInGroupoids.isDiscrete_ofSheaf_obj _ V

/-!
# Change of the ground scheme of a pointed affine-line action

For `g : U ⟶ B` and a stack `Z` over `U`, the pointed contracting affine-line action over `U`
passes to the ground scheme `B`: the action domain for `πX = schemeStackMap (𝟙 U)` maps to the
action domain for `πX = schemeStackMap g`, and the action is pulled back along the map.
-/

section chartScaling

variable {U B : Scheme.{0}} (g : U ⟶ B)

/-- Applying a morphism of scheme stacks to a point composes with the scheme map. -/
lemma schemeStackObj_map {W T : Scheme.{0}} (φ : W ⟶ T) {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (x : (schemeStack W).toSchPseudofunctor.obj V) :
    schemeStackObj (((HodgeAtoms.schemeStackMap φ).app V).toFunctor.obj x) = schemeStackObj x ≫ φ :=
  rfl

/-- Restricting a point of a scheme stack along `f` precomposes with `f`. -/
private lemma schemeStackObj_restrict {T : Scheme.{0}} {V V' : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (f : V ⟶ V') (x : (schemeStack T).toSchPseudofunctor.obj V) :
    schemeStackObj (((schemeStack T).toSchPseudofunctor.map f).toFunctor.obj x) =
      f.as.unop ≫ schemeStackObj x :=
  rfl

/-- An isomorphism in a scheme stack fibre gives an equality of the underlying scheme maps. -/
lemma schemeStackObj_iso {T : Scheme.{0}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {a b : (schemeStack T).toSchPseudofunctor.obj V} (i : a ≅ b) :
    schemeStackObj a = schemeStackObj b :=
  congrArg schemeStackObj (IsDiscrete.eq_of_hom i.hom)

/-- An equality of underlying scheme maps gives an isomorphism in the fibre. -/
def schemeStackIsoOfObjEq {T : Scheme.{0}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {a b : (schemeStack T).toSchPseudofunctor.obj V} (h : schemeStackObj a = schemeStackObj b) :
    a ≅ b :=
  eqToIso (ULift.ext (Discrete.ext h))

/-- The scheme map into `A¹_U` representing a point of `a1OfX (schemeStack U) (HodgeAtoms.schemeStackMap g)`:
the pullback of the point along the pullback square of the affine line. -/
def chartScalingObj {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (q : (a1OfX (schemeStack U) (HodgeAtoms.schemeStackMap g)).obj V) :
    (schemeStack (AffineSpace PUnit.{1} U)).toSchPseudofunctor.obj V :=
  let h : schemeStackObj q.fst ≫ (AffineSpace PUnit.{1} B ↘ B) =
      schemeStackObj q.snd ≫ g :=
    (schemeStackObj_map (AffineSpace PUnit.{1} B ↘ B) q.fst).symm.trans
      ((schemeStackObj_iso q.iso).trans (schemeStackObj_map g q.snd))
  ⟨⟨IsPullback.lift (AffineSpace.isPullback_map (n := PUnit.{1}) g)
    (schemeStackObj q.fst) (schemeStackObj q.snd) h⟩⟩

end chartScaling

/-- The fibres of `a1OfX` over a scheme stack are discrete. -/
private instance a1IsDiscrete {U B : Scheme.{0}} (g : U ⟶ B) (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    IsDiscrete ((a1OfX (schemeStack U) (HodgeAtoms.schemeStackMap g)).obj V) :=
  inferInstanceAs (IsDiscrete ((TauCeti.Stack.twoFiberProduct
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B))
    (HodgeAtoms.schemeStackMap g)).obj V))

section chartScalingTrans

variable {U B : Scheme.{0}} (g : U ⟶ B)
variable {Z : StackOver.{0} U}

/-- Unfolding `schemeStackObj` of `chartScalingObj`. -/
private lemma schemeStackObj_chartScalingObj {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (q : (a1OfX (schemeStack U) (HodgeAtoms.schemeStackMap g)).obj V) :
    schemeStackObj (chartScalingObj g q) =
      IsPullback.lift (AffineSpace.isPullback_map (n := PUnit.{1}) g)
        (schemeStackObj q.fst) (schemeStackObj q.snd)
        ((schemeStackObj_map (AffineSpace PUnit.{1} B ↘ B) q.fst).symm.trans
          ((schemeStackObj_iso q.iso).trans (schemeStackObj_map g q.snd))) :=
  rfl

/-- Under restriction, a domain point's affine-line point maps to the affine-line point of the
restricted data. -/
private lemma chartScaling_natural {V V' : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : V ⟶ V')
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    schemeStackObj (chartScalingObj g (((actionDomain (schemeStack U) Z.X Z.toBase
        (HodgeAtoms.schemeStackMap g)).map f).toFunctor.obj w).fst) =
      f.as.unop ≫ schemeStackObj (chartScalingObj g w.fst) := by
  have fst_eq : schemeStackObj ((((actionDomain (schemeStack U) Z.X Z.toBase
        (HodgeAtoms.schemeStackMap g)).map f).toFunctor.obj w).fst).fst =
      f.as.unop ≫ schemeStackObj w.fst.fst :=
    schemeStackObj_restrict f w.fst.fst
  have snd_eq : schemeStackObj ((((actionDomain (schemeStack U) Z.X Z.toBase
        (HodgeAtoms.schemeStackMap g)).map f).toFunctor.obj w).fst).snd =
      f.as.unop ≫ schemeStackObj w.fst.snd :=
    schemeStackObj_restrict f w.fst.snd
  rw [schemeStackObj_chartScalingObj, schemeStackObj_chartScalingObj]
  apply IsPullback.hom_ext (AffineSpace.isPullback_map (n := PUnit.{1}) g)
  · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]
    exact fst_eq
  · rw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd]
    exact snd_eq

/-- The component functor of the domain-to-`A¹_U` transformation at a test scheme. -/
private def chartScalingApp (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V ⥤
      (schemeStack (AffineSpace PUnit.{1} U)).toSchPseudofunctor.obj V where
  obj w := chartScalingObj g w.fst
  map {_ _} f := eqToHom (congrArg (chartScalingObj g) (IsDiscrete.eq_of_hom f.fst))
  map_id _ := schemeStack_hom_subsingleton V _ _ _ _
  map_comp _ _ := schemeStack_hom_subsingleton V _ _ _ _

/-- The naturality component isomorphism at a domain point, isolating the heavy unification. -/
private def chartScalingNaturalityIso (V V' : LocallyDiscrete Scheme.{0}ᵒᵖ) (f : V ⟶ V')
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    (((actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).map f).toFunctor ⋙
        chartScalingApp g V').obj w ≅
      (chartScalingApp g V ⋙
        ((schemeStack (AffineSpace PUnit.{1} U)).toSchPseudofunctor.map f).toFunctor).obj w :=
  schemeStackIsoOfObjEq
    ((chartScaling_natural g f w).trans (schemeStackObj_restrict f _).symm)

/-- The naturality isomorphism component, isolating the heavy unification. -/
private def chartScalingNaturality (V V' : LocallyDiscrete Scheme.{0}ᵒᵖ) (f : V ⟶ V') :
    ((actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).map f).toFunctor ⋙
        chartScalingApp g V' ≅
      chartScalingApp g V ⋙
        ((schemeStack (AffineSpace PUnit.{1} U)).toSchPseudofunctor.map f).toFunctor :=
  NatIso.ofComponents (chartScalingNaturalityIso g V V' f)
    (fun {_ _} _ => Subsingleton.elim _ _)

/-- The strong transformation from the `B`-ground action domain to the affine-line stack of
`U`: a domain point maps to the affine-line point obtained from the universal property of the
pullback square of `A¹`. -/
private def chartScalingTrans :
    actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g) ⟶
      (schemeStack (AffineSpace PUnit.{1} U)).toSchPseudofunctor where
  app V := Functor.toCatHom (chartScalingApp g V)
  naturality {V V'} f := Cat.Hom.isoMk (chartScalingNaturality g V V' f)
  naturality_naturality _ := by ext; exact Subsingleton.elim _ _
  naturality_id _ := by ext; exact Subsingleton.elim _ _
  naturality_comp _ _ := by ext; exact Subsingleton.elim _ _

/-- Public restatement of the private unfolding of `schemeStackObj` of `chartScalingObj`. -/
lemma schemeStackObj_chartScalingObj' {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (q : (a1OfX (schemeStack U) (HodgeAtoms.schemeStackMap g)).obj V) :
    schemeStackObj (chartScalingObj g q) =
      IsPullback.lift (AffineSpace.isPullback_map (n := PUnit.{1}) g)
        (schemeStackObj q.fst) (schemeStackObj q.snd)
        ((schemeStackObj_map (AffineSpace PUnit.{1} B ↘ B) q.fst).symm.trans
          ((schemeStackObj_iso q.iso).trans (schemeStackObj_map g q.snd))) :=
  schemeStackObj_chartScalingObj g q

end chartScalingTrans

section actionDomainMap

variable {U B : Scheme.{0}} (g : U ⟶ B)
variable {Z : StackOver.{0} U}

/-- The `X`-component map: a domain point goes to the `X`-point of its first component. -/
private def chartScalingU :
    actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g) ⟶
      (schemeStack U).toSchPseudofunctor :=
  TauCeti.Stack.twoFiberProduct.fst
      (TauCeti.Stack.twoFiberProduct.snd (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B))
        (HodgeAtoms.schemeStackMap g)) Z.toBase ≫
    TauCeti.Stack.twoFiberProduct.snd (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B))
      (HodgeAtoms.schemeStackMap g)

/-- The `Z`-component map: a domain point goes to its second component. -/
private def chartScalingZ :
    actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g) ⟶
      Z.X.toSchPseudofunctor :=
  TauCeti.Stack.twoFiberProduct.snd
    (TauCeti.Stack.twoFiberProduct.snd (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B))
      (HodgeAtoms.schemeStackMap g)) Z.toBase

/-- Computing the `X`-component map on points. -/
private lemma chartScalingU_obj {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    ((chartScalingU g).app V).toFunctor.obj w = w.fst.snd :=
  rfl

/-- Computing the `Z`-component map on points. -/
private lemma chartScalingZ_obj {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    ((chartScalingZ g).app V).toFunctor.obj w = w.snd :=
  rfl

/-- Unfolding the application of a composite strong transformation. -/
private lemma strongTrans_comp_app_toFunctor
    {K L M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}} (α : K ⟶ L) (β : L ⟶ M)
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ} :
    ((α ≫ β).app V).toFunctor = (α.app V).toFunctor ⋙ (β.app V).toFunctor :=
  rfl

/-- Computing the domain-to-`A¹_U` transformation on points. -/
private lemma chartScalingTrans_obj {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    ((chartScalingTrans g).app V).toFunctor.obj w = chartScalingObj g w.fst :=
  rfl

/-- Unfolding the composite on the `A¹_U` side of the first-iso hypothesis. -/
private lemma chartScalingFirstIso_fst {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    schemeStackObj ((((chartScalingTrans g) ≫
        HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} U ↘ U)).app V).toFunctor.obj w) =
      schemeStackObj w.fst.snd := by
  rw [strongTrans_comp_app_toFunctor, Functor.comp_obj, schemeStackObj_map, chartScalingTrans_obj,
    schemeStackObj_chartScalingObj, IsPullback.lift_snd]

/-- Unfolding the composite on the `X` side of the first-iso hypothesis. -/
private lemma chartScalingFirstIso_snd {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    schemeStackObj ((((chartScalingU g) ≫
        HodgeAtoms.schemeStackMap (𝟙 U)).app V).toFunctor.obj w) =
      schemeStackObj w.fst.snd := by
  rw [strongTrans_comp_app_toFunctor, Functor.comp_obj, schemeStackObj_map, Category.comp_id,
    chartScalingU_obj]

/-- The structure isomorphism for the first leg of the action-domain map. -/
private def chartScalingFirstIso :
    chartScalingTrans (Z := Z) g ≫ HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} U ↘ U) ≅
      chartScalingU (Z := Z) g ≫ HodgeAtoms.schemeStackMap (𝟙 U) :=
  schemeStackStrongTransIso (fun _ w =>
    (chartScalingFirstIso_fst g w).trans (chartScalingFirstIso_snd g w).symm)

/-- The map from the `B`-ground action domain to the `U`-ground `a1OfX` (spelled as its
unfolded two-fiber product): the first leg of the action-domain map. -/
def chartScalingA :
    actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g) ⟶
      TauCeti.Stack.twoFiberProduct (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} U ↘ U))
        (HodgeAtoms.schemeStackMap (𝟙 U)) :=
  TauCeti.Stack.twoFiberProduct.lift (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} U ↘ U))
    (HodgeAtoms.schemeStackMap (𝟙 U))
    (chartScalingTrans (Z := Z) g) (chartScalingU (Z := Z) g) (chartScalingFirstIso (Z := Z) g)

end actionDomainMap

section actionDomainMap2

variable {U B : Scheme.{0}} (g : U ⟶ B)
variable {Z : StackOver.{0} U}

/-- The `snd` of a `twoFiberProduct` applies to the second component on points. -/
private lemma twoFiberProduct_snd_obj {C : Type} [Category C] {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0, 1}}
    (α : F ⟶ H) (β : G ⟶ H) {V : LocallyDiscrete Cᵒᵖ}
    (q : (TauCeti.Stack.twoFiberProduct α β).obj V) :
    ((TauCeti.Stack.twoFiberProduct.snd α β).app V).toFunctor.obj q = q.snd :=
  rfl

/-- Computing the first leg of the action-domain map on points. -/
private lemma chartScalingA_snd {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    (((chartScalingA g).app V).toFunctor.obj w).snd = w.fst.snd :=
  rfl

/-- Computing the first leg of the action-domain map on the first component. -/
private lemma chartScalingA_fst {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    (((chartScalingA g).app V).toFunctor.obj w).fst = chartScalingObj g w.fst :=
  rfl

/-- Unfolding the composite on the old-`a1OfX` side of the second-iso hypothesis. -/
private lemma chartScalingThetaIso_fst {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    schemeStackObj ((((chartScalingA g) ≫
          TauCeti.Stack.twoFiberProduct.snd (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} U ↘ U))
            (HodgeAtoms.schemeStackMap (𝟙 U))).app V).toFunctor.obj w) =
      schemeStackObj w.fst.snd := by
  rw [strongTrans_comp_app_toFunctor, Functor.comp_obj]
  show schemeStackObj (((chartScalingA g).app V).toFunctor.obj w).snd = schemeStackObj w.fst.snd
  rw [chartScalingA_snd]

/-- Unfolding the composite on the `Z` side of the second-iso hypothesis. -/
private lemma chartScalingThetaIso_snd {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    schemeStackObj ((((chartScalingZ g) ≫ Z.toBase).app V).toFunctor.obj w) =
      schemeStackObj w.fst.snd := by
  rw [strongTrans_comp_app_toFunctor, Functor.comp_obj, chartScalingZ_obj]
  exact (schemeStackObj_iso w.iso).symm

/-- The structure isomorphism for the second leg of the action-domain map. -/
private def chartScalingThetaIso :
    chartScalingA (Z := Z) g ≫
        TauCeti.Stack.twoFiberProduct.snd (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} U ↘ U))
          (HodgeAtoms.schemeStackMap (𝟙 U)) ≅
      chartScalingZ (Z := Z) g ≫ Z.toBase :=
  schemeStackStrongTransIso (fun _ w =>
    (chartScalingThetaIso_fst (Z := Z) g w).trans (chartScalingThetaIso_snd (Z := Z) g w).symm)

/-- The map from the `B`-ground action domain to the `U`-ground action domain, over the identity
on `Z` and the affine-line pullback on the first factor. -/
def chartScalingTheta :
    actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g) ⟶
      actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap (𝟙 U)) :=
  TauCeti.Stack.twoFiberProduct.lift
    (TauCeti.Stack.twoFiberProduct.snd (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} U ↘ U))
      (HodgeAtoms.schemeStackMap (𝟙 U)))
    Z.toBase
    (chartScalingA (Z := Z) g) (chartScalingZ (Z := Z) g) (chartScalingThetaIso (Z := Z) g)

/-- Computing the `Z`-component of `chartScalingTheta` on points. -/
private lemma chartScalingTheta_snd {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    (((TauCeti.Stack.twoFiberProduct.snd _ Z.toBase).app V).toFunctor.obj
      (((chartScalingTheta (Z := Z) g).app V).toFunctor.obj w)) = w.snd :=
  rfl

/-- Computing the `a1OfX`-component of `chartScalingTheta` on points. -/
private lemma chartScalingTheta_fst {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    (((TauCeti.Stack.twoFiberProduct.fst _ Z.toBase).app V).toFunctor.obj
      (((chartScalingTheta (Z := Z) g).app V).toFunctor.obj w)) =
      ((chartScalingA (Z := Z) g).app V).toFunctor.obj w :=
  rfl



/-- Public restatement of the private unfolding of the first leg on points. -/
lemma chartScalingA_snd' {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    (((chartScalingA g).app V).toFunctor.obj w).snd = w.fst.snd :=
  chartScalingA_snd g w

/-- Public restatement of the private unfolding of the first leg on the first component. -/
lemma chartScalingA_fst' {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    (((chartScalingA g).app V).toFunctor.obj w).fst = chartScalingObj g w.fst :=
  chartScalingA_fst g w

/-- Computing the `Z`-component of the map of `chartScalingTheta` on morphisms. -/
private lemma chartScalingTheta_app_map_snd {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {w w' : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V}
    (h : w ⟶ w') :
    (((chartScalingTheta (Z := Z) g).app V).toFunctor.map h).snd = h.snd := by
  have h2 := TauCeti.Stack.twoFiberProduct.liftApp_map_snd
    (TauCeti.Stack.twoFiberProduct.snd (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} U ↘ U))
      (HodgeAtoms.schemeStackMap (𝟙 U))) Z.toBase
    (chartScalingA (Z := Z) g) (chartScalingZ (Z := Z) g) (chartScalingThetaIso (Z := Z) g) V h
  have h3 : ((chartScalingZ (Z := Z) g).app V).toFunctor.map h = h.snd :=
    CategoricalPullback.π₂_map _ _ h
  exact h2.trans h3


/-- Public restatement of the private unfolding of the `Z`-component of `chartScalingTheta`. -/
lemma chartScalingTheta_snd' {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    (((TauCeti.Stack.twoFiberProduct.snd _ Z.toBase).app V).toFunctor.obj
      (((chartScalingTheta (Z := Z) g).app V).toFunctor.obj w)) = w.snd :=
  chartScalingTheta_snd g w

/-- Public restatement of the private unfolding of the `a1OfX`-component of `chartScalingTheta`. -/
lemma chartScalingTheta_fst' {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (w : (actionDomain (schemeStack U) Z.X Z.toBase (HodgeAtoms.schemeStackMap g)).obj V) :
    (((TauCeti.Stack.twoFiberProduct.fst _ Z.toBase).app V).toFunctor.obj
      (((chartScalingTheta (Z := Z) g).app V).toFunctor.obj w)) =
      ((chartScalingA (Z := Z) g).app V).toFunctor.obj w :=
  chartScalingTheta_fst g w

end actionDomainMap2

/-!
# The scalar section and the change of the ground scheme

For `g : U ⟶ B` and a stack `Z` over `U`, inserting a scalar function `s : Γ(T, ⊤)` at a
test scheme `T` commutes with passing from the `B`-ground pointed contracting affine-line
action to the `U`-ground one: the scalar section at `T`, followed by the map of action
domains induced by the affine-line pullback, agrees up to isomorphism with the scalar
section at `T` over the ground `U`.
-/

section chartScalingScalarSection

variable {U' B' : Scheme.{0}} (φ : U' ⟶ B')

/-- The underlying scheme map of the affine-line point inserted by the scalar section over
a ground scheme map is the standard affine-line point on the image of the base map. -/
lemma schemeStackObj_scalarSection_fst_fst {Z' : StackOver.{0} U'} {T : Scheme.{0}}
    (s : Γ(T, ⊤)) (z : Z'.X.toSchPseudofunctor.obj ⟨op T⟩) :
    schemeStackObj (((scalarSectionOnTest Z'.toBase (HodgeAtoms.schemeStackMap φ) T s).obj z).fst.fst) =
      AffineSpace.homOfVector
        (schemeStackObj ((Z'.toBase.app ⟨op T⟩).toFunctor.obj z) ≫ φ)
        (fun _ : PUnit.{1} => s) := by
  show AffineSpace.homOfVector
      (schemeStackObj (((HodgeAtoms.schemeStackMap φ).app ⟨op T⟩).toFunctor.obj
        ((Z'.toBase.app ⟨op T⟩).toFunctor.obj z))) (fun _ : PUnit.{1} => s) = _
  rw [schemeStackObj_map]

end chartScalingScalarSection

section chartScalingObjScalarSection

variable {U B : Scheme.{0}} (g : U ⟶ B)
variable {Z : StackOver.{0} U}

/-- The underlying scheme map of the affine-line point inserted by the scalar section over
the ground map `g`, transported along the affine-line pullback, is the standard affine-line
point on the base map of the point of `Z`. -/
lemma chartScalingObj_scalarSection {T : Scheme.{0}} (s : Γ(T, ⊤))
    (z : Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    schemeStackObj (chartScalingObj g
        (((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s).obj z).fst)) =
      AffineSpace.homOfVector
        (schemeStackObj ((Z.toBase.app ⟨op T⟩).toFunctor.obj z))
        (fun _ : PUnit.{1} => s) := by
  rw [schemeStackObj_chartScalingObj']
  apply IsPullback.hom_ext (AffineSpace.isPullback_map (n := PUnit.{1}) g)
  · rw [IsPullback.lift_fst, homOfVector_comp_a1BaseChange]
    exact schemeStackObj_scalarSection_fst_fst g s z
  · rw [IsPullback.lift_snd, AffineSpace.homOfVector_over]
    rfl

end chartScalingObjScalarSection

section scalarSectionActionBaseIso

variable {U B : Scheme.{0}} (g : U ⟶ B)
variable {Z : StackOver.{0} U}

/-- The isomorphism on points underlying the scalar-section form of the change of the
ground scheme of the pointed contracting affine-line action. -/
def scalarSectionActionBaseIsoObj {T : Scheme.{0}} (s : Γ(T, ⊤))
    (z : Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s) ⋙
        ((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor).obj z ≅
      (scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap (𝟙 U)) T s).obj z := by
  have hL : CategoricalPullback.fst
        (((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s) ⋙
          ((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor).obj z) =
      ((chartScalingA (Z := Z) g).app ⟨op T⟩).toFunctor.obj
        ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s).obj z) := by
    show CategoricalPullback.fst
        (((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor.obj
          ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s).obj z)) = _
    exact chartScalingTheta_fst' g _
  have hLf : CategoricalPullback.fst (
        CategoricalPullback.fst
          (((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s) ⋙
            ((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor).obj z)) =
      chartScalingObj g
        (CategoricalPullback.fst
          ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s).obj z)) :=
    (congrArg CategoricalPullback.fst hL).trans (chartScalingA_fst' g _)
  have hLsnd : CategoricalPullback.snd (
        CategoricalPullback.fst
          (((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s) ⋙
            ((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor).obj z)) =
      (Z.toBase.app ⟨op T⟩).toFunctor.obj z :=
    (congrArg CategoricalPullback.snd hL).trans ((chartScalingA_snd' g _).trans rfl)
  let lineIso : CategoricalPullback.fst (
        CategoricalPullback.fst
          (((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s) ⋙
            ((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor).obj z)) ≅
      CategoricalPullback.fst (
        CategoricalPullback.fst
          ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap (𝟙 U)) T s).obj z)) :=
    schemeStackIsoOfObjEq (by
      rw [hLf, chartScalingObj_scalarSection]
      have hR := schemeStackObj_scalarSection_fst_fst (U' := U) (B' := U) (𝟙 U) s z
      rw [Category.comp_id] at hR
      exact hR.symm)
  let eZ : CategoricalPullback.snd (
        CategoricalPullback.fst
          (((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s) ⋙
            ((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor).obj z)) ≅
      CategoricalPullback.snd (
        CategoricalPullback.fst
          ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap (𝟙 U)) T s).obj z)) :=
    eqToIso (hLsnd.trans rfl)
  let a1Iso :=
    CategoricalPullback.mkIso lineIso eZ (Discrete.hom_eq (X := _) (Y := _))
  exact CategoricalPullback.mkIso a1Iso (Iso.refl z)
    (Discrete.hom_eq (X := _) (Y := _))

end scalarSectionActionBaseIso

section scalarSectionActionBaseIsoFunctor

variable {U B : Scheme.{0}} (g : U ⟶ B)
variable {Z : StackOver.{0} U}

/-- The scalar section at a test scheme commutes with the change of the ground scheme
of the pointed contracting affine-line action: inserting `s` on the `B`-ground domain and
then mapping into the `U`-ground domain is isomorphic to inserting `s` on the `U`-ground
domain. -/
def scalarSectionActionBaseIso {T : Scheme.{0}} (s : Γ(T, ⊤)) :
    (scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s) ⋙
        ((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor ≅
      scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap (𝟙 U)) T s :=
  NatIso.ofComponents (scalarSectionActionBaseIsoObj g s) (fun {X Y} f => by
    apply CategoricalPullback.hom_ext
    · apply CategoricalPullback.hom_ext
      · exact Discrete.hom_eq (X := _) (Y := _)
      · exact Discrete.hom_eq (X := _) (Y := _)
    · have h1 : ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s).map f).snd = f := rfl
      have h3 : ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap (𝟙 U)) T s).map f).snd = f := rfl
      have hE : ∀ z : Z.X.toSchPseudofunctor.obj ⟨op T⟩,
          (scalarSectionActionBaseIsoObj g s z).hom.snd = 𝟙 z := fun z => rfl
      have hL := chartScalingTheta_app_map_snd g
        ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s).map f)
      have key1 : (((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s) ⋙
            ((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor).map f ≫
            (scalarSectionActionBaseIsoObj g s Y).hom).snd = f := by
        have e1 : (((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s) ⋙
              ((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor).map f ≫
              (scalarSectionActionBaseIsoObj g s Y).hom).snd =
            (((chartScalingTheta (Z := Z) g).app ⟨op T⟩).toFunctor.map
              ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap g) T s).map f)).snd ≫
                (scalarSectionActionBaseIsoObj g s Y).hom.snd := by
          rw [Functor.comp_map]
          exact CategoricalPullback.comp_snd _ _
        rw [e1, hL, h1, hE Y]
        exact Category.comp_id f
      have key2 : ((scalarSectionActionBaseIsoObj g s X).hom ≫
            (scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap (𝟙 U)) T s).map f).snd = f := by
        have e2 : ((scalarSectionActionBaseIsoObj g s X).hom ≫
            (scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap (𝟙 U)) T s).map f).snd =
            (scalarSectionActionBaseIsoObj g s X).hom.snd ≫
              ((scalarSectionOnTest Z.toBase (HodgeAtoms.schemeStackMap (𝟙 U)) T s).map f).snd :=
          CategoricalPullback.comp_snd _ _
        rw [e2, hE X, h3]
        exact Category.id_comp f
      rw [key1, key2])

end scalarSectionActionBaseIsoFunctor
