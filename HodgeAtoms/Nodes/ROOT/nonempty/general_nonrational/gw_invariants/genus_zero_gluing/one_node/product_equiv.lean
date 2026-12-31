module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.pot_target_iso.data
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- **Products of equivalent stacks are equivalent.** Let `D` be a product of `A` and `B` and `D'` a product
of `A'` and `B'` over a scheme, and let `A ⟶ A'` and `B ⟶ B'` be equivalences. Two maps `q : Q ⟶ D` and
`q' : Q ⟶ D'` with isomorphic components differ by an equivalence `D ⟶ D'`. -/
theorem exists_equiv_of_products {S : Scheme.{0}} {Q D D' A B A' B' : StackOver S}
    {u : StackOver.Hom D A} {v : StackOver.Hom D B} (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    {u' : StackOver.Hom D' A'} {v' : StackOver.Hom D' B'}
    (uv' : IsTwoCartesian u'.left v'.left A'.toBase B'.toBase)
    (a : StackOver.Hom A A') (ha : a.left.IsFiberwiseEquiv)
    (b : StackOver.Hom B B') (hb : b.left.IsFiberwiseEquiv)
    (q : StackOver.Hom Q D) (q' : StackOver.Hom Q D')
    (hu : Nonempty (Cell(Q.X, A'.X; (q.left.vcomp u.left).vcomp a.left, q'.left.vcomp u'.left)))
    (hv : Nonempty (Cell(Q.X, B'.X; (q.left.vcomp v.left).vcomp b.left, q'.left.vcomp v'.left))) :
    ∃ w : StackOver.Hom D D', w.left.IsFiberwiseEquiv ∧
      Nonempty (Cell(Q.X, D'.X; q.left.vcomp w.left, q'.left)) := by
  have haS : a.left.vcomp A'.toBase = A.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    exact a.str_app T x
  have hbS : b.left.vcomp B'.toBase = B.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    exact b.str_app T x
  have huS : u.left.vcomp A.toBase = D.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    exact u.str_app T x
  have hvS : v.left.vcomp B.toBase = D.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    exact v.str_app T x
  have hu'S : u'.left.vcomp A'.toBase = D'.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    exact u'.str_app T x
  have hv'S : v'.left.vcomp B'.toBase = D'.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    exact v'.str_app T x
  have heqv_a : ∀ V, ((a.left.app V).toFunctor).IsEquivalence :=
    fun V => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 ha V.as.unop
  have heqv_b : ∀ V, ((b.left.app V).toFunctor).IsEquivalence :=
    fun V => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hb V.as.unop
  have h2 : IsTwoCartesian u.left (v.left.vcomp b.left) A.toBase B'.toBase :=
    isTwoCartesian_postcomp_left_of_equiv uv heqv_b hbS
  have h3 : IsTwoCartesian (u.left.vcomp a.left) (v.left.vcomp b.left)
      A'.toBase B'.toBase := by
    have h3' := isTwoCartesian_postcomp_left_of_equiv (isTwoCartesian_swap h2) heqv_a haS
    exact isTwoCartesian_swap h3'
  obtain ⟨e, he, ⟨i, hi⟩, ⟨j, hj⟩⟩ := exists_apex_equivalence_both_edges h3 uv'
  have jI : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.vcomp u'.left)
      (u.left.vcomp a.left) :=
    Pseudofunctor.StrongTrans.isoMk (fun U => asIso (j.app U)) (fun g => j.naturality g)
  have iI : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.vcomp v'.left)
      (v.left.vcomp b.left) :=
    Pseudofunctor.StrongTrans.isoMk (fun U => asIso (i.app U)) (fun g => i.naturality g)
  have heS : e.vcomp D'.toBase = D.toBase := by
    have iso1 := Bicategory.whiskerRightIso jI
      (show A'.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor from A'.toBase)
    rw [← strongTrans_vcomp_eq_comp, ← strongTrans_vcomp_eq_comp,
      strongTrans_vcomp_assoc, hu'S, strongTrans_vcomp_assoc, haS, huS] at iso1
    exact hom_schemeStack_eq_of_iso iso1
  obtain ⟨cell', hcell'⟩ := uv'.exists_lift_isEquivalence
  let lift' := TauCeti.Stack.twoFiberProduct.lift.{1, 0} A'.toBase B'.toBase
    u'.left v'.left cell'
  have hliftF : lift' ≫ TauCeti.Stack.twoFiberProduct.fst A'.toBase B'.toBase ≅
      u'.left :=
    TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _
  have hliftS : lift' ≫ TauCeti.Stack.twoFiberProduct.snd A'.toBase B'.toBase ≅
      v'.left :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _
  obtain ⟨huI⟩ := hu
  obtain ⟨hvI⟩ := hv
  have jI' : @Iso _ Pseudofunctor.StrongTrans.homCategory (e ≫ u'.left)
      (u.left ≫ a.left) := by
    simp only [← strongTrans_vcomp_eq_comp]
    exact jI
  have iI' : @Iso _ Pseudofunctor.StrongTrans.homCategory (e ≫ v'.left)
      (v.left ≫ b.left) := by
    simp only [← strongTrans_vcomp_eq_comp]
    exact iI
  have huI' : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((q.left ≫ u.left) ≫ a.left) (q'.left ≫ u'.left) := by
    simp only [← strongTrans_vcomp_eq_comp]
    exact huI
  have hvI' : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((q.left ≫ v.left) ≫ b.left) (q'.left ≫ v'.left) := by
    simp only [← strongTrans_vcomp_eq_comp]
    exact hvI
  have tailGen : ∀ {X Y Z W : SchPseudofunctor.{0}} (f : X ⟶ Y) (l : Y ⟶ Z)
      (r : Z ⟶ W) {p : Y ⟶ W},
      @Iso _ Pseudofunctor.StrongTrans.homCategory (l ≫ r) p →
      @Iso _ Pseudofunctor.StrongTrans.homCategory (f ≫ p) ((f ≫ l) ≫ r) :=
    fun f l r _ γ => Bicategory.whiskerLeftIso f γ.symm ≪≫ (α_ _ _ _).symm
  have tailα : @Iso _ Pseudofunctor.StrongTrans.homCategory (q'.left ≫ u'.left)
      ((q'.left ≫ lift') ≫
        (TauCeti.Stack.twoFiberProduct.fst A'.toBase B'.toBase)) :=
    tailGen q'.left lift' (TauCeti.Stack.twoFiberProduct.fst A'.toBase B'.toBase) hliftF
  have tailβ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q'.left ≫ v'.left)
      ((q'.left ≫ lift') ≫
        (TauCeti.Stack.twoFiberProduct.snd A'.toBase B'.toBase)) :=
    tailGen q'.left lift' (TauCeti.Stack.twoFiberProduct.snd A'.toBase B'.toBase) hliftS
  have αGen : ∀ {X Y Z W U T : SchPseudofunctor.{0}}
      (f : X ⟶ Y) (e0 : Y ⟶ Z) (l : Z ⟶ W) (r : W ⟶ T)
      {p : Z ⟶ T} (hl : @Iso _ Pseudofunctor.StrongTrans.homCategory (l ≫ r) p)
      {uu : Y ⟶ U} {aa : U ⟶ T}
      (hj : @Iso _ Pseudofunctor.StrongTrans.homCategory (e0 ≫ p) (uu ≫ aa))
      {f' : X ⟶ Z}
      (hu : @Iso _ Pseudofunctor.StrongTrans.homCategory ((f ≫ uu) ≫ aa) (f' ≫ p))
      (ht : @Iso _ Pseudofunctor.StrongTrans.homCategory (f' ≫ p) ((f' ≫ l) ≫ r)),
      @Iso _ Pseudofunctor.StrongTrans.homCategory (((f ≫ e0) ≫ l) ≫ r) ((f' ≫ l) ≫ r) :=
    fun f e0 l r _ hl _ _ hj _ hu ht =>
      (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso (f ≫ e0) hl ≪≫ (α_ _ _ _) ≪≫
        Bicategory.whiskerLeftIso f hj ≪≫ (α_ _ _ _).symm ≪≫ hu ≪≫ ht
  have α : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (((q.left ≫ e) ≫ lift') ≫
        (TauCeti.Stack.twoFiberProduct.fst A'.toBase B'.toBase))
      ((q'.left ≫ lift') ≫
        (TauCeti.Stack.twoFiberProduct.fst A'.toBase B'.toBase)) :=
    αGen q.left e lift' (TauCeti.Stack.twoFiberProduct.fst A'.toBase B'.toBase)
      hliftF jI' huI' tailα
  have β : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (((q.left ≫ e) ≫ lift') ≫
        (TauCeti.Stack.twoFiberProduct.snd A'.toBase B'.toBase))
      ((q'.left ≫ lift') ≫
        (TauCeti.Stack.twoFiberProduct.snd A'.toBase B'.toBase)) :=
    αGen q.left e lift' (TauCeti.Stack.twoFiberProduct.snd A'.toBase B'.toBase)
      hliftS iI' hvI' tailβ
  have isoPD := TauCeti.Stack.twoFiberProduct.isoMk A'.toBase B'.toBase α β (by
    ext X k
    exact Discrete.hom_eq)
  have hf : ∀ a₁, ((lift').app a₁).toFunctor.IsEquivalence :=
    fun a₁ => hcell' a₁.as
  let E := lift'.equivalenceOfIsEquivalence
  have cellGen : ∀ {X Y Z : SchPseudofunctor.{0}} (f : X ⟶ Y) (f' : X ⟶ Y) (l : Y ⟶ Z)
      (linv : Z ⟶ Y),
      @Iso _ Pseudofunctor.StrongTrans.homCategory (f ≫ l) (f' ≫ l) →
      @Iso _ Pseudofunctor.StrongTrans.homCategory (𝟙 Y) (l ≫ linv) →
      @Iso _ Pseudofunctor.StrongTrans.homCategory f f' :=
    fun f f' l linv hpd hunit =>
      (ρ_ _).symm ≪≫ Bicategory.whiskerLeftIso f hunit ≪≫ (α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso hpd linv ≪≫ (α_ _ _ _) ≪≫
        Bicategory.whiskerLeftIso f' hunit.symm ≪≫ (ρ_ _)
  have cellIso : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.left ≫ e) q'.left :=
    cellGen (q.left ≫ e) q'.left lift' E.inv isoPD E.unit
  refine ⟨StackOver.Hom.mk' e ?_, ?_, ?_⟩
  · intro T x
    exact congrArg (pt (yoneda.obj S))
      (congrArg (fun f => ((f.app (.mk (op T))).toFunctor.obj x)) heS)
  · exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 (fun T => he (op T))
  · refine ⟨?_⟩
    simp only [strongTrans_vcomp_eq_comp]
    exact cellIso

end HodgeAtoms.Stack
