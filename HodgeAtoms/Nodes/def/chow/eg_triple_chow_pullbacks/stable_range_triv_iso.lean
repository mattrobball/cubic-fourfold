module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_open_mixed
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

/-! # Trivializing a mixed-quotient bundle and its open part over the torsor

For stable pairs `a`, `b`, the scheme `E_ab` modelling the mixed quotient of the affine space
`V_b` along the torsor `U_a → B_a`, and its open part `Ω_ab` modelling the mixed quotient of the
open set `U_b ⊆ V_b`, become trivial after base change to `U_a`: `E_ab ×_{B_a} U_a ≅ V_b × U_a`
over `U_a`, matching the open parts.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

section Points

variable {S : Scheme.{u}} {V : Over S} {T T' : Scheme.{u}}

/-- The point of `V` named by an object of the slice extension of its functor of points. -/
private def egVpt (w : (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))).Fiber T) :
    T ⟶ V.left :=
  eqToHom w.2.symm ≫ w.1.fiber.down.as.left

private lemma egVpt_hom {w w' : (totalProj (Pseudofunctor.ofPresheaf.{u + 1}
    (yoneda.obj V))).Fiber T} (φ : w ⟶ w') : egVpt w = egVpt w' := by
  have h1 : w.1.fiber.down.as = φ.1.base ≫ w'.1.fiber.down.as := Discrete.eq_of_hom φ.1.fiber
  haveI : (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))).IsHomLift (𝟙 T) φ.1 :=
    φ.2
  have h2 : φ.1.base.left = eqToHom (w.2.trans w'.2.symm) := by
    have h3 := IsHomLift.fac'
      (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))) (𝟙 T) φ.1
    rw [Category.id_comp, eqToHom_trans] at h3
    exact h3
  unfold egVpt
  rw [h1]
  change eqToHom w.2.symm ≫ φ.1.base.left ≫ w'.1.fiber.down.as.left = _
  rw [h2]
  exact eqToHom_trans_assoc _ _ _

private lemma egVpt_map (g : T' ⟶ T)
    (w : (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))).Fiber T) :
    egVpt (((sliceExtension (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))).map
      g.op.toLoc).toFunctor.obj w) = g ≫ egVpt w := by
  obtain ⟨⟨⟨L, ⟨⟨⟩⟩, h⟩, ⟨⟨v⟩⟩⟩, hw⟩ := w
  change L = T at hw
  subst hw
  refine (Category.id_comp _).trans ?_
  refine Eq.trans ?_ (congrArg (g ≫ ·) (Category.id_comp v.left)).symm
  rfl

private lemma egVpt_ext {w w' : (totalProj (Pseudofunctor.ofPresheaf.{u + 1}
    (yoneda.obj V))).Fiber T} (h : egVpt w = egVpt w') : w = w' := by
  obtain ⟨⟨⟨L, ⟨⟨⟩⟩, a⟩, ⟨⟨v⟩⟩⟩, hw⟩ := w
  obtain ⟨⟨⟨L', ⟨⟨⟩⟩, a'⟩, ⟨⟨v'⟩⟩⟩, hw'⟩ := w'
  change L = T at hw
  change L' = T at hw'
  subst hw
  subst hw'
  have h' : v.left = v'.left :=
    (Category.id_comp v.left).symm.trans (h.trans (Category.id_comp v'.left))
  have ha : a = a' := (Over.w v).symm.trans ((congrArg (· ≫ V.hom) h').trans (Over.w v'))
  subst ha
  obtain rfl : v = v' := Over.OverMorphism.ext h'
  rfl

private lemma egVpt_base (w : (totalProj (Pseudofunctor.ofPresheaf.{u + 1}
    (yoneda.obj V))).Fiber T) : egVpt w ≫ V.hom = SliceExtension.g w := by
  obtain ⟨⟨⟨L, ⟨⟨⟩⟩, h⟩, ⟨⟨v⟩⟩⟩, hw⟩ := w
  change L = T at hw
  subst hw
  exact (congrArg (· ≫ V.hom) (Category.id_comp v.left)).trans (Over.w v)

private lemma egLift_over {U₀ Z : Over S} (eps : U₀ ⟶ V) (α : V ⟶ V) (h : T = Z.left)
    (v : Z ⟶ V) (p : T ⟶ V.left) (hp : eqToHom h ≫ v.left = p) :
    (∃ t : Z ⟶ U₀, t ≫ eps = v ≫ α) ↔ ∃ u' : T ⟶ U₀.left, u' ≫ eps.left = p ≫ α.left := by
  subst h
  subst hp
  rw [eqToHom_refl, Category.id_comp]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t.left, congrArg CommaMorphism.left ht⟩
  · rintro ⟨u', hu'⟩
    refine ⟨Over.homMk u' ?_, Over.OverMorphism.ext hu'⟩
    rw [← Over.w eps, reassoc_of% hu', Over.w α, Over.w v]

end Points

/-- Whether the value map of an object factors through `U₀` depends only on its isomorphism
class. -/
private lemma egFactor_iso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {FP : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (V : Over S) [ModObj G.X V]
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) FP)
    (hA : A.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {y y' : StackActionQuotientTotal G A} (n : y ≅ y') {U₀ : Over S} (eps : U₀ ⟶ V) :
    (∃ w : ((torsorTotalSpace G).obj y.base).X ⟶ U₀, w ≫ eps = (egValueMap G V A hA y).hom) ↔
      ∃ w : ((torsorTotalSpace G).obj y'.base).X ⟶ U₀,
        w ≫ eps = (egValueMap G V A hA y').hom := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨((torsorTotalSpace G).map n.inv.base).hom ≫ w, ?_⟩
    rw [Category.assoc, hw]
    exact (congrArg (fun k => k.hom) (egValueMap_hom G V A hA n.inv)).symm
  · rintro ⟨w, hw⟩
    refine ⟨((torsorTotalSpace G).map n.hom.base).hom ≫ w, ?_⟩
    rw [Category.assoc, hw]
    exact (congrArg (fun k => k.hom) (egValueMap_hom G V A hA n.hom)).symm


/-- A morphism of schemes which is bijective on points with values in every scheme, onto a
fibre product, is an isomorphism. -/
private lemma egIsIso_lift {W X Y Z : Scheme.{u}} (x : X ⟶ Z) (y : Y ⟶ Z) (f : W ⟶ X)
    (g : W ⟶ Y) (h : f ≫ x = g ≫ y)
    (inj : ∀ {T : Scheme.{u}} (z z' : T ⟶ W), z ≫ f = z' ≫ f → z ≫ g = z' ≫ g → z = z')
    (surj : ∀ {T : Scheme.{u}} (a : T ⟶ X) (b : T ⟶ Y), a ≫ x = b ≫ y →
      ∃ z : T ⟶ W, z ≫ f = a ∧ z ≫ g = b) :
    IsIso (pullback.lift f g h) := by
  obtain ⟨z, hf, hg⟩ := surj (pullback.fst x y) (pullback.snd x y) pullback.condition
  have h1 : z ≫ pullback.lift f g h = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hf, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, hg, Category.id_comp]
  refine ⟨⟨z, inj _ _ ?_ ?_, h1⟩⟩
  · rw [Category.assoc, hf, pullback.lift_fst, Category.id_comp]
  · rw [Category.assoc, hg, pullback.lift_snd, Category.id_comp]

/-- Base change to the torsor `U_a` trivializes the scheme model `E_ab` of the mixed quotient of
`V_b`: there is an isomorphism `E_ab ×_{B_a} U_a ≅ V_b ×_S U_a` over `U_a` carrying the preimage
of the open part `Ω_ab` onto the preimage of `U_b ⊆ V_b`. -/
theorem eg_open_pair_trivialization {K : Type u} [Field K] (t : ℕ)
    (v d : ℤ) (a b : EdidinGrahamStablePair (K := K) t v d)
    (E_ab Ω_ab : Scheme.{u})
    (π_Eab : E_ab ⟶ a.pair.quotient.left)
    (ι_Ω : Ω_ab ⟶ E_ab) [IsOpenImmersion ι_Ω]
    (X_Vb X_Ub : FppfSliceStack (Spec (CommRingCat.of K)))
    (A_Vb : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X_Vb.val)
    (A_Ub : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X_Ub.val)
    (hAVb : A_Vb.action =
      (@schemeActionPoints (Spec (CommRingCat.of K))
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          Spec (CommRingCat.of K)))
        b.pair.action ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (hAUb : letI := b.pair.action
      A_Ub.action =
      (@schemeActionPoints (Spec (CommRingCat.of K))
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        b.pair.openTorsor.E b.pair.openTorsor.act ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (t_V0 : StackInGroupoids.Hom (schemeStack E_ab)
      (stackActionMixedQuotient (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        X_Vb A_Vb a.pair.quotient a.pair.torsorObject).X)
    (t_U0 : StackInGroupoids.Hom (schemeStack Ω_ab)
      (stackActionMixedQuotient (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        X_Ub A_Ub a.pair.quotient a.pair.torsorObject).X)
    (ht_V0 : t_V0.IsFiberwiseEquiv)
    (ht_U0 : t_U0.IsFiberwiseEquiv)
    (ht_U0_j0 : letI := b.pair.action
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Ω_ab).toSchPseudofunctor)
        (G := (stackActionMixedQuotient (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
          X_Vb A_Vb a.pair.quotient a.pair.torsorObject).X.toSchPseudofunctor))
      (t_U0.vcomp (stackActionMixedQuotientMap (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        X_Ub A_Ub a.pair.quotient a.pair.torsorObject X_Vb A_Vb
        (eqToHom hAUb ≫
          @schemeActionMapStrongTrans (Spec (CommRingCat.of K))
            (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
            b.pair.openTorsor.E
            (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
              Spec (CommRingCat.of K)))
            b.pair.openTorsor.act b.pair.action
            b.pair.openTorsor.eps b.pair.openTorsor.isEquivariant ≫
          eqToHom hAVb.symm)).left)
      ((schemeStackMap ι_Ω).vcomp t_V0)))
    (ht_V0_Ba : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack E_ab).toSchPseudofunctor)
        (G := (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor))
      (t_V0.vcomp (stackActionMixedQuotientToBase (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        X_Vb A_Vb a.pair.quotient a.pair.torsorObject).left)
      (schemeStackMap π_Eab))) :
    letI := b.pair.action
    ∃ e : (pullback π_Eab a.pair.torsorObject.π.left : Scheme.{u}) ≅
        (pullback ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          Spec (CommRingCat.of K)) a.pair.torsorObject.E.hom : Scheme.{u}),
      e.hom ≫ pullback.snd ((AffineSpace (ULift.{u} (Fin b.pair.dimension))
          (Spec (CommRingCat.of K))) ↘ Spec (CommRingCat.of K)) a.pair.torsorObject.E.hom =
        pullback.snd π_Eab a.pair.torsorObject.π.left ∧
      e.hom.base '' ((pullback.fst π_Eab a.pair.torsorObject.π.left).base ⁻¹' Set.range ι_Ω) =
        (pullback.fst ((AffineSpace (ULift.{u} (Fin b.pair.dimension))
          (Spec (CommRingCat.of K))) ↘ Spec (CommRingCat.of K)) a.pair.torsorObject.E.hom).base ⁻¹'
          Set.range b.pair.openTorsor.eps.left := by
  letI := b.pair.action
  letI := b.pair.openTorsor.act
  haveI := b.pair.isOpen
  haveI := b.pair.openTorsor.isEquivariant
  let G := TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t))
  haveI : IsAffineHom G.X.hom := splitTorus_isAffineHom t
  haveI : Flat G.X.hom := splitTorus_flat t
  haveI : LocallyOfFinitePresentation G.X.hom := splitTorus_locallyOfFinitePresentation t
  let V : Over (Spec (CommRingCat.of K)) := Over.mk
    ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
      Spec (CommRingCat.of K))
  letI : ModObj G.X V := b.pair.action
  let U := b.pair.openTorsor.E
  letI : ModObj G.X U := b.pair.openTorsor.act
  let eps : U ⟶ V := b.pair.openTorsor.eps
  haveI : IsModHom G.X eps := b.pair.openTorsor.isEquivariant
  haveI : IsOpenImmersion eps.left := b.pair.isOpen
  let B := a.pair.quotient
  let P := a.pair.torsorObject
  have hXV : X_Vb.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V) := by
    obtain ⟨X', A', hX', hA', -⟩ := stackActionQuotient_ofScheme G V
    refine A_Vb.restrict.symm.trans (Eq.trans ?_ (A'.restrict.trans hX'))
    rw [hAVb, hA']
  obtain ⟨FV, hFV⟩ := X_Vb
  change FV = _ at hXV
  subst hXV
  obtain ⟨Φ, hΦ, full, ess, k, tt, hunit, ht, hmark⟩ :=
    stackActionQuotient_unit_isTwoCartesian_marked G ⟨_, hFV⟩ A_Vb
  obtain ⟨α, hα⟩ := egUnit_automorphism G V A_Vb hAVb Φ hΦ full ess
  obtain ⟨e, he, ⟨i, hi⟩, ⟨j, hj⟩⟩ :=
    stackActionMixedQuotient_trivializes_of_unit G ⟨_, hFV⟩ A_Vb B P k tt hunit ht
  let Y := StackOver.ofSlice (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)) hFV.1 hFV.2
  let BP := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map P.E.hom))
  let BB := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))
  let bp : StackOver.Hom BP BB := StackOver.Hom.mk' (schemeStackMap P.π.left)
    (fun T x => by
      change (pt (yoneda.obj P.E.left) x ≫ P.π.left) ≫ B.hom =
        pt (yoneda.obj P.E.left) x ≫ P.E.hom
      rw [Category.assoc, P.π.w])
  let m := stackActionMixedQuotientToBase G ⟨_, hFV⟩ A_Vb B P
  let p1 := pullback.fst π_Eab P.π.left
  let p2 := pullback.snd π_Eab P.π.left
  obtain ⟨θ0⟩ := ht_V0_Ba
  let q1 : (schemeStack (pullback π_Eab P.π.left)).toSchPseudofunctor ⟶
      (schemeStack E_ab).toSchPseudofunctor := schemeStackMap p1
  let q2 : (schemeStack (pullback π_Eab P.π.left)).toSchPseudofunctor ⟶
      (schemeStack P.E.left).toSchPseudofunctor := schemeStackMap p2
  let tV : (schemeStack E_ab).toSchPseudofunctor ⟶
      (stackActionMixedQuotient G ⟨_, hFV⟩ A_Vb B P).X.toSchPseudofunctor := t_V0
  let mL : (stackActionMixedQuotient G ⟨_, hFV⟩ A_Vb B P).X.toSchPseudofunctor ⟶
      BB.X.toSchPseudofunctor := m.left
  let πE : (schemeStack E_ab).toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor :=
    schemeStackMap π_Eab
  let πP : (schemeStack P.E.left).toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor :=
    schemeStackMap P.π.left
  let θ0' : tV ≫ mL ≅ πE := θ0
  have hsq : q1 ≫ πE = q2 ≫ πP := by
    change (schemeStackMap p1).vcomp (schemeStackMap π_Eab) =
      (schemeStackMap p2).vcomp (schemeStackMap P.π.left)
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, pullback.condition]
  let θ : (q1 ≫ tV) ≫ mL ≅ q2 ≫ πP :=
    α_ q1 tV mL ≪≫ Bicategory.whiskerLeftIso q1 θ0' ≪≫ eqToIso hsq
  let l := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} m.left bp.left
    (q1 ≫ tV) q2 θ
  let s := l.vcomp (e.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} Y.toBase BP.toBase))
  let pnt : ∀ {Z T : Scheme.{u}}, (T ⟶ Z) → (schemeStack Z).toSchPseudofunctor.obj ⟨op T⟩ :=
    fun z => ⟨⟨z⟩⟩
  let lz : ∀ {T : Scheme.{u}} (z : T ⟶ pullback π_Eab P.π.left),
      (StackOver.twoFibreProduct m bp).X.toSchPseudofunctor.obj ⟨op T⟩ :=
    fun {T} z => (l.app ⟨op T⟩).toFunctor.obj (pnt z)
  let yz : ∀ {T : Scheme.{u}} (_ : T ⟶ pullback π_Eab P.π.left),
      (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))).Fiber T :=
    fun {T} z => (s.app ⟨op T⟩).toFunctor.obj (pnt z)
  let f0 := egVpt (yz (𝟙 (pullback π_Eab P.π.left)))
  have key : ∀ {T : Scheme.{u}} (z : T ⟶ pullback π_Eab P.π.left), egVpt (yz z) = z ≫ f0 := by
    intro T z
    have n : yz (z ≫ 𝟙 _) ≅ ((sliceExtension (Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj V))).map z.op.toLoc).toFunctor.obj (yz (𝟙 _)) :=
      (Cat.Hom.toNatIso (s.naturality z.op.toLoc)).app (pnt (𝟙 _))
    rw [Category.comp_id] at n
    exact (egVpt_hom n.hom).trans (egVpt_map z _)
  have hE : ∀ (T : Scheme.{u}), ((e.app ⟨op T⟩).toFunctor).IsEquivalence := fun T => he (op T)
  have hsnd : ∀ {T : Scheme.{u}} (o : (StackOver.twoFibreProduct m bp).X.toSchPseudofunctor.obj
      ⟨op T⟩), Nonempty (((e.app ⟨op T⟩).toFunctor.obj o).snd ≅
        ((StackOver.twoFibreProductSnd m bp).left.app ⟨op T⟩).toFunctor.obj o) := by
    intro T o
    haveI := hi ⟨op T⟩
    exact ⟨(Cat.Hom.toNatIso (asIso (i.app ⟨op T⟩))).app o⟩
  have inj : ∀ {T : Scheme.{u}} (z z' : T ⟶ pullback π_Eab P.π.left),
      z ≫ f0 = z' ≫ f0 → z ≫ p2 = z' ≫ p2 → z = z' := by
    intro T z z' h1 h2
    have hy : yz z = yz z' := egVpt_ext (by rw [key, key, h1])
    obtain ⟨s1⟩ := hsnd (lz z)
    obtain ⟨s2⟩ := hsnd (lz z')
    have hr : (e.app ⟨op T⟩).toFunctor.obj (lz z) ≅ (e.app ⟨op T⟩).toFunctor.obj (lz z') := by
      refine CategoricalPullback.mkIso (eqToIso hy)
        (s1 ≪≫ eqToIso (show pnt (z ≫ p2) = pnt (z' ≫ p2) by rw [h2]) ≪≫ s2.symm) ?_
      apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim
    haveI := hE T
    have hl : lz z ≅ lz z' := (e.app ⟨op T⟩).toFunctor.preimageIso hr
    have hfst := (CategoricalPullback.π₁ _ _).mapIso hl
    haveI := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 ht_V0 T
    have h3 := (t_V0.app ⟨op T⟩).toFunctor.preimageIso
      (X := pnt (z ≫ p1)) (Y := pnt (z' ≫ p1)) hfst
    exact pullback.hom_ext (Discrete.eq_of_hom h3.hom) h2
  have surj : ∀ {T : Scheme.{u}} (v : T ⟶ V.left) (q : T ⟶ P.E.left), v ≫ V.hom = q ≫ P.E.hom →
      ∃ z : T ⟶ pullback π_Eab P.π.left, z ≫ f0 = v ∧ z ≫ p2 = q := by
    intro T v q hvq
    let wv : (totalProj (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))).Fiber T :=
      ⟨⟨Over.mk (v ≫ V.hom), ⟨⟨Over.homMk v rfl⟩⟩⟩, rfl⟩
    let r : (StackInGroupoids.twoFiberProduct Y.toBase BP.toBase).toSchPseudofunctor.obj
        ⟨op T⟩ :=
      { fst := wv
        snd := pnt q
        iso := eqToIso (by
          apply ULift.ext
          apply Discrete.ext
          exact hvq) }
    haveI := hE T
    let o := (e.app ⟨op T⟩).toFunctor.objPreimage r
    have ho : (e.app ⟨op T⟩).toFunctor.obj o ≅ r :=
      (e.app ⟨op T⟩).toFunctor.objObjPreimageIso r
    obtain ⟨s1⟩ := hsnd o
    have hosnd : ((StackOver.twoFibreProductSnd m bp).left.app ⟨op T⟩).toFunctor.obj o ≅ pnt q :=
      s1.symm ≪≫ (CategoricalPullback.π₂ _ _).mapIso ho
    haveI := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 ht_V0 T
    let x := (t_V0.app ⟨op T⟩).toFunctor.objPreimage o.fst
    have hx : (t_V0.app ⟨op T⟩).toFunctor.obj x ≅ o.fst :=
      (t_V0.app ⟨op T⟩).toFunctor.objObjPreimageIso o.fst
    have hbase : x.down.as ≫ π_Eab = q ≫ P.π.left := by
      have c1 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ0 ⟨op T⟩)).app x
      have c2 := c1.symm ≪≫ (m.left.app ⟨op T⟩).toFunctor.mapIso hx ≪≫ o.iso ≪≫
        (bp.left.app ⟨op T⟩).toFunctor.mapIso hosnd
      exact Discrete.eq_of_hom c2.hom
    let z : T ⟶ pullback π_Eab P.π.left := pullback.lift x.down.as q hbase
    have hz1 : z ≫ p1 = x.down.as := pullback.lift_fst _ _ _
    have hz2 : z ≫ p2 = q := pullback.lift_snd _ _ _
    have hl : lz z ≅ o := by
      refine CategoricalPullback.mkIso
        (eqToIso (show (t_V0.app ⟨op T⟩).toFunctor.obj (pnt (z ≫ p1)) =
          (t_V0.app ⟨op T⟩).toFunctor.obj x by rw [hz1]; rfl) ≪≫ hx)
        (eqToIso (show pnt (z ≫ p2) = pnt q by rw [hz2]) ≪≫ hosnd.symm) ?_
      apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim
    have hy : yz z ≅ wv := (CategoricalPullback.π₁ _ _).mapIso
      ((e.app ⟨op T⟩).toFunctor.mapIso hl ≪≫ ho)
    refine ⟨z, ?_, hz2⟩
    rw [← key]
    refine (egVpt_hom hy.hom).trans ?_
    change 𝟙 T ≫ v = v
    exact Category.id_comp v
  have hcond : f0 ≫ V.hom = p2 ≫ P.E.hom := by
    obtain ⟨s1⟩ := hsnd (lz (𝟙 _))
    have c1 := ((e.app ⟨op _⟩).toFunctor.obj (lz (𝟙 _))).iso ≪≫
      (BP.toBase.app ⟨op _⟩).toFunctor.mapIso s1
    have c2 := Discrete.eq_of_hom c1.hom
    refine (egVpt_base _).trans (c2.trans ?_)
    change (𝟙 _ ≫ p2) ≫ P.E.hom = p2 ≫ P.E.hom
    rw [Category.id_comp]
  haveI := egIsIso_lift V.hom P.E.hom f0 p2 hcond inj surj
  have hα1 : α.hom.left ≫ V.hom = V.hom := Over.w α.hom
  have hα2 : α.inv.left ≫ V.hom = V.hom := Over.w α.inv
  have hα3 : α.hom.left ≫ α.inv.left = 𝟙 _ := congrArg CommaMorphism.left α.hom_inv_id
  have hα4 : α.inv.left ≫ α.hom.left = 𝟙 _ := congrArg CommaMorphism.left α.inv_hom_id
  let β : pullback V.hom P.E.hom ≅ pullback V.hom P.E.hom :=
    { hom := pullback.lift (pullback.fst _ _ ≫ α.hom.left) (pullback.snd _ _)
        (by rw [Category.assoc, hα1, pullback.condition])
      inv := pullback.lift (pullback.fst _ _ ≫ α.inv.left) (pullback.snd _ _)
        (by rw [Category.assoc, hα2, pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext <;> simp [hα3]
      inv_hom_id := by
        apply pullback.hom_ext <;> simp [hα4] }
  let E := asIso (pullback.lift f0 p2 hcond) ≪≫ β
  have hE1 : E.hom ≫ pullback.fst V.hom P.E.hom = f0 ≫ α.hom.left := by
    simp [E, β]
  have hE2 : E.hom ≫ pullback.snd V.hom P.E.hom = p2 := by
    simp [E, β]
  have hopen : ∀ {T : Scheme.{u}} (z : T ⟶ pullback π_Eab P.π.left),
      (∃ t' : T ⟶ Ω_ab, t' ≫ ι_Ω = z ≫ p1) ↔
        ∃ u' : T ⟶ U.left, u' ≫ eps.left = z ≫ f0 ≫ α.hom.left := by
    intro T z
    obtain ⟨θ1⟩ := ht_U0_j0
    let f : A_Ub.action ⟶ A_Vb.action :=
      eqToHom hAUb ≫ schemeActionMapStrongTrans G eps ≫ eqToHom hAVb.symm
    let j0 := (stackActionMixedQuotientMap G X_Ub A_Ub B P ⟨_, hFV⟩ A_Vb f).left
    have ha : (∃ t' : T ⟶ Ω_ab, t' ≫ ι_Ω = z ≫ p1) ↔
        ∃ m' : (stackActionMixedQuotient G X_Ub A_Ub B P).X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((j0.app ⟨op T⟩).toFunctor.obj m' ≅
            (t_V0.app ⟨op T⟩).toFunctor.obj (pnt (z ≫ p1))) := by
      have c : ∀ y : (schemeStack Ω_ab).toSchPseudofunctor.obj ⟨op T⟩,
          (j0.app ⟨op T⟩).toFunctor.obj ((t_U0.app ⟨op T⟩).toFunctor.obj y) ≅
            (t_V0.app ⟨op T⟩).toFunctor.obj (pnt (y.down.as ≫ ι_Ω)) :=
        fun y => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ1 ⟨op T⟩)).app y
      constructor
      · rintro ⟨t', ht'⟩
        refine ⟨(t_U0.app ⟨op T⟩).toFunctor.obj (pnt t'), ⟨c (pnt t') ≪≫ eqToIso ?_⟩⟩
        change (t_V0.app ⟨op T⟩).toFunctor.obj (pnt (t' ≫ ι_Ω)) = _
        rw [ht']
      · rintro ⟨m', ⟨κ⟩⟩
        haveI := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 ht_U0 T
        haveI := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 ht_V0 T
        let y := (t_U0.app ⟨op T⟩).toFunctor.objPreimage m'
        refine ⟨y.down.as, ?_⟩
        have h3 := (t_V0.app ⟨op T⟩).toFunctor.preimageIso
          (X := pnt (y.down.as ≫ ι_Ω)) (Y := pnt (z ≫ p1))
          ((c y).symm ≪≫ (j0.app ⟨op T⟩).toFunctor.mapIso
            ((t_U0.app ⟨op T⟩).toFunctor.objObjPreimageIso m') ≪≫ κ)
        exact Discrete.eq_of_hom h3.hom
    rw [ha, egMixed_essImage G X_Ub ⟨_, hFV⟩ A_Ub A_Vb B P f T]
    haveI := hj ⟨op T⟩
    have jz := (Cat.Hom.toNatIso (asIso (j.app ⟨op T⟩))).app (lz z)
    refine Iff.trans (exists_congr fun q' =>
      (show _ ↔ Nonempty (((stackActionQuotientMap G X_Ub ⟨_, hFV⟩ A_Ub A_Vb f).left.app
          ⟨op T⟩).toFunctor.obj q' ≅ (k.app ⟨op T⟩).toFunctor.obj (yz z)) from
        ⟨fun ⟨a'⟩ => ⟨a' ≪≫ jz.symm⟩, fun ⟨a'⟩ => ⟨a' ≪≫ jz⟩⟩)) ?_
    refine (egQuotient_open_iff G V U eps ⟨_, hFV⟩ X_Ub A_Vb A_Ub hAVb hAUb f rfl T _).trans ?_
    obtain ⟨n⟩ := hmark T (yz z)
    refine (egFactor_iso G V A_Vb hAVb n eps).trans ?_
    refine (hα U eps (yz z).1.base (yz z).1.fiber.down.as).trans ?_
    rw [← Category.assoc]
    exact egLift_over eps α.hom (yz z).2.symm (yz z).1.fiber.down.as (z ≫ f0) (key z)
  refine ⟨E, hE2, ?_⟩
  have hsets : p1.base ⁻¹' Set.range ι_Ω = (f0 ≫ α.hom.left).base ⁻¹' Set.range eps.left := by
    have h1 : IsOpen (p1.base ⁻¹' Set.range ι_Ω) :=
      ι_Ω.isOpenEmbedding.isOpen_range.preimage p1.continuous
    have h2 : IsOpen ((f0 ≫ α.hom.left).base ⁻¹' Set.range eps.left) :=
      eps.left.isOpenEmbedding.isOpen_range.preimage (f0 ≫ α.hom.left).continuous
    ext w
    constructor
    · intro hw
      let O : (pullback π_Eab P.π.left).Opens := ⟨_, h1⟩
      have hr : Set.range (O.ι ≫ p1).base ⊆ Set.range ι_Ω.base := by
        rintro _ ⟨x, rfl⟩
        exact x.2
      obtain ⟨u', hu'⟩ := (hopen O.ι).1
        ⟨IsOpenImmersion.lift ι_Ω (O.ι ≫ p1) hr, IsOpenImmersion.lift_fac _ _ _⟩
      refine ⟨u'.base ⟨w, hw⟩, ?_⟩
      exact congrArg (fun φ : O.toScheme ⟶ V.left => φ.base ⟨w, hw⟩) hu'
    · intro hw
      let O : (pullback π_Eab P.π.left).Opens := ⟨_, h2⟩
      have hr : Set.range (O.ι ≫ f0 ≫ α.hom.left).base ⊆ Set.range eps.left.base := by
        rintro _ ⟨x, rfl⟩
        exact x.2
      obtain ⟨t', ht'⟩ := (hopen O.ι).2
        ⟨IsOpenImmersion.lift eps.left _ hr, IsOpenImmersion.lift_fac _ _ _⟩
      refine ⟨t'.base ⟨w, hw⟩, ?_⟩
      exact congrArg (fun φ : O.toScheme ⟶ E_ab => φ.base ⟨w, hw⟩) ht'
  change E.hom.base '' (p1.base ⁻¹' Set.range ι_Ω) =
    (pullback.fst V.hom P.E.hom).base ⁻¹' Set.range eps.left
  have hpre : (f0 ≫ α.hom.left).base ⁻¹' Set.range eps.left =
      E.hom.base ⁻¹' ((pullback.fst V.hom P.E.hom).base ⁻¹' Set.range eps.left) := by
    rw [← hE1]
    rfl
  rw [hsets, hpre]
  exact Set.image_preimage_eq _ ((Scheme.homeoOfIso E).surjective)

end HodgeAtoms.Stack
