module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_small_self_atlas_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_gt_fiber_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.FourierMukai.BaseChangeFunctor
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import StacksFrontier.AlgebraicGeometry.Curves.PrescribedLowCohomologyBaseChangeGeneral

/-!
# Pair coding of field sections over a separably closed extension

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_small_self_atlas_field_injection`
(Stacks Project, Criteria for Algebraic Stacks, Theorem Tag 06DC (bootstrap)): with the
fixed smooth surjective presentation on `B0` from `hrep0`, the representing space `F0`
of the presentation transport point lemma and a `B0`-small etale chart scheme `S` of
`F0` (smooth and surjective over `U'` by the chart lemma), a section of `R0` over
`Spec K` is coded over `Spec Ksep` by its two components and the pair of chart points
determined by one common lift of its isomorphism: if two sections have the same two
components over `K`, the same first chart point (chosen depending only on the first
component), and the same second chart point, then their base changes to `Ksep` agree.
The parent node closes by descent along `Spec Ksep ⟶ Spec K`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Transport and cancellation at a fixed chart: with `F0`, its equivalence `eq0` to the
2-fibre product, and an etale chart `(Ŝ, aS)` fixed, second chart points `w2of s` exist
(defining property carried internally through the equivalence transport) such that
equality of components, first chart points and second chart points implies equality of
base-changed sections over `Ksep`. -/
private theorem fieldPairCoding_transport_cancel
    (U' Ua : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u})) (hU' : B0.Contains U')
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (ha0 : ∀ (T : Scheme.{u}) (h : T ⟶ U'),
      𝒳.str ((a0.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U')) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from U')
    (y : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.obj)
    (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
    (hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj
        (y.obj W) =
      (StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
        (Limits.terminal.from U') a0 ha0).obj W)
    (F0 : (Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU')ᵒᵖ ⥤ Type u)
    (hF0 : Stacks.AlgebraicGeometry.IsAlgebraicSpace B0 U' hU' F0)
    (eq0 : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU'
          (Limits.terminal.from U')).hom)
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p
        y
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)))
      (Stacks.CategoryTheory.presheafOfCategories (F0 ⋙ typeToCat)).p)
    (Ŝ : Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU') (aS : yoneda.obj Ŝ ⟶ F0)
    (hsurjS : (CategoryTheory.MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : CategoryTheory.MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU')).presheaf aS)
    (hetS : (CategoryTheory.MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : CategoryTheory.MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU')).presheaf aS)
    (hSmŜ : Smooth Ŝ.hom.hom) (hSurjŜ : Surjective Ŝ.hom.hom)
    (R0 : SpaceRep a0 a0) :
    ∀ (K : Type u) [Field K] (Ksep : Type u) [Field Ksep] [IsSepClosed Ksep]
      (ι : K →+* Ksep) (hKsep : B0.Contains (Spec (.of Ksep))),
      ∃ w2of : (∀ s : R0.space.obj (Opposite.op (Spec (.of K))),
          Spec (.of Ksep) ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').obj Ŝ),
        ∀ (w1of : (Spec (.of K) ⟶ U') →
            (Spec (.of Ksep) ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').obj Ŝ))
          (s1 s2 : R0.space.obj (Opposite.op (Spec (.of K)))),
          (R0.objOf s1).fst.down.as = (R0.objOf s2).fst.down.as →
          (R0.objOf s1).snd.down.as = (R0.objOf s2).snd.down.as →
          w1of (R0.objOf s1).fst.down.as = w1of (R0.objOf s2).fst.down.as →
          w2of s1 = w2of s2 →
          R0.space.map (Spec.map (CommRingCat.ofHom ι)).op s1 =
            R0.space.map (Spec.map (CommRingCat.ofHom ι)).op s2 := by
  classical
  intro K _ Ksep _ _ ι hKsep
  set ψ : Spec (.of Ksep) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom ι) with hψdef
  set Sscheme : Scheme.{u} := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').obj Ŝ with hSdef
  set WKof : (Spec (.of K) ⟶ U') → Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU' :=
    fun f => Stacks.AlgebraicGeometry.siteObject B0 U' hU' hKsep (ψ ≫ f) with hWKof
  have hSiteHom (f : Spec (.of K) ⟶ U') : (WKof f).hom.hom = ψ ≫ f := by
    dsimp only [WKof]
    rfl
  -- Fixed first lift, depending only on the first component (model: parent field_injection).
  have hex1 : ∀ f1 : Spec (.of K) ⟶ U',
      ∃ w1 : Spec (.of Ksep) ⟶ Sscheme, w1 ≫ Ŝ.hom.hom = ψ ≫ f1 := by
    intro f1
    haveI : Smooth Ŝ.hom.hom := hSmŜ
    haveI : Surjective Ŝ.hom.hom := hSurjŜ
    haveI : Smooth (Limits.pullback.snd Ŝ.hom.hom (ψ ≫ f1)) :=
      Stacks.AlgebraicGeometry.smooth_baseChangeObj Ŝ.hom.hom (ψ ≫ f1)
    have hsurj : Surjective (Limits.pullback.snd Ŝ.hom.hom (ψ ≫ f1)) := inferInstance
    obtain ⟨x, -⟩ := hsurj.surj (𝟙 (Spec (.of Ksep)) default)
    haveI : Nonempty ↥(Limits.pullback Ŝ.hom.hom (ψ ≫ f1)) := ⟨x⟩
    obtain ⟨σ, hσ, -⟩ := Stacks.AlgebraicGeometry.exists_section_of_isSepClosed
      (Limits.pullback.snd Ŝ.hom.hom (ψ ≫ f1))
    refine ⟨σ ≫ Limits.pullback.fst Ŝ.hom.hom (ψ ≫ f1), ?_⟩
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hσ, Category.id_comp]
  choose w1fix hw1fix using hex1
  set w1overOf : ∀ f : Spec (.of K) ⟶ U', WKof f ⟶ Ŝ := fun f =>
    ⟨ObjectProperty.homMk (w1fix f), 𝟙 _, by
      show ObjectProperty.homMk (w1fix f) ≫ Ŝ.hom = (WKof f).hom ≫ 𝟙 _
      rw [Category.comp_id, ← ObjectProperty.homMk_eta Ŝ.hom, ← ObjectProperty.homMk_comp]
      exact congrArg ObjectProperty.homMk (hw1fix f)⟩ with hw1overOf
  set z1of : ∀ f : Spec (.of K) ⟶ U', F0.obj (op (WKof f)) :=
    fun f => aS.app (op (WKof f)) (w1overOf f) with hz1of
  set T1of : ∀ f : Spec (.of K) ⟶ U', Stacks.CategoryTheory.TwoFibreProductOver
      (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
      (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
      (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p
      y
      (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)) :=
    fun f => eq0.inv.functor.obj ⟨WKof f, Discrete.mk (z1of f)⟩ with hT1of
  have hT1x : ∀ f : Spec (.of K) ⟶ U', (T1of f).x = WKof f := fun f => by
    have hw := congrFun (congrArg Functor.obj eq0.inv.w)
      (⟨WKof f, Discrete.mk (z1of f)⟩ : (Stacks.CategoryTheory.presheafOfCategories (F0 ⋙ typeToCat)).obj)
    dsimp only [hT1of, Stacks.CategoryTheory.TwoFibreProductOver.fst, Functor.comp_obj] at hw
    exact hw
  set θ1of : ∀ f : Spec (.of K) ⟶ U', y.obj (WKof f) ≅
      (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)).obj (T1of f).y :=
    fun f => ⟨eqToHom (congrArg y.obj (hT1x f)).symm ≫ (T1of f).iso.hom,
      (T1of f).iso.inv ≫ eqToHom (congrArg y.obj (hT1x f)), by simp, by simp⟩ with hθ1of
  set WtermOf : Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU' → Stacks.AlgebraicGeometry.BigFppfOver B0 (⊤_ Scheme.{u}) hS0 :=
    fun W => (Over.map (ObjectProperty.homMk (Limits.terminal.from U') :
      B0.obj hU' ⟶ B0.obj hS0)).obj W with hWtermOf
  set Aof : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU',
      𝒳.X.toSchPseudofunctor.obj (.mk (op W.left.obj)) :=
    fun W => (a0.app (.mk (op W.left.obj))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W.left.obj ⟶ U')) from ⟨⟨W.hom.hom⟩⟩) with hAofdef
  have hAof : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU', 𝒳.str (Aof W) = (WtermOf W).hom.hom :=
    fun W => ha0 W.left.obj W.hom.hom
  have hyOf : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU', y.obj W =
      StacksBridge.toCatFiberedInGroupoidsObj B0 (⊤_ Scheme.{u}) hS0
        ⟨⟨WtermOf W, Aof W⟩, hAof W⟩ := by
    intro W
    rw [← StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
      (z := y.obj W)]
    apply congrArg (StacksBridge.toCatFiberedInGroupoidsObj B0 (⊤_ Scheme.{u}) hS0)
    rw [hylink W, StacksBridge.mrPointFunctor_obj]
  set Vterm : (Spec (.of K) ⟶ U') → Stacks.AlgebraicGeometry.BigFppfOver B0 (⊤_ Scheme.{u}) hS0 :=
    fun f => WtermOf (WKof f) with hVterm
  set A1of : ∀ f : Spec (.of K) ⟶ U',
      𝒳.X.toSchPseudofunctor.obj (.mk (op (WKof f).left.obj)) :=
    fun f => Aof (WKof f) with hA1of
  have hBof : ∀ f1 f2 : Spec (.of K) ⟶ U', 𝒳.str (A1of f2) = (Vterm f1).hom.hom :=
    fun f1 f2 => Subsingleton.elim _ _
  have hp𝒳eq : ∀ f1 f2 : Spec (.of K) ⟶ U',
      (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj (WKof f1) =
        (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj (WKof f2) := by
    intro f1 f2
    rw [hWKof]
    refine CostructuredArrow.obj_ext _ _ rfl ?_
    apply InducedCategory.Hom.ext
    simp only [Functor.id_map, eqToHom_refl, Over.map_obj_hom, Stacks.AlgebraicGeometry.siteObject, Over.mk_hom,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
      ObjectProperty.homMk_hom]
    exact (Category.id_comp ((ψ ≫ f2) ≫ Limits.terminal.from U')).trans
      ((Limits.terminal.comp_from (ψ ≫ f2)).trans
        (Limits.terminal.comp_from (ψ ≫ f1)).symm)
  /- Cancellation of a base equality on variable endpoints, before the concrete
  projection equality is substituted. -/
  have packCancel
      {b1 b2 : Stacks.AlgebraicGeometry.BigFppfOver B0 (⊤_ Scheme.{u}) hS0}
      (hb : b1 = b2)
      (A1 : 𝒳.X.toSchPseudofunctor.obj (.mk (op b1.left.obj)))
      (A2 : 𝒳.X.toSchPseudofunctor.obj (.mk (op b2.left.obj)))
      (hA : HEq A1 A2)
      (h1 : 𝒳.str A1 = b1.hom.hom)
      (h2 : 𝒳.str A2 = b2.hom.hom) :
      (⟨⟨b1, A1⟩, h1⟩ : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳) =
        ⟨⟨b2, A2⟩, h2⟩ := by
    cases hb
    obtain rfl := eq_of_heq hA
    rfl
  have hy2Of : ∀ f1 f2 : Spec (.of K) ⟶ U', y.obj (WKof f2) =
      StacksBridge.toCatFiberedInGroupoidsObj B0 (⊤_ Scheme.{u}) hS0
        ⟨⟨Vterm f1, A1of f2⟩, hBof f1 f2⟩ := by
    intro f1 f2
    rw [hyOf (WKof f2)]
    apply congrArg (StacksBridge.toCatFiberedInGroupoidsObj B0 (⊤_ Scheme.{u}) hS0)
    have hb : WtermOf (WKof f2) = Vterm f1 := by
      rw [hVterm, hWtermOf]
      exact hp𝒳eq f2 f1
    exact packCancel hb (Aof (WKof f2)) (A1of f2)
      (heq_of_eq (congrFun hA1of f2).symm) (hAof (WKof f2)) (hBof f1 f2)
  have hc1 : ∀ s : R0.space.obj (Opposite.op (Spec (.of K))),
      (R0.objOf (R0.space.map ψ.op s)).fst.down.as = ψ ≫ (R0.objOf s).fst.down.as ∧
      (R0.objOf (R0.space.map ψ.op s)).snd.down.as = ψ ≫ (R0.objOf s).snd.down.as := by
    intro s
    have hpt : R0.pointOf (R0.objOf (R0.space.map ψ.op s)) =
        R0.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 ψ.op).obj (R0.objOf s)) := by
      rw [R0.pointOf_objOf, R0.pointOf_restrict ψ.op (R0.objOf s), R0.pointOf_objOf]
    obtain ⟨e⟩ := (R0.pointOf_eq_iff).mp hpt
    constructor
    · rw [Discrete.eq_of_hom e.hom.fst]
      show (((schemeStack U').toSchPseudofunctor.map ψ.op.toLoc).toFunctor.obj
          (R0.objOf s).fst).down.as = ψ ≫ (R0.objOf s).fst.down.as
      generalize (R0.objOf s).fst = x
      obtain ⟨⟨m⟩⟩ := x
      rfl
    · rw [Discrete.eq_of_hom e.hom.snd]
      show (((schemeStack U').toSchPseudofunctor.map ψ.op.toLoc).toFunctor.obj
          (R0.objOf s).snd).down.as = ψ ≫ (R0.objOf s).snd.down.as
      generalize (R0.objOf s).snd = x
      obtain ⟨⟨m⟩⟩ := x
      rfl
  have objEq : ∀ {W : Scheme.{u}}
      {x1 x2 : (schemeStack W).toSchPseudofunctor.obj ⟨Opposite.op (Spec (.of Ksep))⟩},
      x1.down.as = x2.down.as → x1 = x2 := by
    intro W x1 x2 h
    obtain ⟨⟨m1⟩⟩ := x1
    obtain ⟨⟨m2⟩⟩ := x2
    cases h
    rfl
  set w2overOf : ∀ (f2 : Spec (.of K) ⟶ U') (w2 : Spec (.of Ksep) ⟶ Sscheme),
      w2 ≫ Ŝ.hom.hom = ψ ≫ f2 → (WKof f2 ⟶ Ŝ) := fun f2 w2 hw2 =>
    ⟨ObjectProperty.homMk w2, 𝟙 _, by
      show ObjectProperty.homMk w2 ≫ Ŝ.hom = (WKof f2).hom ≫ 𝟙 _
      rw [Category.comp_id, ← ObjectProperty.homMk_eta Ŝ.hom, ← ObjectProperty.homMk_comp]
      exact congrArg ObjectProperty.homMk hw2⟩ with hw2overOf
  -- Second lift: transport the fixed first lift through `eq0.inv`, compose with the
  -- base-changed section isomorphism, transport back through `eq0.hom`, lift via `aS`.
  have hw2exist : ∀ s : R0.space.obj (Opposite.op (Spec (.of K))),
      ∃ w2 : Spec (.of Ksep) ⟶ Sscheme,
      ∃ hw2 : w2 ≫ Ŝ.hom.hom = ψ ≫ (R0.objOf s).snd.down.as,
      ∃ σ : y.obj (WKof (R0.objOf s).fst.down.as) ≅ y.obj (WKof (R0.objOf s).snd.down.as),
      ∃ φ : StacksBridge.toCatFiberedInGroupoidsObj B0 (⊤_ Scheme.{u}) hS0
            ⟨⟨Vterm (R0.objOf s).fst.down.as, A1of (R0.objOf s).fst.down.as⟩,
              hAof (WKof (R0.objOf s).fst.down.as)⟩ ⟶
          StacksBridge.toCatFiberedInGroupoidsObj B0 (⊤_ Scheme.{u}) hS0
            ⟨⟨Vterm (R0.objOf s).fst.down.as, A1of (R0.objOf s).snd.down.as⟩,
              hBof (R0.objOf s).fst.down.as (R0.objOf s).snd.down.as⟩,
      ∃ i : A1of (R0.objOf s).fst.down.as ≅ A1of (R0.objOf s).snd.down.as,
      ∃ e1 : (R0.objOf (R0.space.map ψ.op s)).fst =
          (show ULift.{u + 1} (Discrete (Spec (.of Ksep) ⟶ U')) from
            ⟨⟨ψ ≫ (R0.objOf s).fst.down.as⟩⟩),
      ∃ e2 : (R0.objOf (R0.space.map ψ.op s)).snd =
          (show ULift.{u + 1} (Discrete (Spec (.of Ksep) ⟶ U')) from
            ⟨⟨ψ ≫ (R0.objOf s).snd.down.as⟩⟩),
        σ.hom = eqToHom (hyOf (WKof (R0.objOf s).fst.down.as)) ≫ φ ≫
            eqToHom (hy2Of (R0.objOf s).fst.down.as (R0.objOf s).snd.down.as).symm ∧
        φ = (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳).preimage
            (eqToHom (StacksBridge.toCatFiberedInGroupoidsToObj_obj B0 (⊤_ Scheme.{u}) hS0
                ⟨⟨Vterm (R0.objOf s).fst.down.as, A1of (R0.objOf s).fst.down.as⟩,
                  hAof (WKof (R0.objOf s).fst.down.as)⟩) ≫
              (⟨𝟙 (Vterm (R0.objOf s).fst.down.as),
                i.hom ≫ (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId
                  (.mk (op (Vterm (R0.objOf s).fst.down.as).left.obj)))).inv.app
                  (A1of (R0.objOf s).snd.down.as)⟩ :
                StacksBridge.ToBigFppfHom
                  (⟨⟨Vterm (R0.objOf s).fst.down.as, A1of (R0.objOf s).fst.down.as⟩,
                    hAof (WKof (R0.objOf s).fst.down.as)⟩ :
                    StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳)
                  (⟨⟨Vterm (R0.objOf s).fst.down.as, A1of (R0.objOf s).snd.down.as⟩,
                    hBof (R0.objOf s).fst.down.as (R0.objOf s).snd.down.as⟩ :
                    StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳)) ≫
              eqToHom (StacksBridge.toCatFiberedInGroupoidsToObj_obj B0 (⊤_ Scheme.{u}) hS0
                ⟨⟨Vterm (R0.objOf s).fst.down.as, A1of (R0.objOf s).snd.down.as⟩,
                  hBof (R0.objOf s).fst.down.as (R0.objOf s).snd.down.as⟩).symm) ∧
        i = (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e1)).symm ≪≫
              (R0.objOf (R0.space.map ψ.op s)).iso ≪≫
            eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e2) ∧
      ∃ S : Stacks.CategoryTheory.TwoFibreProductOver
          (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
          (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p
          y
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)),
        ∃ hSx : S.x = WKof (R0.objOf s).snd.down.as,
        ∃ hSy : S.y = (T1of (R0.objOf s).fst.down.as).y,
          S.iso = eqToIso (congrArg y.obj hSx) ≪≫ σ.symm ≪≫ θ1of (R0.objOf s).fst.down.as ≪≫
              (eqToIso (congrArg (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)).obj hSy)).symm ∧
        ∃ hSbase : (eq0.hom.functor.obj S).base = WKof (R0.objOf s).snd.down.as,
          aS.app (op (WKof (R0.objOf s).snd.down.as))
              (w2overOf (R0.objOf s).snd.down.as w2 hw2) =
            Stacks.CategoryTheory.PresheafOfCategories.elementOf F0 hSbase := by
    intro s
    set f1 : Spec (.of K) ⟶ U' := (R0.objOf s).fst.down.as with hf1def
    set f2 : Spec (.of K) ⟶ U' := (R0.objOf s).snd.down.as with hf2def
    set c1 := R0.objOf (R0.space.map ψ.op s) with hc1def
    obtain ⟨hc1fst, hc1snd⟩ := hc1 s
    set e1 : c1.fst = (show ULift.{u + 1} (Discrete (Spec (.of Ksep) ⟶ U')) from
      ⟨⟨ψ ≫ f1⟩⟩) := objEq hc1fst with he1
    set e2 : c1.snd = (show ULift.{u + 1} (Discrete (Spec (.of Ksep) ⟶ U')) from
      ⟨⟨ψ ≫ f2⟩⟩) := objEq hc1snd with he2
    set i : A1of f1 ≅ A1of f2 :=
      (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e1)).symm ≪≫ c1.iso ≪≫
        eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e2) with hi
    obtain ⟨φ, ψm, hφψ, hψφ, hφlift, hψlift, hφeq, hψeq⟩ :=
      (StacksBridge.gt_fiberIso_iff B0 (⊤_ Scheme.{u}) hS0 𝒳 (Vterm f1) (A1of f1) (A1of f2)
        (hAof (WKof f1)) (hBof f1 f2)).1 i
    have hcancel : ∀ {a b : (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.obj}
        (h : a = b), eqToHom h.symm ≫ eqToHom h = 𝟙 b := by
      intro a b h
      cases h
      simp
    have hcancel2 : ∀ {a b : (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.obj}
        (h : a = b), eqToHom h ≫ eqToHom h.symm = 𝟙 a := by
      intro a b h
      cases h
      simp
    set σ : y.obj (WKof f1) ≅ y.obj (WKof f2) :=
      ⟨eqToHom (hyOf (WKof f1)) ≫ φ ≫ eqToHom (hy2Of f1 f2).symm,
       eqToHom (hy2Of f1 f2) ≫ ψm ≫ eqToHom (hyOf (WKof f1)).symm, by
        simp only [Category.assoc]
        rw [← Category.assoc (eqToHom (hy2Of f1 f2).symm) (eqToHom (hy2Of f1 f2))
            (ψm ≫ eqToHom (hyOf (WKof f1)).symm),
          hcancel (hy2Of f1 f2), Category.id_comp,
          ← Category.assoc φ ψm (eqToHom (hyOf (WKof f1)).symm), hφψ, Category.id_comp,
          hcancel2 (hyOf (WKof f1))],
       by
        simp only [Category.assoc]
        rw [← Category.assoc (eqToHom (hyOf (WKof f1)).symm) (eqToHom (hyOf (WKof f1)))
            (φ ≫ eqToHom (hy2Of f1 f2).symm),
          hcancel (hyOf (WKof f1)), Category.id_comp,
          ← Category.assoc ψm φ (eqToHom (hy2Of f1 f2).symm), hψφ, Category.id_comp,
          hcancel2 (hy2Of f1 f2)]⟩ with hσdef
    set Sobj : Stacks.CategoryTheory.TwoFibreProductOver
        (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p
        y
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)) :=
      ⟨(Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj (WKof f2),
       WKof f2, (T1of f1).y, rfl,
       (T1of f1).hy.trans ((T1of f1).hx.symm.trans
         ((congrArg _ (hT1x f1)).trans (hp𝒳eq f1 f2))),
       σ.symm ≪≫ θ1of f1, by
        haveI := hψlift
        have h1 := IsHomLift.fac' (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p
          (𝟙 (Vterm f1)) ψm
        haveI := (T1of f1).vertical
        have h2 := IsHomLift.fac' (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p
          (𝟙 (T1of f1).base) (T1of f1).iso.hom
        refine IsHomLift.of_fac' _ _ _ ?_ ?_ ?_
        · exact Functor.congr_obj hy (WKof f2)
        · have hw : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)) ⋙
              (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p =
              (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p := by
            rw [← StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B0 (⊤_ Scheme.{u}) hS0 𝒳,
              ← Functor.assoc,
              StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj
                B0 (⊤_ Scheme.{u}) hS0 pOver,
              Functor.assoc,
              StacksBridge.toBigFppfFunctor_comp_proj B0 (⊤_ Scheme.{u}) hS0 pOver,
              StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))]
          exact (Functor.congr_obj hw (T1of f1).y).trans
            ((T1of f1).hy.trans ((T1of f1).hx.symm.trans
              ((congrArg _ (hT1x f1)).trans (hp𝒳eq f1 f2))))
        · simp only [hσdef, hθ1of, Iso.trans_hom, Iso.symm_hom, Functor.map_comp, eqToHom_map, h1, h2,
            Category.id_comp, Category.comp_id, eqToHom_trans, Category.assoc]⟩ with hSobj
    set hSbase : (eq0.hom.functor.obj Sobj).base = WKof f2 :=
      Functor.congr_obj eq0.hom.w Sobj with hhSbase
    set z2 : F0.obj (op (WKof f2)) := Stacks.CategoryTheory.PresheafOfCategories.elementOf F0 hSbase with hz2
    set t : yoneda.obj (WKof f2) ⟶ F0 := yonedaEquiv.symm z2 with ht
    set hrep : yoneda.relativelyRepresentable aS := MorphismProperty.relative.rep hsurjS with hrepdef
    set PB := hrep.pullback t with hPB
    set sndPB := hrep.snd t with hsndPB
    set fstPB := hrep.fst' t with hfstPB
    have hpb : IsPullback (yoneda.map fstPB) (yoneda.map sndPB) aS t := hrep.isPullback' t
    have hetPB : Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').map sndPB) :=
      hetS.property t _ _ (hrep.isPullback t)
    have hsurjPB : Surjective ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').map sndPB) :=
      hsurjS.property t _ _ (hrep.isPullback t)
    haveI : Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').map sndPB) := hetPB
    obtain ⟨x, -⟩ := hsurjPB.surj (𝟙 (Spec (.of Ksep)) default)
    haveI : Nonempty ↥((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').obj PB) := ⟨x⟩
    obtain ⟨σsec, hσsec, -⟩ :=
      Stacks.AlgebraicGeometry.exists_section_of_isSepClosed ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').map sndPB)
    set σover : WKof f2 ⟶ PB :=
      ⟨ObjectProperty.homMk σsec, 𝟙 _, by
        show ObjectProperty.homMk σsec ≫ PB.hom = (WKof f2).hom ≫ 𝟙 _
        rw [Category.comp_id, ← ObjectProperty.homMk_eta PB.hom,
          ← ObjectProperty.homMk_eta (WKof f2).hom, ← ObjectProperty.homMk_comp]
        refine congrArg ObjectProperty.homMk ?_
        show σsec ≫ PB.hom.hom = ψ ≫ f2
        rw [← sndPB.w]
        show σsec ≫ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').map sndPB ≫ (WKof f2).hom.hom) = ψ ≫ f2
        rw [← Category.assoc, hσsec, Category.id_comp]
        exact hSiteHom f2⟩ with hσover
    set w2over : WKof f2 ⟶ Ŝ := σover ≫ fstPB with hw2over
    set w2 : Spec (.of Ksep) ⟶ Sscheme := w2over.left.hom with hw2def
    have hw2 : w2 ≫ Ŝ.hom.hom = ψ ≫ f2 := by
      rw [hw2def, ← ObjectProperty.FullSubcategory.comp_hom, w2over.w]
      exact hSiteHom f2
    have hσsnd : σover ≫ sndPB = 𝟙 (WKof f2) := by
      ext
      show σsec ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').map sndPB = 𝟙 (Spec (.of Ksep))
      exact hσsec
    have haS : aS.app (op (WKof f2)) (w2overOf f2 w2 hw2) = z2 := by
      have hw2over_eq : w2overOf f2 w2 hw2 = w2over := by
        ext
        rfl
      rw [hw2over_eq]
      have step1 : aS.app (op (WKof f2)) w2over = yonedaEquiv (yoneda.map w2over ≫ aS) := by
        simp [yonedaEquiv, yoneda_map_app]
      have step2 : yoneda.map w2over ≫ aS = yonedaEquiv.symm z2 := by
        calc yoneda.map w2over ≫ aS
            = yoneda.map σover ≫ (yoneda.map fstPB ≫ aS) := by
              simp only [hw2over, yoneda.map_comp, Category.assoc]
          _ = yoneda.map σover ≫ (yoneda.map sndPB ≫ t) := by rw [hpb.w]
          _ = yoneda.map (σover ≫ sndPB) ≫ t := by
              simp only [yoneda.map_comp, Category.assoc]
          _ = t := by rw [hσsnd, yoneda.map_id, Category.id_comp]
      rw [step1, step2]
      exact Equiv.apply_symm_apply _ _
    refine ⟨w2, hw2, σ, φ, i, e1, e2, rfl, hφeq, rfl, Sobj, rfl, rfl, ?_, hSbase, haS⟩
    dsimp only [Sobj]
    simp only [eqToIso_refl, Iso.refl_symm, Iso.trans_refl, Iso.refl_trans]
  choose w2of hw2pack using hw2exist
  refine ⟨w2of, ?_⟩
  intro w1of s1 s2 hf1 hf2 hw1eq hw2eq
  obtain ⟨hw2_1, σ1, φ1, i1, e1_1, e2_1, hσ1, hφ1, hi1, S1, hS1x, hS1y, hS1iso, hS1base, haS1⟩ :=
    hw2pack s1
  have d2 := hw2pack s2
  revert d2 hf1 hf2
  generalize (R0.objOf s2).fst.down.as = f1b
  generalize (R0.objOf s2).snd.down.as = f2b
  intro hf1 hf2 d2
  subst hf1
  subst hf2
  obtain ⟨hw2_2, σ2, φ2, i2, e1_2, e2_2, hσ2, hφ2, hi2, S2, hS2x, hS2y, hS2iso, hS2base, haS2⟩ := d2
  have hw2over_eq : w2overOf ((R0.objOf s1).snd.down.as) (w2of s1) hw2_1 =
      w2overOf ((R0.objOf s1).snd.down.as) (w2of s2) hw2_2 := by
    ext
    show w2of s1 = w2of s2
    exact hw2eq
  have hobj : eq0.hom.functor.obj S1 = eq0.hom.functor.obj S2 := by
    apply Stacks.CategoryTheory.PresheafOfCategories.obj_eq_of_elementOf_eq hS1base hS2base
    rw [← haS1, ← haS2, hw2over_eq]
  set T0 := eq0.inv.functor.obj (eq0.hom.functor.obj S1) with hT0
  set B1 : S1 ≅ T0 := asIso (eq0.unitIso.hom.app S1) with hB1
  set B2 : S2 ≅ T0 := asIso (eq0.unitIso.hom.app S2) ≪≫
    (eqToIso (congrArg eq0.inv.functor.obj hobj)).symm with hB2
  set β1iso : S1.y ≅ T0.y := ⟨B1.hom.b, B1.inv.b,
    by rw [← Stacks.CategoryTheory.TwoFibreProductOver.comp_b, ← Stacks.CategoryTheory.TwoFibreProductOver.id_b, Iso.hom_inv_id],
    by rw [← Stacks.CategoryTheory.TwoFibreProductOver.comp_b, ← Stacks.CategoryTheory.TwoFibreProductOver.id_b, Iso.inv_hom_id]⟩ with hβ1def
  set β2iso : S2.y ≅ T0.y := ⟨B2.hom.b, B2.inv.b,
    by rw [← Stacks.CategoryTheory.TwoFibreProductOver.comp_b, ← Stacks.CategoryTheory.TwoFibreProductOver.id_b, Iso.hom_inv_id],
    by rw [← Stacks.CategoryTheory.TwoFibreProductOver.comp_b, ← Stacks.CategoryTheory.TwoFibreProductOver.id_b, Iso.inv_hom_id]⟩ with hβ2def
  have hSy12 : S1.y = S2.y := hS1y.trans hS2y.symm
  let G0 := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
    (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
  let FST := Stacks.CategoryTheory.TwoFibreProductOver.fst
    (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
    (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
    (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p y G0
  let TF := Stacks.CategoryTheory.TwoFibreProductOver
    (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
    (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
    (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p y G0
  have hαBase : ∀ {S T : TF} (u : S ⟶ T) (f : FST.obj S ⟶ FST.obj T),
      FST.IsHomLift f u → (∃ e0, f = eqToHom e0) → ∃ eα, u.a = eqToHom eα := by
    intro S T u f hu hf
    obtain ⟨e0, rfl⟩ := hf
    haveI := hu
    refine ⟨e0, ?_⟩
    have h := IsHomLift.fac' FST (eqToHom e0) u
    dsimp only [FST] at h
    rw [Stacks.CategoryTheory.TwoFibreProductOver.fst_map] at h
    simp only [eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id,
      Category.assoc] at h
    exact h
  have hbBase : ∀ {S T : TF} (u : S ⟶ T) (f : FST.obj S ⟶ FST.obj T),
      FST.IsHomLift f u → (∃ e0, f = eqToHom e0) →
      ∃ e : ((StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj S.y).base =
        ((StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj T.y).base,
        ((StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map u.b).base =
          eqToHom e := by
    intro S T u f hu hf
    obtain ⟨eα, hα⟩ := hαBase u f hu hf
    let pX := Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom
    let pY := (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
    let Tobj := StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))
    have hhbase : u.hbase =
        eqToHom S.hx.symm ≫ pX.map (eqToHom eα) ≫ eqToHom T.hx := by
      rw [u.hbase_eq, hα, eqToHom_map]
    haveI := u.hb
    have hmap : (Tobj.map u.b).base =
        eqToHom ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B0 (⊤_ Scheme.{u}) hS0
            S.y).symm.trans
          ((IsHomLift.domain_eq pY u.hbase u.b).trans
            ((S.hx.symm.trans ((congrArg pX.obj eα).trans T.hx)).trans
              ((IsHomLift.codomain_eq pY u.hbase u.b).symm.trans
                (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B0 (⊤_ Scheme.{u}) hS0
                  T.y))))) := by
      rw [StacksBridge.toCatFiberedInGroupoidsToObj_map_base,
        IsHomLift.fac' pY u.hbase u.b]
      simp only [hhbase, eqToHom_map, eqToHom_trans, Category.assoc]
    exact ⟨_, hmap⟩
  have hB2inv_eq : B2.inv =
      (eqToIso (congrArg eq0.inv.functor.obj hobj)).hom ≫ eq0.unitIso.inv.app S2 := by
    rw [hB2]
    simp only [Iso.trans_inv, Iso.symm_inv, asIso_inv]
    rw [IsIso.inv_eq_of_hom_inv_id (eq0.unitIso.hom_inv_id_app S2)]
  haveI hB2invFac : FST.IsHomLift
      (eqToHom (congrArg FST.obj (congrArg eq0.inv.functor.obj hobj)))
      (eqToIso (congrArg eq0.inv.functor.obj hobj)).hom := by
    refine IsHomLift.of_fac' _ _ _ rfl rfl ?_
    dsimp only [FST]
    simp only [Stacks.CategoryTheory.TwoFibreProductOver.fst_obj, Stacks.CategoryTheory.TwoFibreProductOver.fst_map, eqToIso.hom,
      eqToIso.inv, Stacks.CategoryTheory.TwoFibreProductOver.eqToHom_a, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    first | rfl | exact congrArg eqToHom (Subsingleton.elim _ _)
  haveI hB2invUnit := eq0.isHomLift_unitIso_inv_app S2
  have eFwd : FST.obj T0 = FST.obj (eq0.inv.functor.obj (eq0.hom.functor.obj S2)) :=
    congrArg FST.obj (congrArg eq0.inv.functor.obj hobj)
  have eBwd : FST.obj (eq0.inv.functor.obj (eq0.hom.functor.obj S2)) = FST.obj T0 :=
    congrArg FST.obj (congrArg eq0.inv.functor.obj hobj).symm
  have hMid : FST.obj (eq0.inv.functor.obj (eq0.hom.functor.obj S2)) = FST.obj S2 :=
    IsHomLift.domain_eq FST (𝟙 (FST.obj S2)) (eq0.unitIso.inv.app S2)
  have hT0S2 : FST.obj T0 = FST.obj S2 := eFwd.trans hMid
  have hS2T0 : FST.obj S2 = FST.obj T0 := hMid.symm.trans eBwd
  have hB2hom_eq : B2.hom =
      eq0.unitIso.hom.app S2 ≫ (eqToIso (congrArg eq0.inv.functor.obj hobj)).inv := by
    rw [hB2]
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom]
  haveI hB2homFac : FST.IsHomLift
      (eqToHom (congrArg FST.obj (congrArg eq0.inv.functor.obj hobj).symm))
      (eqToIso (congrArg eq0.inv.functor.obj hobj)).inv := by
    refine IsHomLift.of_fac' _ _ _ rfl rfl ?_
    dsimp only [FST]
    simp only [Stacks.CategoryTheory.TwoFibreProductOver.fst_obj, Stacks.CategoryTheory.TwoFibreProductOver.fst_map, eqToIso.hom,
      eqToIso.inv, Stacks.CategoryTheory.TwoFibreProductOver.eqToHom_a, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    first | rfl | exact congrArg eqToHom (Subsingleton.elim _ _)
  haveI hB2homUnit := eq0.isHomLift_unitIso_hom_app S2
  have hLiftB2inv : FST.IsHomLift (eqToHom hT0S2) B2.inv := by
    haveI hExt : FST.IsHomLift (eqToHom eFwd ≫ eqToHom hMid)
        (eqToIso (congrArg eq0.inv.functor.obj hobj)).hom :=
      IsHomLift.lift_comp_eqToHom FST (eqToHom eFwd)
        ((eqToIso (congrArg eq0.inv.functor.obj hobj)).hom) hMid
    rw [hB2inv_eq, ← eqToHom_trans eFwd hMid]
    exact IsHomLift.comp_lift_id_right' FST (eqToHom eFwd ≫ eqToHom hMid)
      ((eqToIso (congrArg eq0.inv.functor.obj hobj)).hom)
      (FST.obj S2) (eq0.unitIso.inv.app S2)
  have hLiftB2hom : FST.IsHomLift (eqToHom hS2T0) B2.hom := by
    haveI hExt : FST.IsHomLift (eqToHom hMid.symm ≫ eqToHom eBwd)
        (eqToIso (congrArg eq0.inv.functor.obj hobj)).inv :=
      IsHomLift.lift_eqToHom_comp FST (eqToHom eBwd)
        ((eqToIso (congrArg eq0.inv.functor.obj hobj)).inv) hMid.symm
    rw [hB2hom_eq, ← eqToHom_trans hMid.symm eBwd]
    exact IsHomLift.comp_lift_id_left' FST (FST.obj S2)
      (eq0.unitIso.hom.app S2)
      (eqToHom hMid.symm ≫ eqToHom eBwd)
      ((eqToIso (congrArg eq0.inv.functor.obj hobj)).inv)
  haveI hUnitS1 := eq0.isHomLift_unitIso_hom_app S1
  have hS1T0 : FST.obj S1 = FST.obj T0 :=
    (IsHomLift.codomain_eq FST (𝟙 (FST.obj S1)) (eq0.unitIso.hom.app S1)).symm
  have hB1hom : B1.hom = eq0.unitIso.hom.app S1 := by
    rw [hB1]
    exact asIso_hom _
  haveI hLiftB1 : FST.IsHomLift (eqToHom hS1T0) B1.hom := by
    rw [hB1hom, ← Category.id_comp (eqToHom hS1T0)]
    exact IsHomLift.lift_comp_eqToHom FST (𝟙 (FST.obj S1))
      (eq0.unitIso.hom.app S1) hS1T0
  obtain ⟨eβ1, hβ1base⟩ := hbBase B1.hom (eqToHom hS1T0) hLiftB1 ⟨hS1T0, rfl⟩
  obtain ⟨eβ2, hβ2base⟩ := hbBase B2.inv (eqToHom hT0S2) hLiftB2inv ⟨hT0S2, rfl⟩
  have hδ : β1iso.hom ≫ β2iso.inv ≫ eqToHom hSy12.symm = 𝟙 S1.y := by
    apply (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map_injective
    apply StacksBridge.ToBigFppfHom.ext
    case hb =>
      simp only [hβ1def, hβ2def]
      rw [Functor.map_comp, Functor.map_comp]
      rw [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfObj_comp_base]
      rw [hβ1base, hβ2base, eqToHom_map, StacksBridge.toBigFppfHom_eqToHom_base,
        eqToHom_trans, eqToHom_trans]
      rw [(StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map_id,
        StacksBridge.toBigFppfObj_id_base]
      apply eqToHom_refl
    case hf =>
      exact Discrete.hom_eq
  have hβ1β2 : β1iso.hom ≫ β2iso.inv = eqToHom hSy12 := by
    apply (cancel_mono (eqToHom hSy12.symm)).mp
    rw [Category.assoc, hδ, eqToHom_trans]
    exact (eqToHom_refl _ _).symm
  have hβeq : β1iso.hom = eqToHom hSy12 ≫ β2iso.hom := by
    have h := congrArg (fun f => f ≫ β2iso.hom) hβ1β2
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h
  obtain ⟨eα1, hα1⟩ := hαBase B1.hom (eqToHom hS1T0) hLiftB1 ⟨hS1T0, rfl⟩
  obtain ⟨eα2, hα2⟩ := hαBase B2.hom (eqToHom hS2T0) hLiftB2hom ⟨hS2T0, rfl⟩
  have hw1 := B1.hom.w
  have hw2 := B2.hom.w
  have hS1isohom : S1.iso.hom = eqToHom (congrArg y.obj hS1x) ≫ σ1.inv ≫
      (θ1of ((R0.objOf s1).fst.down.as)).hom ≫ eqToHom (congrArg G0.obj hS1y).symm := by
    have h := congrArg Iso.hom hS1iso
    simpa only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] using h
  have hS2isohom : S2.iso.hom = eqToHom (congrArg y.obj hS2x) ≫ σ2.inv ≫
      (θ1of ((R0.objOf s1).fst.down.as)).hom ≫ eqToHom (congrArg G0.obj hS2y).symm := by
    have h := congrArg Iso.hom hS2iso
    simpa only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] using h
  have hGβ : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)).map B1.hom.b =
      eqToHom (congrArg (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)).obj hSy12) ≫
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)).map B2.hom.b := by
    show (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)).map β1iso.hom = _
    rw [hβeq, Functor.map_comp, eqToHom_map]
  rw [hα1, eqToHom_map, hS1isohom] at hw1
  rw [hα2, eqToHom_map, hS2isohom] at hw2
  have hmid : eqToHom (congrArg G0.obj hS1y).symm ≫ eqToHom (congrArg G0.obj hSy12) =
      eqToHom (congrArg G0.obj hS2y).symm := by
    rw [eqToHom_trans]
  simp only [Category.assoc] at hw1 hw2
  rw [hGβ] at hw1
  rw [← Category.assoc (eqToHom (congrArg G0.obj hS1y).symm) (eqToHom (congrArg G0.obj hSy12))
      (G0.map B2.hom.b), hmid] at hw1
  have hu1 : eqToHom (congrArg y.obj eα1) ≫ T0.iso.hom =
      eqToHom (congrArg y.obj hS1x) ≫
        (eqToHom (congrArg y.obj (hS1x.symm.trans eα1)) ≫ T0.iso.hom) := by
    rw [← Category.assoc, eqToHom_trans]
  have hu2 : eqToHom (congrArg y.obj eα2) ≫ T0.iso.hom =
      eqToHom (congrArg y.obj hS2x) ≫
        (eqToHom (congrArg y.obj (hS2x.symm.trans eα2)) ≫ T0.iso.hom) := by
    rw [← Category.assoc, eqToHom_trans]
  rw [hu1] at hw1
  rw [hu2] at hw2
  have huu : eqToHom (congrArg y.obj (hS1x.symm.trans eα1)) =
      eqToHom (congrArg y.obj (hS2x.symm.trans eα2)) := rfl
  have h1 : eqToHom (congrArg y.obj (hS1x.symm.trans eα1)) ≫ T0.iso.hom =
      σ1.inv ≫ ((θ1of ((R0.objOf s1).fst.down.as)).hom ≫
        (eqToHom (congrArg G0.obj hS2y).symm ≫ G0.map B2.hom.b)) :=
    (cancel_epi (eqToHom (congrArg y.obj hS1x))).mp hw1
  have h2 : eqToHom (congrArg y.obj (hS2x.symm.trans eα2)) ≫ T0.iso.hom =
      σ2.inv ≫ ((θ1of ((R0.objOf s1).fst.down.as)).hom ≫
        (eqToHom (congrArg G0.obj hS2y).symm ≫ G0.map B2.hom.b)) :=
    (cancel_epi (eqToHom (congrArg y.obj hS2x))).mp hw2
  rw [huu] at h1
  have hσinv : σ1.inv = σ2.inv := by
    have hcomp := h1.symm.trans h2
    apply (Iso.cancel_iso_hom_right σ1.inv σ2.inv
      (θ1of ((R0.objOf s1).fst.down.as))).mp
    apply (Iso.cancel_iso_hom_right
      (σ1.inv ≫ (θ1of ((R0.objOf s1).fst.down.as)).hom)
      (σ2.inv ≫ (θ1of ((R0.objOf s1).fst.down.as)).hom)
      (eqToIso (congrArg G0.obj hS2y).symm)).mp
    apply (Iso.cancel_iso_hom_right
      ((σ1.inv ≫ (θ1of ((R0.objOf s1).fst.down.as)).hom) ≫
        eqToHom (congrArg G0.obj hS2y).symm)
      ((σ2.inv ≫ (θ1of ((R0.objOf s1).fst.down.as)).hom) ≫
        eqToHom (congrArg G0.obj hS2y).symm)
      (G0.mapIso β2iso)).mp
    simpa [Category.assoc, Functor.mapIso_hom, hβ2def] using hcomp
  have hσ : σ1 = σ2 := by
    apply Iso.ext
    calc σ1.hom
        = σ1.hom ≫ 𝟙 _ := by rw [Category.comp_id]
      _ = σ1.hom ≫ (σ2.inv ≫ σ2.hom) := by rw [← Iso.inv_hom_id]
      _ = σ1.hom ≫ (σ1.inv ≫ σ2.hom) := by rw [← hσinv]
      _ = (σ1.hom ≫ σ1.inv) ≫ σ2.hom := by rw [← Category.assoc]
      _ = 𝟙 _ ≫ σ2.hom := by rw [Iso.hom_inv_id]
      _ = σ2.hom := by rw [Category.id_comp]
  have hφeq12 : φ1 = φ2 := by
    have h := congrArg Iso.hom hσ
    rw [hσ1, hσ2] at h
    rw [← Category.assoc, ← Category.assoc] at h
    exact (cancel_epi (eqToHom (hyOf (WKof ((R0.objOf s1).fst.down.as))))).mp
      ((cancel_mono (eqToHom (hy2Of ((R0.objOf s1).fst.down.as)
        ((R0.objOf s1).snd.down.as)).symm)).mp h)
  have hihom : i1.hom = i2.hom := by
    set f1 := (R0.objOf s1).fst.down.as
    set f2 := (R0.objOf s1).snd.down.as
    set o1 : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳 :=
      ⟨⟨Vterm f1, A1of f1⟩, hAof (WKof f1)⟩
    set o2 : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳 :=
      ⟨⟨Vterm f1, A1of f2⟩, hBof f1 f2⟩
    set eL := StacksBridge.toCatFiberedInGroupoidsToObj_obj B0 (⊤_ Scheme.{u}) hS0 o1
    set eR := StacksBridge.toCatFiberedInGroupoidsToObj_obj B0 (⊤_ Scheme.{u}) hS0 o2
    have h := congrArg
      (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳).map hφeq12
    rw [hφ1, hφ2] at h
    simp only [Functor.map_preimage, ← Category.assoc] at h
    have hR := (comp_eqToHom_iff eR.symm _ _).mp h
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hR
    have hL := (eqToHom_comp_iff eL _ _).mp hR
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at hL
    have fiber_eq {f g : StacksBridge.ToBigFppfHom o1 o2} (hfg : f = g) :
        f.fiber = g.fiber ≫ eqToHom (by
          have hb : f.base = g.base := congrArg (·.base) hfg
          rw [hb]) := by
      cases hfg
      rw [eqToHom_refl, Category.comp_id]
    have hfib := fiber_eq hL
    simp only [eqToHom_refl, Category.comp_id] at hfib
    exact (Iso.cancel_iso_hom_right _ _
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId
        (.mk (op (Vterm f1).left.obj)))).symm.app (A1of f2))).mp hfib
  have hi12 : i1 = i2 := Iso.ext hihom
  have hc1iso : (R0.objOf (R0.space.map ψ.op s1)).iso.hom =
      (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e1_1)).hom ≫
        (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e1_2)).inv ≫
        (R0.objOf (R0.space.map ψ.op s2)).iso.hom ≫
        (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e2_2)).hom ≫
        (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e2_1)).inv := by
    have h := congrArg Iso.hom hi12
    rw [hi1, hi2] at h
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at h
    calc (R0.objOf (R0.space.map ψ.op s1)).iso.hom
        = (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e1_1)).hom ≫
            ((eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e1_1)).inv ≫
              ((R0.objOf (R0.space.map ψ.op s1)).iso.hom ≫
                (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e2_1)).hom)) ≫
            (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e2_1)).inv := by
          simp
      _ = (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e1_1)).hom ≫
            ((eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e1_2)).inv ≫
              ((R0.objOf (R0.space.map ψ.op s2)).iso.hom ≫
                (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e2_2)).hom)) ≫
            (eqToIso (congrArg (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.obj e2_1)).inv := by
          rw [h]
      _ = _ := by simp only [Category.assoc]
  let hfstEq : (R0.objOf (R0.space.map ψ.op s1)).fst = (R0.objOf (R0.space.map ψ.op s2)).fst :=
    e1_1.trans e1_2.symm
  let hsndEq : (R0.objOf (R0.space.map ψ.op s1)).snd = (R0.objOf (R0.space.map ψ.op s2)).snd :=
    e2_1.trans e2_2.symm
  have hw : (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.map (eqToIso hfstEq).hom ≫
        (R0.objOf (R0.space.map ψ.op s2)).iso.hom =
      (R0.objOf (R0.space.map ψ.op s1)).iso.hom ≫
        (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor.map (eqToIso hsndEq).hom := by
    let F := (a0.app (.mk (op (Spec (.of Ksep))))).toFunctor
    have hcong {α β : Sort _} {x y z : α} (f : α → β) (p : x = y) (q : y = z) :
        congrArg f (p.trans q) = (congrArg f p).trans (congrArg f q) := by
      cases p
      cases q
      rfl
    have hsym {α β : Sort _} {x y : α} (f : α → β) (p : x = y) :
        congrArg f p.symm = (congrArg f p).symm := by
      cases p
      rfl
    have hFfst : F.map (eqToIso hfstEq).hom =
        (eqToIso (congrArg F.obj e1_1)).hom ≫ (eqToIso (congrArg F.obj e1_2)).inv := by
      have hproof : congrArg F.obj hfstEq =
          (congrArg F.obj e1_1).trans ((congrArg F.obj e1_2).symm) := by
        rw [show hfstEq = e1_1.trans e1_2.symm from rfl, hcong F.obj e1_1 e1_2.symm,
          hsym F.obj e1_2]
      calc F.map (eqToIso hfstEq).hom
          = eqToHom (congrArg F.obj hfstEq) := by rw [eqToIso.hom, eqToHom_map]
        _ = eqToHom ((congrArg F.obj e1_1).trans ((congrArg F.obj e1_2).symm)) := by
            exact congrArg eqToHom hproof
        _ = eqToHom (congrArg F.obj e1_1) ≫ eqToHom ((congrArg F.obj e1_2).symm) := by
            exact (eqToHom_trans (congrArg F.obj e1_1) ((congrArg F.obj e1_2).symm)).symm
        _ = (eqToIso (congrArg F.obj e1_1)).hom ≫ (eqToIso (congrArg F.obj e1_2)).inv := by
            rw [← eqToIso.hom, ← eqToIso.inv]
    have hFsnd : F.map (eqToIso hsndEq).hom =
        (eqToIso (congrArg F.obj e2_1)).hom ≫ (eqToIso (congrArg F.obj e2_2)).inv := by
      have hproof : congrArg F.obj hsndEq =
          (congrArg F.obj e2_1).trans ((congrArg F.obj e2_2).symm) := by
        rw [show hsndEq = e2_1.trans e2_2.symm from rfl, hcong F.obj e2_1 e2_2.symm,
          hsym F.obj e2_2]
      calc F.map (eqToIso hsndEq).hom
          = eqToHom (congrArg F.obj hsndEq) := by rw [eqToIso.hom, eqToHom_map]
        _ = eqToHom ((congrArg F.obj e2_1).trans ((congrArg F.obj e2_2).symm)) := by
            exact congrArg eqToHom hproof
        _ = eqToHom (congrArg F.obj e2_1) ≫ eqToHom ((congrArg F.obj e2_2).symm) := by
            exact (eqToHom_trans (congrArg F.obj e2_1) ((congrArg F.obj e2_2).symm)).symm
        _ = (eqToIso (congrArg F.obj e2_1)).hom ≫ (eqToIso (congrArg F.obj e2_2)).inv := by
            rw [← eqToIso.hom, ← eqToIso.inv]
    rw [hFfst, hFsnd, hc1iso]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hpt : R0.pointOf (R0.objOf (R0.space.map ψ.op s1)) =
      R0.pointOf (R0.objOf (R0.space.map ψ.op s2)) :=
    (R0.pointOf_eq_iff).mpr ⟨CategoricalPullback.mkIso (eqToIso hfstEq) (eqToIso hsndEq) hw⟩
  rw [R0.pointOf_objOf, R0.pointOf_objOf] at hpt
  exact hpt

/-- Pair coding over `Ksep`: there is a `B0`-small scheme `S`, smooth and surjective
over `U'`, and a choice of second chart points `w2of s` such that equality of the two
components over `K`, of the first chart points, and of the second chart points implies
equality of the base-changed sections over `Ksep`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_small_self_atlas_field_pair_coding"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_smallSelfAtlas_fieldPairCoding
    (U' Ua : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u})) (hU' : B0.Contains U')
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hrep0 : ∃ (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
        B0 (⊤_ Scheme.{u}) hS0
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver).hom),
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B0 (⊤_ Scheme.{u}) hS0
          (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B0 (⊤_ Scheme.{u}) hS0)
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
          hrep ∧
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B0 (⊤_ Scheme.{u}) hS0
          (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B0 (⊤_ Scheme.{u}) hS0)
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
          hrep)
    (R0 : SpaceRep a0 a0) :
    ∃ (S : Scheme.{u}) (πS : S ⟶ U'), (Stacks.AlgebraicGeometry.Scheme.size S) < B0.cutoff ∧ Smooth πS ∧ Surjective πS ∧
      ∀ (K : Type u) [Field K] (Ksep : Type u) [Field Ksep] [IsSepClosed Ksep]
        (ι : K →+* Ksep) (hKsep : B0.Contains (Spec (.of Ksep))),
        ∃ w2of : (∀ s : R0.space.obj (Opposite.op (Spec (.of K))), Spec (.of Ksep) ⟶ S),
          ∀ (w1of : (Spec (.of K) ⟶ U') → (Spec (.of Ksep) ⟶ S))
            (s1 s2 : R0.space.obj (Opposite.op (Spec (.of K)))),
            (R0.objOf s1).fst.down.as = (R0.objOf s2).fst.down.as →
            (R0.objOf s1).snd.down.as = (R0.objOf s2).snd.down.as →
            w1of (R0.objOf s1).fst.down.as = w1of (R0.objOf s2).fst.down.as →
            w2of s1 = w2of s2 →
            R0.space.map (Spec.map (CommRingCat.ofHom ι)).op s1 =
              R0.space.map (Spec.map (CommRingCat.ofHom ι)).op s2 := by
  classical
  have ha0 : ∀ (T : Scheme.{u}) (h : T ⟶ U'),
      𝒳.str ((a0.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U')) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from U' := fun T h => Subsingleton.elim _ _
  obtain ⟨y, hy, hylink, F0, hF0, ⟨eq0⟩, hsmoothF0, hsurjF0⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_point
      U' Ua B0 hS0 hU' 𝒳 a0 ha0 pOver hrep0
  obtain ⟨Ŝ, aS, hsurjS, hetS⟩ := hF0.exists_atlas
  obtain ⟨hSm, hSurj⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_smallSelfAtlas_chart
      B0 U' hS0 hU' F0 hF0 hsmoothF0 hsurjF0 Ŝ aS hsurjS hetS
  refine ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').obj Ŝ, Ŝ.hom.hom, ?_, hSm, hSurj, ?_⟩
  · exact Ŝ.left.property
  · exact fieldPairCoding_transport_cancel U' Ua B0 hS0 hU' 𝒳 a0 pOver ha0 y hy hylink
      F0 hF0 eq0 Ŝ aS hsurjS hetS hSm hSurj R0

end HodgeAtoms.Stack
