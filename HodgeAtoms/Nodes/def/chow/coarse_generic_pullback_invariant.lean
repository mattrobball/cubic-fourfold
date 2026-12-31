module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».chow.coarse_generic_pullback_opening
public import HodgeAtoms.Nodes.«def».chow.coarse_generic_pullback_spread
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».chow.coarse_generic_pullback_invariant_chart
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false in
/-- Invariance of the spread root `f` under the relation of `W`: in the setting of
`stack_coarse_generic_pullback_purely_inseparable_descent`, with `l`, `k`, `n` as in the
spread step, every pair of maps `a, b` from an arbitrary scheme `T` to the neighbourhood
scheme `DQ` whose composites to `W` are isomorphic pulls `f` back equally. The relation
`DQ ×_W DQ` is represented by a_space `R`; its étale presentation chart `S` is reduced
(étale over the reduced `DQ`), the two projections to `DQ` have equal coarse composites
(isomorphic `W`-objects have equal images in the coarse space, and the coarse open
immersion is a monomorphism), so `coarseGenericPullback_invariantChart` applies after
base-changing the chart along the `R`-point determined by the pair. -/
@[blueprint "coarse_generic_pullback_invariant"]
theorem coarseGenericPullback_invariant_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    ∀ (Q : Scheme.{u}) (aQ : Q ⟶ U) (ψ : Q ⟶ V),
      IsPullback (yoneda.map ψ) (yoneda.map aQ) c.2.2.2.1 α →
      ∀ (q : Q) (hqψ : ψ q = genericPoint V)
        (l : ↥(Q.residueField q)) (k : ↥(V.residueField (genericPoint V))) (n : ℕ),
        l ^ (ringExpChar ↥(V.residueField (genericPoint V)) ^ n) =
          ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom) k →
        ∃ (DQ : Q.Opens) (hqDQ : q ∈ DQ) (VV : V.Opens) (hηVV : genericPoint V ∈ VV)
          (f : Γ(Q, DQ)) (g : Γ(V, VV)) (hψDQ : DQ ≤ ψ ⁻¹ᵁ VV),
          Q.evaluation DQ q hqDQ f = l ∧ V.evaluation VV (genericPoint V) hηVV g = k ∧
          f ^ (ringExpChar ↥(V.residueField (genericPoint V)) ^ n) =
            ψ.appLE VV DQ hψDQ g ∧
          ∀ (T : Scheme.{u}) (a b : T ⟶ DQ.toScheme),
            Nonempty (Pseudofunctor.StrongTrans.Modification
              ((schemeStackMap (a ≫ DQ.ι ≫ aQ)).vcomp t)
              ((schemeStackMap (b ≫ DQ.ι ≫ aQ)).vcomp t)) →
            a.appTop (DQ.ι.appLE DQ ⊤ DQ.ι_preimage_self.ge f) =
              b.appTop (DQ.ι.appLE DQ ⊤ DQ.ι_preimage_self.ge f) := by
  classical
  dsimp only
  intro Q aQ ψ hpb q hqψ l k n hlk
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let e : yoneda.obj V ⟶ c.1.left.obj := c.2.2.2.1
  let α : yoneda.obj U ⟶ c.1.left.obj := homOfStrongTrans (t.vcomp c.2.1.left)
  obtain ⟨haQopen, hredQ, hmaxq⟩ :=
    coarseGenericPullback_opening X W U t hEtale Q aQ ψ hpb q hqψ
  haveI : IsOpenImmersion aQ := haQopen
  haveI : AlgebraicGeometry.IsReduced Q := hredQ
  obtain ⟨DQ, hqDQ, VV, hηVV, f, gsec, hψDQ, hfeval, hgeval, hfpow⟩ :=
    coarseGenericPullback_spread ψ q hqψ hmaxq l k n hlk
  let ψD : DQ.toScheme ⟶ V := DQ.ι ≫ ψ
  have hψD : (⊤ : DQ.toScheme.Opens) ≤ ψD ⁻¹ᵁ VV := by
    intro x _
    exact hψDQ x.2
  let f' : Γ(DQ.toScheme, ⊤) := DQ.ι.appLE DQ ⊤ DQ.ι_preimage_self.ge f
  have hf'pow : f' ^ (ringExpChar ↥(V.residueField (genericPoint V)) ^ n) =
      ψD.appLE VV ⊤ hψD gsec := by
    have hmp : f' ^ (ringExpChar ↥(V.residueField (genericPoint V)) ^ n) =
        DQ.ι.appLE DQ ⊤ DQ.ι_preimage_self.ge
          (f ^ (ringExpChar ↥(V.residueField (genericPoint V)) ^ n)) :=
      (map_pow (DQ.ι.appLE DQ ⊤ DQ.ι_preimage_self.ge).hom f _).symm
    rw [hmp, hfpow]
    have h := CategoryTheory.ConcreteCategory.congr_hom
      (AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE DQ.ι ψ VV DQ ⊤
        hψDQ DQ.ι_preimage_self.ge) gsec
    show (CategoryTheory.ConcreteCategory.hom
        (ψ.appLE VV DQ hψDQ ≫ DQ.ι.appLE DQ ⊤ DQ.ι_preimage_self.ge)) gsec =
      (CategoryTheory.ConcreteCategory.hom ((DQ.ι ≫ ψ).appLE VV ⊤ hψD)) gsec
    exact h
  -- The relation chart for `t` at itself, pulled back along `g = DQ.ι ≫ aQ` twice.
  let g : DQ.toScheme ⟶ U := DQ.ι ≫ aQ
  obtain ⟨_, _, hR₀⟩ := (isRepresentableWith_iff t).mp hEtale
  obtain ⟨R₀, hR₀base⟩ := hR₀ U t
  obtain ⟨π₀, hπ₀et⟩ := hR₀base
  let π₁₀ : π₀.U ⟶ U := yoneda.preimage (π₀.a ≫ R₀.toSource)
  let π₂₀ : π₀.U ⟶ U := yoneda.preimage (π₀.a ≫ R₀.toBase)
  haveI : Etale π₂₀ := hπ₀et
  let S₁ : Scheme.{u} := Limits.pullback g π₁₀
  let δ : S₁ ⟶ U := Limits.pullback.snd g π₁₀ ≫ π₂₀
  let S : Scheme.{u} := Limits.pullback δ g
  let π₁ : S ⟶ DQ.toScheme := Limits.pullback.fst δ g ≫ Limits.pullback.fst g π₁₀
  let π₂ : S ⟶ DQ.toScheme := Limits.pullback.snd δ g
  haveI : AlgebraicGeometry.IsReduced DQ.toScheme := isReduced_of_isOpenImmersion DQ.ι
  haveI : Etale π₂ := by
    haveI : Etale δ := by
      rw [show δ = Limits.pullback.snd g π₁₀ ≫ π₂₀ from rfl]
      infer_instance
    infer_instance
  haveI : AlgebraicGeometry.IsReduced S := Stacks.AlgebraicGeometry.isReduced_of_etale π₂
  have hjopen : (@IsOpenImmersion).presheaf e := c.2.2.2.2.2.2.2.2.2.1
  haveI : Mono e := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hjopen
    intro B C u hu
    exact inferInstance
  have hchartcoarse : yoneda.map π₁₀ ≫ α = yoneda.map π₂₀ ≫ α := by
    show yoneda.map (yoneda.preimage (π₀.a ≫ R₀.toSource)) ≫ α =
      yoneda.map (yoneda.preimage (π₀.a ≫ R₀.toBase)) ≫ α
    rw [yoneda.map_preimage, yoneda.map_preimage]
    ext b y
    set r := π₀.a.app b y with hr
    show α.app b (R₀.toSource.app b r) = α.app b (R₀.toBase.app b r)
    rw [homOfStrongTrans_app, homOfStrongTrans_app, SpaceRep.toSource_app,
      SpaceRep.toBase_app]
    exact hom_eq (c.1.left.obj)
      (((c.2.1.left.app ⟨b⟩).toFunctor.mapIso
        (((R₀.equiv b).obj ⟨⟨r⟩⟩).iso)).hom)
  have hcoarse : π₁ ≫ ψD = π₂ ≫ ψD := by
    have hψDe : yoneda.map ψD ≫ e = yoneda.map g ≫ α := by
      have h1 : yoneda.map ψD ≫ e = yoneda.map DQ.ι ≫ (yoneda.map ψ ≫ e) := by
        rw [yoneda.map_comp, Category.assoc]
      rw [h1, hpb.w, ← Category.assoc, ← yoneda.map_comp]
    have hπ₁g : π₁ ≫ g =
        Limits.pullback.fst δ g ≫ Limits.pullback.snd g π₁₀ ≫ π₁₀ := by
      show (Limits.pullback.fst δ g ≫ Limits.pullback.fst g π₁₀) ≫ g = _
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
    have hπ₂g : π₂ ≫ g =
        Limits.pullback.fst δ g ≫ Limits.pullback.snd g π₁₀ ≫ π₂₀ := by
      have hc : Limits.pullback.fst δ g ≫ δ = Limits.pullback.snd δ g ≫ g :=
        Limits.pullback.condition
      show Limits.pullback.snd δ g ≫ g = _
      rw [← hc]
    have step1 : yoneda.map (π₁ ≫ ψD) ≫ e =
        yoneda.map (Limits.pullback.fst δ g ≫ Limits.pullback.snd g π₁₀) ≫
          (yoneda.map π₁₀ ≫ α) := by
      calc yoneda.map (π₁ ≫ ψD) ≫ e = yoneda.map (π₁ ≫ g) ≫ α := by
            rw [yoneda.map_comp, Category.assoc, hψDe, ← Category.assoc,
              ← yoneda.map_comp]
        _ = yoneda.map (Limits.pullback.fst δ g ≫
              Limits.pullback.snd g π₁₀ ≫ π₁₀) ≫ α := by rw [hπ₁g]
        _ = yoneda.map (Limits.pullback.fst δ g ≫
              Limits.pullback.snd g π₁₀) ≫ (yoneda.map π₁₀ ≫ α) := by
            simp only [yoneda.map_comp, Category.assoc]
    have step2 : yoneda.map (π₂ ≫ ψD) ≫ e =
        yoneda.map (Limits.pullback.fst δ g ≫ Limits.pullback.snd g π₁₀) ≫
          (yoneda.map π₂₀ ≫ α) := by
      calc yoneda.map (π₂ ≫ ψD) ≫ e = yoneda.map (π₂ ≫ g) ≫ α := by
            rw [yoneda.map_comp, Category.assoc, hψDe, ← Category.assoc,
              ← yoneda.map_comp]
        _ = yoneda.map (Limits.pullback.fst δ g ≫
              Limits.pullback.snd g π₁₀ ≫ π₂₀) ≫ α := by rw [hπ₂g]
        _ = yoneda.map (Limits.pullback.fst δ g ≫
              Limits.pullback.snd g π₁₀) ≫ (yoneda.map π₂₀ ≫ α) := by
            simp only [yoneda.map_comp, Category.assoc]
    apply yoneda.map_injective
    apply (cancel_mono e).mp
    rw [step1, step2, hchartcoarse]
  refine ⟨DQ, hqDQ, VV, hηVV, f, gsec, hψDQ, hfeval, hgeval, hfpow, ?_⟩
  intro T a b ⟨μ⟩
  have hW : ∀ s : Scheme.{u}, IsGroupoid
      ((W.W.toStack.toSchPseudofunctor).obj ⟨op s⟩) := fun s =>
    (isRepresentableWith_iff t).mp hEtale |>.2.1 s
  have hSSM : ∀ {q : Scheme.{u}ᵒᵖ} (φ : T ⟶ U) (z : q.unop ⟶ T),
      ((schemeStackMap φ).app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩ = ⟨⟨z ≫ φ⟩⟩ := by
    intro q φ z
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) q).injective
    rw [HodgeAtoms.schemeStackMap_def]
    exact CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map φ) _
  let eiso :=
    CategoryTheory.Pseudofunctor.StrongTrans.isoMk
      (η := (schemeStackMap (a ≫ g)).vcomp t) (θ := (schemeStackMap (b ≫ g)).vcomp t)
      (fun q => by
        haveI : IsGroupoid ((W.W.toStack.toSchPseudofunctor).obj q) := hW q.as.unop
        exact Cat.Hom.isoMk (NatIso.ofComponents
          (fun X => by
            haveI : IsGroupoid ((W.W.toStack.toSchPseudofunctor).obj q) := hW q.as.unop
            haveI : IsIso ((μ.app q).toNatTrans.app X) :=
              CategoryTheory.IsGroupoid.all_isIso _
            exact asIso ((μ.app q).toNatTrans.app X))
          (by
            intro X Y f
            exact (μ.app q).toNatTrans.naturality f)))
      (fun f => μ.naturality f)
  let liftT : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} t t :=
    TauCeti.Stack.twoFiberProduct.lift t t (schemeStackMap (a ≫ g))
      (schemeStackMap (b ≫ g)) eiso
  let ψs : (schemeStack T).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space :=
    liftT ≫ R₀.bicategoricalEquivalence.inv
  let l : yoneda.obj T ⟶ R₀.space := homOfStrongTrans ψs
  have hcompat : ∀ (q : Scheme.{u}ᵒᵖ) (z : q.unop ⟶ T),
      Nonempty ((R₀.objOf (l.app q z)).fst ≅
        ((schemeStackMap (a ≫ g)).app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩) ∧
      (R₀.objOf (l.app q z)).snd =
        ((schemeStackMap (b ≫ g)).app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩ := by
    intro q z
    have hψapp : l.app q z =
        Pseudofunctor.ofPresheaf.objEquiv q
          ((R₀.bicategoricalEquivalence.inv.app ⟨q⟩).toFunctor.obj
            ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩)) := by
      have happ := homOfStrongTrans_app ψs q z
      rw [happ]
      exact congrArg _ (by
        rw [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_toFunctor]
        rfl)
    have hobjOf : R₀.objOf (l.app q z) =
        (R₀.bicategoricalEquivalence.hom.app ⟨q⟩).toFunctor.obj
          ((R₀.bicategoricalEquivalence.inv.app ⟨q⟩).toFunctor.obj
            ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩)) := by
      have e1 : ULift.up (Discrete.mk (l.app q z)) =
          (R₀.bicategoricalEquivalence.inv.app ⟨q⟩).toFunctor.obj
            ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩) := by
        rw [hψapp]
        exact (Pseudofunctor.ofPresheaf.objEquiv q).left_inv _
      rw [R₀.objOf_eq, e1]
      exact (R₀.bicategoricalEquivalence_hom_app_obj q _).symm
    have hiso : R₀.objOf (l.app q z) ≅ (liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩ := by
      rw [hobjOf]
      have hcomp := (CategoryTheory.Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp R₀.bicategoricalEquivalence.counit ⟨q⟩)).app
          ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩)
      rwa [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_toFunctor,
        Functor.comp_obj] at hcomp
    have hfstiso : (liftT ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t) ≅
        schemeStackMap (a ≫ g) :=
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} t t
        (schemeStackMap (a ≫ g)) (schemeStackMap (b ≫ g)) eiso
    have hfstapp := (CategoryTheory.Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp hfstiso ⟨q⟩)).app ⟨⟨z⟩⟩
    rw [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_toFunctor] at hfstapp
    have hfstapp2 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t).app ⟨q⟩).toFunctor.obj
          ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩) ≅
        ((schemeStackMap (a ≫ g)).app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩ := hfstapp
    have hsndiso : (liftT ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t t) ≅
        schemeStackMap (b ≫ g) :=
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} t t
        (schemeStackMap (a ≫ g)) (schemeStackMap (b ≫ g)) eiso
    have hsndapp := (CategoryTheory.Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp hsndiso ⟨q⟩)).app ⟨⟨z⟩⟩
    rw [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_toFunctor] at hsndapp
    have hsndapp2 : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t t).app ⟨q⟩).toFunctor.obj
          ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩) ≅
        ((schemeStackMap (b ≫ g)).app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩ := hsndapp
    have hfstobj : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t t).app ⟨q⟩).toFunctor.obj
          ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩) =
        ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩).fst := rfl
    have hsndobj : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t t).app ⟨q⟩).toFunctor.obj
          ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩) =
        ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩).snd := rfl
    refine ⟨⟨?_⟩, ?_⟩
    · have hfiso : (R₀.objOf (l.app q z)).fst ≅
          ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩).fst :=
        (CategoryTheory.Limits.CategoricalPullback.π₁ _ _).mapIso hiso
      exact hfiso ≪≫ eqToIso hfstobj.symm ≪≫ hfstapp2
    · have h := Pseudofunctor.ofPresheaf.eq_of_hom
        (P := yoneda.obj U) hiso.hom.snd
      have hs1 : (R₀.objOf (l.app q z)).snd =
          ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩).snd := by
        apply ULift.ext
        apply CategoryTheory.Discrete.ext
        exact h
      have hs2 : ((liftT.app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩).snd =
          ((schemeStackMap (b ≫ g)).app ⟨q⟩).toFunctor.obj ⟨⟨z⟩⟩ := by
        have h2 := Pseudofunctor.ofPresheaf.eq_of_hom
          (P := yoneda.obj U) hsndapp2.hom
        rw [hsndobj] at h2
        apply ULift.ext
        apply CategoryTheory.Discrete.ext
        exact h2
      rw [hs1, hs2]
  have hlbase : l ≫ R₀.toBase = yoneda.map (b ≫ g) := by
    ext q z
    show R₀.toBase.app q (l.app q z) = z ≫ (b ≫ g)
    rw [SpaceRep.toBase_app, (hcompat q z).2, hSSM]
    rfl
  have hlsrc : l ≫ R₀.toSource = yoneda.map (a ≫ g) := by
    ext q z
    show R₀.toSource.app q (l.app q z) = z ≫ (a ≫ g)
    rw [SpaceRep.toSource_app]
    obtain ⟨iso⟩ := (hcompat q z).1
    have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) iso.hom
    rw [hSSM] at h
    exact h
  let hr := π₀.isEtaleAtlas.relativelyRepresentable
  let qmap : hr.pullback l ⟶ T := hr.snd l
  let lift0 : hr.pullback l ⟶ π₀.U := yoneda.preimage (hr.fst l)
  have hlift0_src : lift0 ≫ π₁₀ = qmap ≫ (a ≫ g) := by
    have h1 : yoneda.map lift0 = hr.fst l := yoneda.map_preimage _
    have h2 : yoneda.map π₁₀ = π₀.a ≫ R₀.toSource := yoneda.map_preimage _
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, h1, h2, ← Category.assoc, hr.w l,
      Category.assoc, hlsrc]
  have hlift0_base : lift0 ≫ π₂₀ = qmap ≫ (b ≫ g) := by
    have h1 : yoneda.map lift0 = hr.fst l := yoneda.map_preimage _
    have h2 : yoneda.map π₂₀ = π₀.a ≫ R₀.toBase := yoneda.map_preimage _
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, h1, h2, ← Category.assoc, hr.w l,
      Category.assoc, hlbase]
  let p1 : hr.pullback l ⟶ S₁ :=
    Limits.pullback.lift (qmap ≫ a) lift0 (by
      rw [Category.assoc]
      exact hlift0_src.symm)
  let lS : hr.pullback l ⟶ S :=
    Limits.pullback.lift p1 (qmap ≫ b) (by
      show p1 ≫ δ = (qmap ≫ b) ≫ g
      show p1 ≫ (Limits.pullback.snd g π₁₀ ≫ π₂₀) = (qmap ≫ b) ≫ g
      rw [← Category.assoc, Limits.pullback.lift_snd, hlift0_base, ← Category.assoc])
  have hlS1 : lS ≫ π₁ = qmap ≫ a := by
    show lS ≫ (Limits.pullback.fst δ g ≫ Limits.pullback.fst g π₁₀) = qmap ≫ a
    rw [← Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
  have hlS2 : lS ≫ π₂ = qmap ≫ b := Limits.pullback.lift_snd p1 (qmap ≫ b) _
  haveI : Etale qmap := π₀.isEtaleAtlas.etale_snd l
  haveI : Surjective qmap := π₀.isEtaleAtlas.surjective_snd l
  exact coarseGenericPullback_invariantChart ψD VV hηVV hψD f' gsec n hf'pow
    π₂ π₁ hcoarse.symm qmap a b lS hlS1 hlS2

end HodgeAtoms.Stack
