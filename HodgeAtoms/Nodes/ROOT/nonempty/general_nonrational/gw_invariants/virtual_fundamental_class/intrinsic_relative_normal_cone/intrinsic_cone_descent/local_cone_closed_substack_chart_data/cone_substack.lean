module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_quotient_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_isStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_of_noetherian_affine_tests.closedImmersion_descends_from_smoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.translation_quotient_comparison.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_completion_hyperplane_zero_mem
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Equal strong transformations with definitionally equal components are isomorphic by an
isomorphism whose components are identities. -/
private def strongTransIsoOfEq {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat}
    (α β : F ⟶ G) (happ : ∀ a, α.app a = β.app a) (h : α = β) : α ≅ β :=
  Pseudofunctor.StrongTrans.isoMk (fun a => eqToIso (happ a)) (fun f => by
    subst h
    simp)

/-- The total category of `[B/A]` admits, along every morphism into an object whose map to `B`
factors through the cone, the same factorization at the source. -/
theorem coneFactors_of_hom {C : Type*} [Category* C] (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{0}) (d : A ⟶ B) (H : Cᵒᵖ ⥤ Type*)
    (jn : ∀ T : C, H.obj (op T) → B.obj.obj (op T))
    {y' y : (abelianQuotientStack J A B d).CoGrothendieck} (m : y' ⟶ y)
    (hy : NormalConeFactors J A B d H jn y.base y.fiber) :
    NormalConeFactors J A B d H jn y'.base y'.fiber := by
  have h1 := NormalConeFactors_pullback J A B d H jn m.base y.fiber hy
  have : IsGroupoid ((abelianQuotientStack J A B d).obj ⟨op y'.base⟩) :=
    abelianQuotientStack_isGroupoid J A B d y'.base
  have : IsIso m.fiber := IsGroupoid.all_isIso m.fiber
  have h2 : (normalConeObjectProperty J A B d H jn).prop ⟨op y'.base⟩
      (((abelianQuotientStack J A B d).map m.base.op.toLoc).toFunctor.obj y.fiber) := by
    rw [normalConeObjectProperty_prop]
    exact h1
  have h3 := ((normalConeObjectProperty J A B d H jn).prop ⟨op y'.base⟩).prop_of_iso
    (asIso m.fiber).symm h2
  rwa [normalConeObjectProperty_prop] at h3

/-- Let a stack over `U` be compared with `[B/A]`, and let `C ⟶ Bs` be a closed immersion of
schemes whose atlas points are exactly those satisfying the cone condition. Then the objects
satisfying the cone condition form a closed substack, equivalent to the cone quotient, and the
square formed by `C`, `Bs`, the substack and the stack is 2-cartesian. -/
@[blueprint "cone_condition_closed_substack"]
theorem exists_coneClosedSubstack {U : Scheme.{0}} (Z : StackOver U)
    (A B : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{0}) (δ : A ⟶ B) (C : Over U)
    (jn : ∀ T : Over U, (T ⟶ C) → B.obj.obj (op T))
    (hstack : (normalConeQuotientSubstack (Scheme.fppfTopology.over U) A B δ
      (yoneda.obj C) jn).IsStack (Scheme.fppfTopology.over U))
    (eG : Z.X.toSchPseudofunctor.CoGrothendieck ≌
      (abelianQuotientStack (Scheme.fppfTopology.over U) A B δ).CoGrothendieck)
    (hbase : ∀ x, (eG.functor.obj x).base = Over.mk
      (((Z.toBase.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as))
    (hlift : ∀ {x y : Z.X.toSchPseudofunctor.CoGrothendieck} (m : x ⟶ y),
      Functor.IsHomLift (Over.forget U) m.base (eG.functor.map m).base)
    (a : SmoothAtlas Z.X.toSchPseudofunctor) {Cs : Scheme.{0}} (i : Cs ⟶ a.U)
    [AlgebraicGeometry.IsClosedImmersion i]
    (key : ∀ (T : Scheme.{0}) (t : T ⟶ a.U),
      NormalConeFactors (Scheme.fppfTopology.over U) A B δ (yoneda.obj C) jn
          (eG.functor.obj ⟨T, (a.map.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩⟩).base
          (eG.functor.obj ⟨T, (a.map.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩⟩).fiber ↔
        ∃ z : T ⟶ Cs, z ≫ i = t) :
    letI := normalConeFactorsClosedUnderMapObjInstance (Scheme.fppfTopology.over U) A B δ
      (yoneda.obj C) jn
    ∃ (V : ClosedSubstack Z.X)
      (eQ : V.toStack.toSchPseudofunctor.CoGrothendieck ≌
        (normalConeQuotientSubstack (Scheme.fppfTopology.over U) A B δ
          (yoneda.obj C) jn).CoGrothendieck)
      (ι : V.toStack.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor),
      (∀ (T : Scheme.{0}) (x : Z.X.toSchPseudofunctor.obj ⟨op T⟩),
        V.objects.prop ⟨op T⟩ x ↔
          NormalConeFactors (Scheme.fppfTopology.over U) A B δ (yoneda.obj C) jn
            (eG.functor.obj ⟨T, x⟩).base (eG.functor.obj ⟨T, x⟩).fiber) ∧
      (∀ (h : V.objects.IsClosedUnderMapObj), ι = (letI := h; V.objects.ι)) ∧
      (∀ x, (eQ.functor.obj x).base = Over.mk
        ((((ι ≫ Z.toBase).app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) ∧
      (∀ {x y : V.toStack.toSchPseudofunctor.CoGrothendieck} (m : x ⟶ y),
        Functor.IsHomLift (Over.forget U) m.base (eQ.functor.map m).base) ∧
      (∃ inc : Pseudofunctor.CoGrothendieck.map ι ⋙ eG.functor ≅
          eQ.functor ⋙ Pseudofunctor.CoGrothendieck.map
            (normalConeObjectProperty (Scheme.fppfTopology.over U) A B δ (yoneda.obj C) jn).ι,
        ∀ x, Functor.IsHomLift (Over.forget U) (𝟙 x.base) (inc.hom.app x).base) ∧
      IsClosedImmersion (X := V.toStack) (Y := Z.X) ι ∧
      ∃ (aC : (schemeStack Cs).toSchPseudofunctor ⟶ V.toStack.toSchPseudofunctor)
        (square : ((schemeStackMap i : (schemeStack Cs).toSchPseudofunctor ⟶
          (schemeStack a.U).toSchPseudofunctor) ≫ a.map) ≅ aC ≫ ι)
        (cart : Bicategory.Equivalence (schemeStack Cs).toSchPseudofunctor
          (TauCeti.Stack.twoFiberProduct.{1, 0} a.map ι))
        (top : cart.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} a.map ι ≅
          schemeStackMap i)
        (left : cart.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} a.map ι ≅ aC),
        top.hom ▷ a.map ≫ square.hom =
          (associator cart.hom (TauCeti.Stack.twoFiberProduct.fst.{1, 0} a.map ι) a.map).hom ≫
          cart.hom ◁ (twoFibreProductComm a.map ι).hom ≫
          (associator cart.hom (TauCeti.Stack.twoFiberProduct.snd.{1, 0} a.map ι) ι).inv ≫
            left.hom ▷ ι := by
  let J := Scheme.fppfTopology.over U
  let F := Z.X.toSchPseudofunctor
  let G := abelianQuotientStack J A B δ
  let N := normalConeObjectProperty J A B δ (yoneda.obj C) jn
  have : N.IsClosedUnderMapObj :=
    normalConeFactorsClosedUnderMapObjInstance J A B δ (yoneda.obj C) jn
  let R : (abelianQuotientStack J A B δ).CoGrothendieck → Prop := fun y =>
    NormalConeFactors J A B δ (yoneda.obj C) jn y.base y.fiber
  have hR : ∀ {y' y : G.CoGrothendieck} (_ : y' ⟶ y), R y → R y' := fun m hy =>
    coneFactors_of_hom J A B δ (yoneda.obj C) jn m hy
  let P : F.ObjectProperty := { prop := fun T x => R (eG.functor.obj ⟨T.as.unop, x⟩) }
  have hPiso : P.IsClosedUnderIsomorphisms := by
    refine ⟨fun T => ⟨fun {x y} e hx => ?_⟩⟩
    exact hR (eG.functor.map ((Pseudofunctor.CoGrothendieck.ι F T.as.unop).map e.inv)) hx
  have hPmap : P.IsClosedUnderMapObj := by
    refine ⟨fun {T T' x} hx f => ?_⟩
    let m : (⟨T'.as.unop, (F.map f).toFunctor.obj x⟩ : F.CoGrothendieck) ⟶ ⟨T.as.unop, x⟩ :=
      ⟨f.as.unop, 𝟙 _⟩
    exact hR (eG.functor.map m) hx
  have hPstack : P.fullsubcategory.IsStack Scheme.fppfTopology := by
    have := Z.X.isStack
    refine (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff
      (J := Scheme.fppfTopology) (F := F)
      (fun S => Z.X.isGroupoid S.unop) P).2 (fun T x S hS hx => ?_)
    have : (abelianQuotientStack J A B δ).IsStack J := abelianQuotientStack_isStack J A B δ
    have hN : HodgeAtoms.SmoothArtin.IsLocalObjectProperty J N :=
      (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff (J := J) (F := G)
        (fun W => abelianQuotientStack_isGroupoid J A B δ W.unop) N).1 hstack
    let y := eG.functor.obj ⟨T, x⟩
    have hy : y.base.left = T := congrArg (fun W : Over U => W.left) (hbase ⟨T, x⟩)
    let R' : Sieve y.base :=
      { arrows := fun W g => R ⟨W, (G.map g.op.toLoc).toFunctor.obj y.fiber⟩
        downward_closed := fun {W W' g} hg h => by
          have h1 := NormalConeFactors_pullback J A B δ (yoneda.obj C) jn h _ hg
          have h2 : N.prop ⟨op W'⟩
              ((G.map h.op.toLoc).toFunctor.obj ((G.map g.op.toLoc).toFunctor.obj y.fiber)) := by
            rw [normalConeObjectProperty_prop]
            exact h1
          have h3 := (N.prop ⟨op W'⟩).prop_of_iso
            ((Cat.Hom.toNatIso (G.mapComp g.op.toLoc h.op.toLoc)).app y.fiber).symm h2
          rwa [normalConeObjectProperty_prop] at h3 }
    have hR' : R' ∈ J y.base := by
      change Sieve.overEquiv y.base R' ∈ Scheme.fppfTopology y.base.left
      refine Scheme.fppfTopology.superset_covering ?_
        (Scheme.fppfTopology.pullback_stable (eqToHom hy) hS)
      intro V g hg
      rw [Sieve.overEquiv_iff]
      let f := g ≫ eqToHom hy
      let m : (⟨V, (F.map f.op.toLoc).toFunctor.obj x⟩ : F.CoGrothendieck) ⟶ ⟨T, x⟩ :=
        ⟨f, 𝟙 _⟩
      have hsrc : R (eG.functor.obj ⟨V, (F.map f.op.toLoc).toFunctor.obj x⟩) := hx f hg
      have h1 := hlift m
      let k := (eG.functor.map m).base
      have hk : R ⟨_, (G.map k.op.toLoc).toFunctor.obj y.fiber⟩ := by
        have : IsGroupoid (G.obj ⟨op (eG.functor.obj ⟨V,
            (F.map f.op.toLoc).toFunctor.obj x⟩).base⟩) :=
          abelianQuotientStack_isGroupoid J A B δ _
        have : IsIso (eG.functor.map m).fiber := IsGroupoid.all_isIso _
        have h2 : N.prop ⟨op (eG.functor.obj ⟨V, (F.map f.op.toLoc).toFunctor.obj x⟩).base⟩
            (eG.functor.obj ⟨V, (F.map f.op.toLoc).toFunctor.obj x⟩).fiber := by
          rw [normalConeObjectProperty_prop]
          exact hsrc
        have h3 := (N.prop _).prop_of_iso (asIso (eG.functor.map m).fiber) h2
        rwa [normalConeObjectProperty_prop] at h3
      have hk' : R' k := hk
      have hV : (eG.functor.obj ⟨V, (F.map f.op.toLoc).toFunctor.obj x⟩).base.left = V :=
        congrArg (fun W : Over U => W.left) (hbase ⟨V, (F.map f.op.toLoc).toFunctor.obj x⟩)
      have hfac : k.left = eqToHom hV ≫ f ≫ eqToHom hy.symm :=
        IsHomLift.fac' (Over.forget U) f k
      have hw : (Over.homMk g : Over.mk (g ≫ y.base.hom) ⟶ y.base).left = g := rfl
      have hk2 : k.left = eqToHom hV ≫ g := by
        rw [hfac]
        simp [f]
      let e : Over.mk (g ≫ y.base.hom) ⟶ (eG.functor.obj ⟨V,
          (F.map f.op.toLoc).toFunctor.obj x⟩).base :=
        Over.homMk (eqToHom hV.symm) (by
          rw [← Over.w k, hk2]
          simp
          rfl)
      have he : e ≫ k = (Over.homMk g : Over.mk (g ≫ y.base.hom) ⟶ y.base) := by
        apply Over.OverMorphism.ext
        simp [e, hk2]
      have := R'.downward_closed hk' e
      rwa [he] at this
    have h := hN y.fiber R' hR' (fun W g hg => by
      rw [normalConeObjectProperty_prop]
      exact hg)
    rwa [normalConeObjectProperty_prop] at h
  -- the comparison of the two full subcategories of the total categories
  have hai : ∀ (T : Scheme.{0}) (t : T ⟶ a.U),
      P.prop ⟨op T⟩ ((a.map.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) ↔ ∃ z : T ⟶ Cs, z ≫ i = t :=
    key
  let am : (schemeStack a.U).toSchPseudofunctor ⟶ F := a.map
  let im : (schemeStack Cs).toSchPseudofunctor ⟶ (schemeStack a.U).toSchPseudofunctor :=
    schemeStackMap i
  have hw : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : (schemeStack Cs).toSchPseudofunctor.obj T),
      P.prop T (((im ≫ am).app T).toFunctor.obj w) := fun T w =>
    (hai T.as.unop (w.down.as ≫ i)).2 ⟨w.down.as, rfl⟩
  let aC : StackInGroupoids.Hom (schemeStack Cs)
      ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z.X P, hPstack⟩ :=
    IntegralSubstack.fullSubstackLift P hPstack (im ≫ am) hw
  let square : (im ≫ am) ≅ aC ≫ P.ι :=
    strongTransIsoOfEq (im ≫ am) (aC ≫ P.ι) (fun _ => rfl)
      (projectiveCompletion_fullSubstackLift_vcomp_ι P hPstack (im ≫ am) hw).symm
  have hmono : Mono i := inferInstance
  have hpt : ∀ (T : Scheme.{0}) (z₁ z₂ : T ⟶ Cs), z₁ ≫ i = z₂ ≫ i → z₁ = z₂ := fun T z₁ z₂ h =>
    (cancel_mono i).1 h
  let L₁ := twoFibreProductLift a.map P.ι (schemeStackMap i) aC square
  have hL₁ : ∀ T, (L₁.app T).toFunctor.IsEquivalence := fun T => by
    have : (L₁.app T).toFunctor.Faithful :=
      ⟨fun _ => schemeStack_hom_subsingleton _ _ _ _ _⟩
    have : (L₁.app T).toFunctor.Full := ⟨fun {z₁ z₂} h => by
      have hz : schemeStackObj z₁ = schemeStackObj z₂ :=
        hpt _ _ _ (Discrete.eq_of_hom h.fst)
      refine ⟨(schemeStack_iso_mk hz).hom, CategoricalPullback.hom_ext ?_ ?_⟩
      · exact schemeStack_hom_subsingleton _ _ _ _ _
      · apply (P.prop T).fullyFaithfulι.map_injective
        have h1 := h.w
        have h2 := ((L₁.app T).toFunctor.map (schemeStack_iso_mk hz).hom).w
        have h3 : ((L₁.app T).toFunctor.map (schemeStack_iso_mk hz).hom).fst = h.fst :=
          schemeStack_hom_subsingleton _ _ _ _ _
        rw [h3] at h2
        exact (cancel_epi ((L₁.app T).toFunctor.obj z₁).iso.hom).1 (h2.symm.trans h1)⟩
    have : (L₁.app T).toFunctor.EssSurj := ⟨fun y => by
      have : (P.prop T).IsClosedUnderIsomorphisms := hPiso.isClosedUnderIsomorphisms T
      have hy : P.prop T ((a.map.app T).toFunctor.obj y.fst) :=
        (P.prop T).prop_of_iso y.iso.symm y.snd.property
      obtain ⟨z, hz⟩ := (hai T.as.unop (schemeStackObj y.fst)).1 hy
      let w : (schemeStack Cs).toSchPseudofunctor.obj T := ULift.up (Discrete.mk z)
      let e₁ : ((schemeStackMap i).app T).toFunctor.obj w ≅ y.fst :=
        schemeStack_iso_mk hz
      let e₂ : (aC.app T).toFunctor.obj w ≅ y.snd :=
        (P.prop T).fullyFaithfulι.preimageIso
          (X := (aC.app T).toFunctor.obj w) (Y := y.snd)
          ((a.map.app T).toFunctor.mapIso e₁ ≪≫ y.iso)
      exact ⟨w, ⟨CategoricalPullback.mkIso e₁ e₂ (by
        first | rfl | exact (Category.id_comp _).symm)⟩⟩⟩
    exact { }
  let L₂ := twoFibreProductLift P.ι a.map aC (schemeStackMap i) square.symm
  have hL₂ : ∀ T, (L₂.app T).toFunctor.IsEquivalence := fun T => by
    have : (L₂.app T).toFunctor.Faithful :=
      ⟨fun _ => schemeStack_hom_subsingleton _ _ _ _ _⟩
    have : (L₂.app T).toFunctor.Full := ⟨fun {z₁ z₂} h => by
      have hz : schemeStackObj z₁ = schemeStackObj z₂ :=
        hpt _ _ _ (Discrete.eq_of_hom h.snd)
      refine ⟨(schemeStack_iso_mk hz).hom, CategoricalPullback.hom_ext ?_ ?_⟩
      · apply (P.prop T).fullyFaithfulι.map_injective
        have h1 := h.w
        have h2 := ((L₂.app T).toFunctor.map (schemeStack_iso_mk hz).hom).w
        have h3 : ((L₂.app T).toFunctor.map (schemeStack_iso_mk hz).hom).snd = h.snd :=
          schemeStack_hom_subsingleton _ _ _ _ _
        rw [h3] at h2
        exact (cancel_mono ((L₂.app T).toFunctor.obj z₂).iso.hom).1 (h2.trans h1.symm)
      · exact schemeStack_hom_subsingleton _ _ _ _ _⟩
    have : (L₂.app T).toFunctor.EssSurj := ⟨fun y => by
      have : (P.prop T).IsClosedUnderIsomorphisms := hPiso.isClosedUnderIsomorphisms T
      have hy : P.prop T ((a.map.app T).toFunctor.obj y.snd) :=
        (P.prop T).prop_of_iso y.iso y.fst.property
      obtain ⟨z, hz⟩ := (hai T.as.unop (schemeStackObj y.snd)).1 hy
      let w : (schemeStack Cs).toSchPseudofunctor.obj T := ULift.up (Discrete.mk z)
      let e₁ : ((schemeStackMap i).app T).toFunctor.obj w ≅ y.snd :=
        schemeStack_iso_mk hz
      let e₂ : (aC.app T).toFunctor.obj w ≅ y.fst :=
        (P.prop T).fullyFaithfulι.preimageIso
          (X := (aC.app T).toFunctor.obj w) (Y := y.fst)
          ((a.map.app T).toFunctor.mapIso e₁ ≪≫ y.iso.symm)
      exact ⟨w, ⟨CategoricalPullback.mkIso e₂ e₁ (by
        change ((a.map.app T).toFunctor.map e₁.hom ≫ y.iso.inv) ≫ y.iso.hom = _
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        first | rfl | exact (Category.id_comp _).symm)⟩⟩⟩
    exact { }
  let e₁ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L₁
  let e₂ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L₂
  have hclosed : IsClosedImmersion (X := ⟨P.fullsubcategory,
      objectProperty_fullsubcategory_isGroupoid Z.X P, hPstack⟩) (Y := Z.X) P.ι := by
    refine HodgeAtoms.closedImmersion_descends_from_smoothAtlas _ a ?_
    have h0 := schemeStackMap_isClosedImmersion i
    have h1 := IsRepresentableWith.comp_equivalence e₂.symm h0
    refine isRepresentableWith_of_iso ?_ h1
    have hs : e₂.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} P.ι a.map ≅ schemeStackMap i := by
      rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom]
      exact twoFibreProductLift_sndIso _ _ _ _ _
    exact whiskerLeftIso e₂.inv hs.symm ≪≫ (associator _ _ _).symm ≪≫
      whiskerRightIso e₂.counit _ ≪≫ leftUnitor _
  let V : ClosedSubstack Z.X :=
    { objects := P
      isClosedUnderIsomorphisms := hPiso
      isClosedUnderMapObj := hPmap
      isStack := hPstack
      isClosedImmersion := hclosed }
  let ιQ := Pseudofunctor.CoGrothendieck.map P.ι
  let ιN := Pseudofunctor.CoGrothendieck.map N.ι
  have : ∀ W, ((P.ι).app W).toFunctor.Faithful := fun W => (P.prop W).faithful_ι
  have : ∀ W, ((P.ι).app W).toFunctor.Full := fun W => (P.prop W).full_ι
  have : ∀ W, ((N.ι).app W).toFunctor.Faithful := fun W => (N.prop W).faithful_ι
  have : ∀ W, ((N.ι).app W).toFunctor.Full := fun W => (N.prop W).full_ι
  have : ιQ.Faithful := coGrothendieck_map_faithful P.ι (fun U => inferInstance)
  have : ιQ.Full := coGrothendieck_map_full P.ι (fun U => inferInstance)
  have : ιN.Faithful := coGrothendieck_map_faithful N.ι (fun U => inferInstance)
  have : ιN.Full := coGrothendieck_map_full N.ι (fun U => inferInstance)
  have hq : ∀ q : P.fullsubcategory.CoGrothendieck,
      N.prop ⟨op (eG.functor.obj (ιQ.obj q)).base⟩ (eG.functor.obj (ιQ.obj q)).fiber := by
    intro q
    rw [normalConeObjectProperty_prop]
    exact q.fiber.property
  let E₀ : P.fullsubcategory.CoGrothendieck → N.fullsubcategory.CoGrothendieck := fun q =>
    ⟨(eG.functor.obj (ιQ.obj q)).base, ⟨(eG.functor.obj (ιQ.obj q)).fiber, hq q⟩⟩
  let E : P.fullsubcategory.CoGrothendieck ⥤ N.fullsubcategory.CoGrothendieck :=
    { obj := E₀
      map := fun {q q'} m => ιN.preimage (X := E₀ q) (Y := E₀ q') (eG.functor.map (ιQ.map m))
      map_id := fun q => by
        apply ιN.map_injective
        refine (ιN.map_preimage _).trans (Eq.trans ?_ (ιN.map_id _).symm)
        exact (congrArg eG.functor.map (ιQ.map_id q)).trans (eG.functor.map_id _)
      map_comp := fun m m' => by
        apply ιN.map_injective
        refine (ιN.map_preimage _).trans (Eq.trans ?_ (ιN.map_comp _ _).symm)
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (ιN.map_preimage _).symm (ιN.map_preimage _).symm)
        exact (congrArg eG.functor.map (ιQ.map_comp m m')).trans (eG.functor.map_comp _ _) }
  let incE : E ⋙ ιN ≅ ιQ ⋙ eG.functor :=
    NatIso.ofComponents (fun q => Iso.refl _) (fun m => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact ιN.map_preimage _)
  have : (ιQ ⋙ eG.functor).Full := inferInstance
  have : E.Faithful := Functor.Faithful.of_comp_iso incE
  have : E.Full := Functor.Full.of_comp_faithful_iso incE
  have : E.EssSurj := ⟨fun y => by
    let z := eG.inverse.obj (ιN.obj y)
    have hz : P.prop ⟨op z.base⟩ z.fiber := by
      have hy : R (ιN.obj y) := by
        have := y.fiber.property
        rwa [normalConeObjectProperty_prop] at this
      exact hR (eG.counitIso.hom.app (ιN.obj y)) hy
    exact ⟨⟨z.base, ⟨z.fiber, hz⟩⟩, ⟨ιN.preimageIso (incE.app _ ≪≫
      eG.counitIso.app (ιN.obj y))⟩⟩⟩
  have : E.IsEquivalence := { }
  have hEmap : ∀ {x y} (m : x ⟶ y), ιN.map (E.map m) = eG.functor.map (ιQ.map m) :=
    fun m => ιN.map_preimage _
  refine ⟨V, E.asEquivalence, P.ι, fun T x => Iff.rfl, fun _ => rfl, fun x => ?_,
    fun {x y} m => ?_, ⟨incE.symm, fun x => ?_⟩, hclosed, aC, square, ?_⟩
  · exact hbase (ιQ.obj x)
  · have h2 := hlift (ιQ.map m)
    rw [← hEmap m] at h2
    exact h2
  · have h : (eG.functor.obj (ιQ.obj x)).base.left = x.base :=
      congrArg (fun W : Over U => W.left) (hbase (ιQ.obj x))
    exact IsHomLift.id h
  · obtain ⟨cart, hcart⟩ : ∃ cart : Bicategory.Equivalence (schemeStack Cs).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{1, 0} a.map P.ι), cart.hom = L₁ :=
      ⟨e₁, Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom L₁⟩
    obtain ⟨chom, cinv, cunit, ccounit, ctri⟩ := cart
    subst hcart
    exact ⟨⟨L₁, cinv, cunit, ccounit, ctri⟩, twoFibreProductLift_fstIso _ _ _ _ _,
      twoFibreProductLift_sndIso _ _ _ _ _, twoFibreProductLift_comm _ _ _ _ _⟩

end HodgeAtoms.Stack
