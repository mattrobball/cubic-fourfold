module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Diagonal
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.smooth_cover_lfp

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

/-- For any morphism of stacks `f`, the relative diagonal has projections back to the
identity, compatible with the comparison 2-morphism of the 2-fibre product. -/
theorem relativeStackDiagonal_projection_isos_general {F G : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) :
    ∃ (eA : relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f ≅ 𝟙 F)
      (eB : relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f ≅ 𝟙 F),
      eA.hom ▷ f =
        (α_ (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f) f).hom ≫
          (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f) ◁
            (twoFibreProductComm.{u, u + 1} f f).hom ≫
          (α_ (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f) f).inv ≫ eB.hom ▷ f := by
  obtain ⟨eA, eB, he⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1} f f F).1 (𝟙 _) (𝟙 _) (Iso.refl _))
  simp only [Iso.refl_hom, Category.comp_id] at he
  exact ⟨eA, eB, he⟩

/-- The value of a morphism between scheme stacks at a scheme point is the
point given by composing with the underlying scheme morphism. -/
theorem schemeStackStrongTrans_app_mapObj {T U W : Scheme.{u}}
    (a : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (p : W ⟶ T) :
    (a.app ⟨op W⟩).toFunctor.obj (StacksBridge.mapObj p) =
      StacksBridge.mapObj (p ≫ yoneda.preimage (homOfStrongTrans a)) := by
  apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op W)).injective
  have hmap : homOfStrongTrans a =
      yoneda.map (yoneda.preimage (homOfStrongTrans a)) :=
    (yoneda.map_preimage _).symm
  have h2 : (homOfStrongTrans a).app (op W) p =
      p ≫ yoneda.preimage (homOfStrongTrans a) := by
    conv_lhs => rw [hmap]
    exact rfl
  simp only [StacksBridge.mapObj_eq]
  rw [← homOfStrongTrans_app a (op W) p, h2]
  exact rfl

/-- A monomorphism of presheaves to a representable presheaf is separated. -/
theorem isSeparatedHom_of_mono_presheaf {F : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : F ⟶ yoneda.obj T) [Mono q] : IsSeparatedHom q := by
  rw [isSeparatedHom_iff]
  haveI : IsIso (Limits.pullback.diagonal q) := inferInstance
  refine ⟨Functor.relativelyRepresentable.of_isIso _ _, fun {a b} g fst snd h => ?_⟩
  haveI : IsIso (yoneda.map snd) := h.isIso_snd_of_isIso
  haveI : IsIso snd := Yoneda.fullyFaithful.isIso_of_isIso_map snd
  exact inferInstance

/-- The pointwise isomorphism presheaf of two maps to a scheme stack is the
functor of points of the equalizer of the underlying scheme morphisms. -/
theorem isomPointwise_schemeStack_iso_yonedaEqualizer {T U : Scheme.{u}}
    (a b : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor) :
    ∃ e : StacksBridge.isomPointwise a b ≅
        yoneda.obj (Limits.equalizer (yoneda.preimage (homOfStrongTrans a))
          (yoneda.preimage (homOfStrongTrans b))),
      e.hom ≫ yoneda.map (Limits.equalizer.ι _ _) =
        StacksBridge.isomPointwiseToBase a b := by
  classical
  set α := yoneda.preimage (homOfStrongTrans a) with hα
  set β := yoneda.preimage (homOfStrongTrans b) with hβ
  have key : ∀ {X : Scheme.{u}ᵒᵖ} (t : (StacksBridge.isomPointwise a b).obj X),
      t.1 ≫ α = t.1 ≫ β := by
    intro X t
    have h := hom_eq (yoneda.obj U) t.2.hom
    rw [schemeStackStrongTrans_app_mapObj a t.1,
      schemeStackStrongTrans_app_mapObj b t.1] at h
    simp only [StacksBridge.mapObj_eq] at h
    exact h
  let ecomp : ∀ X : Scheme.{u}ᵒᵖ, (StacksBridge.isomPointwise a b).obj X ≃
      (yoneda.obj (Limits.equalizer α β)).obj X := fun X =>
    { toFun := fun t => Limits.equalizer.lift t.1 (key t)
      invFun := fun w => ⟨w ≫ Limits.equalizer.ι α β, eqToIso (by
        rw [schemeStackStrongTrans_app_mapObj a (w ≫ Limits.equalizer.ι α β),
          schemeStackStrongTrans_app_mapObj b (w ≫ Limits.equalizer.ι α β)]
        congr 1
        rw [Category.assoc, Category.assoc, Limits.equalizer.condition])⟩
      left_inv := by
        rintro ⟨p, i⟩
        refine Sigma.ext (Limits.equalizer.lift_ι _ _) ?_
        dsimp only
        have e : ((a.app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj
              (Limits.equalizer.lift p (key ⟨p, i⟩) ≫ Limits.equalizer.ι α β)) ≅
            (b.app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj
              (Limits.equalizer.lift p (key ⟨p, i⟩) ≫ Limits.equalizer.ι α β))) =
          ((a.app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj p) ≅
            (b.app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj p)) :=
          congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj q) ≅
            (b.app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj q))
            (Limits.equalizer.lift_ι _ _)
        refine (heq_of_eq ?_).trans (cast_heq e.symm i)
        apply Iso.ext
        exact Discrete.hom_eq
      right_inv := by
        intro w
        apply Limits.equalizer.hom_ext
        simp }
  let eiso : ∀ X : Scheme.{u}ᵒᵖ, (StacksBridge.isomPointwise a b).obj X ≅
      (yoneda.obj (Limits.equalizer α β)).obj X := fun X =>
    ⟨TypeCat.ofHom (ecomp X).toFun, TypeCat.ofHom (ecomp X).invFun,
      by refine ConcreteCategory.ext_apply fun t => ?_; exact (ecomp X).left_inv t,
      by refine ConcreteCategory.ext_apply fun t => ?_; exact (ecomp X).right_inv t⟩
  refine ⟨NatIso.ofComponents eiso (fun {X Y} f => ?_), ?_⟩
  · refine ConcreteCategory.ext_apply fun t => ?_
    simp only [NatIso.ofComponents_hom_app]
    show Limits.equalizer.lift ((StacksBridge.isomPointwise a b).map f t).1 _ =
      f.unop ≫ Limits.equalizer.lift t.1 _
    simp only [StacksBridge.isomPointwise_map_apply]
    apply Limits.equalizer.hom_ext
    simp [Category.assoc]
  · apply NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun t => ?_
    rw [StacksBridge.isomPointwiseToBase_app]
    simp only [NatIso.ofComponents_hom_app]
    show Limits.equalizer.lift t.1 _ ≫ Limits.equalizer.ι α β = t.1
    exact Limits.equalizer.lift_ι _ _

/-- The relative diagonal of a morphism from a scheme has separated and
unramified projections: the test pullback of the diagonal is the isomorphism space of
two maps to the scheme, which is a closed subscheme of the test scheme. -/
theorem hasSeparatedUnramifiedDiagonal_schemeStack
    {U : Scheme.{u}} {S : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom (schemeStack U) S) (hS : IsAlgebraicStack S) :
    HasSeparatedUnramifiedDiagonal (X := schemeStack U) (S := S) q := by
  classical
  rw [hasSeparatedUnramifiedDiagonal_iff]
  refine ⟨fun T => (schemeStack U).isGroupoid T,
    fun T => twoFibreProduct_isGroupoid.{u, u + 1} q q
      (fun T => (schemeStack U).isGroupoid T) (fun T => (schemeStack U).isGroupoid T) T, ?_⟩
  intro T t
  set a := t ≫ TauCeti.Stack.twoFiberProduct.fst q q with ha
  set b := t ≫ TauCeti.Stack.twoFiberProduct.snd q q with hb
  obtain ⟨eA, eB, hcompat⟩ := relativeStackDiagonal_projection_isos_general q
  obtain ⟨R, S₀, U₀, m, s, i, hS₀, hm, hs, hpb⟩ :=
    relativeDiagonalTest_isomPullback (schemeStack_isDeligneMumford U).isAlgebraicStack hS q
      (relativeStackDiagonal q) eA eB hcompat T t
  obtain ⟨eS, heS1, -⟩ := StacksBridge.isomSpace_iso_isomPointwise S₀
  obtain ⟨eP, heP⟩ := isomPointwise_schemeStack_iso_yonedaEqualizer a b
  set eS' : S₀.isomSpace ≅ yoneda.obj (Limits.equalizer (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) := eS ≪≫ eP with heS'def
  have heS'toBase : eS'.hom ≫ yoneda.map (Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) = S₀.isomToBase := by
    ext X s
    obtain ⟨iiso, hiiso⟩ := heS1 X s
    have happ := ConcreteCategory.congr_hom (NatTrans.congr_app heP X)
      ⟨S₀.isomToBase.app X s, iiso⟩
    show eP.hom.app X (eS.hom.app X s) ≫ Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b)) =
      S₀.isomToBase.app X s
    rw [hiiso]
    rw [StacksBridge.isomPointwiseToBase_app] at happ
    exact happ
  set m' : yoneda.obj (Limits.equalizer (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) ⟶ U₀.isomSpace := eS'.inv ≫ m with hm'def
  have hm'toBase : m' ≫ U₀.isomToBase = yoneda.map (Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) := by
    rw [hm'def, Category.assoc, hm, ← heS'toBase, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hιR : i ≫ S₀.isomToBase = R.toBase := by
    rw [← hm, ← Category.assoc, hpb.w, Category.assoc, hs, Category.comp_id]
  set pair : yoneda.obj (Limits.equalizer (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) ⟶ U₀.isomSpace ⨯ U₀.isomSpace :=
    Limits.prod.lift m' (yoneda.map (Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) ≫ s) with hpairdef
  obtain ⟨Ua, aa, haa⟩ := (relativeDiagonalTest_isomSpace_algebraic U₀).exists_etaleAtlas
  have hpres := TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.locallyOfFiniteType_diag
    (relativeDiagonalTest_isomSpace_algebraic U₀).representableDiagonal haa
  set E0 := hpres.rep.pullback pair with hE0def
  set sndE0 := hpres.rep.snd pair with hsndE0def
  set fstE0 := hpres.rep.fst pair with hfstE0def
  have hpbdiag : IsPullback fstE0 (yoneda.map sndE0) (Limits.diag U₀.isomSpace) pair :=
    hpres.rep.isPullback pair
  have hlft_snd : LocallyOfFiniteType sndE0 := hpres.property_snd pair
  have hmono_snd : Mono sndE0 := by
    have hmonoY : Mono (yoneda.map sndE0) := by
      have hmonoDiag : Mono (Limits.diag U₀.isomSpace) := by
        have hsplit : IsSplitMono (Limits.diag U₀.isomSpace) :=
          ⟨⟨Limits.prod.fst, by simp⟩⟩
        infer_instance
      haveI := hmonoDiag
      exact hpbdiag.mono_snd_of_mono
    refine ⟨fun {Z} g h hh => ?_⟩
    apply yoneda.map_injective
    have hh2 : yoneda.map (g ≫ sndE0) = yoneda.map (h ≫ sndE0) := by rw [hh]
    rw [Functor.map_comp, Functor.map_comp] at hh2
    exact (cancel_mono (yoneda.map sndE0)).mp hh2
  haveI : Mono sndE0 := hmono_snd
  haveI : Mono (Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) := inferInstance
  haveI : LocallyOfFiniteType (Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) := inferInstance
  haveI : LocallyOfFiniteType sndE0 := hlft_snd
  have hlftT : LocallyOfFiniteType (sndE0 ≫ Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) := inferInstance
  haveI := hlftT
  have hunram : Unramified (sndE0 ≫ Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) := inferInstance
  set φhom : R.space ⟶ yoneda.obj E0 :=
    Limits.pullback.lift (i ≫ m) (i ≫ eS'.hom) (by
      apply Limits.prod.hom_ext
      · calc ((i ≫ m) ≫ Limits.diag U₀.isomSpace) ≫ Limits.prod.fst = i ≫ m := by
              simp
          _ = ((i ≫ eS'.hom) ≫ pair) ≫ Limits.prod.fst := by
              simp [hpairdef, hm'def, Category.assoc]
      · calc ((i ≫ m) ≫ Limits.diag U₀.isomSpace) ≫ Limits.prod.snd = i ≫ m := by
              simp
          _ = R.toBase ≫ s := hpb.w
          _ = ((i ≫ eS'.hom) ≫ pair) ≫ Limits.prod.snd := by
              have h1 : (i ≫ eS'.hom) ≫ pair ≫ Limits.prod.snd =
                  (i ≫ S₀.isomToBase) ≫ s := by
                calc (i ≫ eS'.hom) ≫ pair ≫ Limits.prod.snd
                    = (i ≫ eS'.hom) ≫ (yoneda.map
                        (Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a))
                          (yoneda.preimage (homOfStrongTrans b))) ≫ s) := by
                      rw [Category.assoc, hpairdef, Limits.prod.lift_snd, ← Category.assoc]
                  _ = ((i ≫ eS'.hom) ≫ yoneda.map
                        (Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a))
                          (yoneda.preimage (homOfStrongTrans b)))) ≫ s :=
                      (Category.assoc _ _ _).symm
                  _ = (i ≫ S₀.isomToBase) ≫ s :=
                      congrArg (· ≫ s) (by rw [Category.assoc, heS'toBase])
              exact (congrArg (· ≫ s) hιR).symm.trans h1.symm) ≫
      hpbdiag.isoPullback.inv with hφhomdef
  set φinv : yoneda.obj E0 ⟶ R.space :=
    hpb.lift (hpbdiag.isoPullback.hom ≫
        Limits.pullback.snd (Limits.diag U₀.isomSpace) pair ≫ eS'.inv)
      (yoneda.map (sndE0 ≫ Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b)))) (by
        calc (hpbdiag.isoPullback.hom ≫
              Limits.pullback.snd (Limits.diag U₀.isomSpace) pair ≫ eS'.inv) ≫ m
            = yoneda.map sndE0 ≫ m' := by
              rw [hm'def, Category.assoc]
              exact congrArg (· ≫ (eS'.inv ≫ m)) hpbdiag.isoPullback_hom_snd
          _ = fstE0 := by
              have hw := congrArg (· ≫ Limits.prod.fst)
                hpbdiag.w
              simpa [hpairdef] using hw.symm
          _ = yoneda.map sndE0 ≫ pair ≫ Limits.prod.snd := by
              have hw := congrArg (· ≫ Limits.prod.snd)
                hpbdiag.w
              simpa using hw
          _ = yoneda.map (sndE0 ≫ Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) ≫ s := by
              simp [hpairdef, Category.assoc]) with hφinvdef
  have hφ1 : φhom ≫ φinv = 𝟙 R.space := by
    apply hpb.hom_ext <;>
      simp [hφhomdef, hφinvdef, hιR, heS'toBase, hpb.w]
  have hφ2 : φinv ≫ φhom = 𝟙 (yoneda.obj E0) := by
    apply hpbdiag.hom_ext
    · calc (φinv ≫ φhom) ≫ fstE0
          = yoneda.map sndE0 ≫ yoneda.map
              (Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a))
                (yoneda.preimage (homOfStrongTrans b))) ≫ s := by
            simp [hφinvdef, hφhomdef, hpb.w, heS'toBase, hιR]
        _ = yoneda.map sndE0 ≫ pair ≫ Limits.prod.snd := by simp [hpairdef]
        _ = fstE0 := by
            have hw := congrArg (· ≫ Limits.prod.snd) hpbdiag.w
            simpa using hw.symm
        _ = 𝟙 _ ≫ fstE0 := (Category.id_comp _).symm
    · simp [hφhomdef, hφinvdef, hιR, heS'toBase, hpb.w, hpbdiag.w]
  set φ : R.space ≅ yoneda.obj E0 := ⟨φhom, φinv, hφ1, hφ2⟩ with hφdef
  have hover : φ.hom ≫ yoneda.map (sndE0 ≫ Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) = R.toBase := by
    calc φ.hom ≫ yoneda.map (sndE0 ≫ Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b)))
        = (i ≫ eS'.hom) ≫ yoneda.map (Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b))) := by
          simp [hφdef, hφhomdef, Category.assoc]
      _ = R.toBase := by rw [Category.assoc, heS'toBase, hιR]
  refine ⟨R, ?_, ?_⟩
  · have hmonoR : Mono R.toBase := by
      rw [← hover]
      haveI : Mono (yoneda.map (sndE0 ≫ Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b)))) := inferInstance
      refine ⟨fun {Z} f g hh => ?_⟩
      rw [← Category.assoc, ← Category.assoc] at hh
      have hh2 : f ≫ φ.hom = g ≫ φ.hom :=
        (cancel_mono (yoneda.map (sndE0 ≫ Limits.equalizer.ι
          (yoneda.preimage (homOfStrongTrans a))
          (yoneda.preimage (homOfStrongTrans b))))).mp hh
      have hh3 : f ≫ φ.hom ≫ φ.inv = g ≫ φ.hom ≫ φ.inv := congrArg (· ≫ φ.inv) hh2
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh3
      exact hh3
    haveI := hmonoR
    exact isSeparatedHom_of_mono_presheaf R.toBase
  · have hViaE0 : HoldsViaSome @Unramified
        (yoneda.map (sndE0 ≫ Limits.equalizer.ι (yoneda.preimage (homOfStrongTrans a)) (yoneda.preimage (homOfStrongTrans b)))) :=
      ⟨⟨E0, 𝟙 _, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, by
        simpa using hunram⟩
    refine holdsViaSome_of_iso_over φ.symm ?_ hViaE0
    calc φ.inv ≫ R.toBase
        = φ.inv ≫ (φ.hom ≫ yoneda.map (sndE0 ≫ Limits.equalizer.ι
            (yoneda.preimage (homOfStrongTrans a))
            (yoneda.preimage (homOfStrongTrans b)))) := by rw [hover]
      _ = yoneda.map (sndE0 ≫ Limits.equalizer.ι
            (yoneda.preimage (homOfStrongTrans a))
            (yoneda.preimage (homOfStrongTrans b))) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end HodgeAtoms.Stack
