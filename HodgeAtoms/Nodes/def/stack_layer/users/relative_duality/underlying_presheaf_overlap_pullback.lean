module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# Pullbacks in the small étale site of a stack, with underlying presheaf pullback

New-layer restatement (over all schemes of a universe `u`, no base) of the old
`underlyingPresheafOverlapPullback` (stated there over `Spec ℂ` at universe 0; nothing in it uses
the complex numbers).
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a pseudofunctor `X` on all schemes (no stack, descent or Deligne--Mumford hypothesis) and
a cospan `a : U₁ ⟶ W`, `b : U₂ ⟶ W` of its small étale site `X_et`, there are an object `P` and
morphisms `p₁ : P ⟶ U₁`, `p₂ : P ⟶ U₂` with `p₁ ≫ a = p₂ ≫ b` forming a limit cone in `X_et`,
and the induced square of underlying presheaves of sets of the algebraic spaces is a pullback. -/
@[blueprint "def.stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback"]
theorem underlyingPresheafOverlapPullback (X : SchPseudofunctor.{u})
    (U₁ U₂ W : AlgebraicSpaceEtaleObject X)
    (a : U₁ ⟶ W) (b : U₂ ⟶ W) :
    ∃ (P : AlgebraicSpaceEtaleObject X) (p₁ : P ⟶ U₁) (p₂ : P ⟶ U₂)
      (h : p₁ ≫ a = p₂ ≫ b),
      (∃ (_ : IsLimit (PullbackCone.mk p₁ p₂ h)),
        IsPullback (EtaleSiteHom.φ p₁).hom (EtaleSiteHom.φ p₂).hom
          (EtaleSiteHom.φ a).hom (EtaleSiteHom.φ b).hom) := by
  let aφ : U₁.V.obj ⟶ W.V.obj := (EtaleSiteHom.φ a).hom
  let bφ : U₂.V.obj ⟶ W.V.obj := (EtaleSiteHom.φ b).hom
  let PV_obj : SchemePresheaf.{u} := pullback aφ bφ
  have hPV : IsAlgebraicSpace PV_obj :=
    isAlgebraicSpace_pullback aφ bφ U₁.V.property U₂.V.property W.V.property
  let PV : AlgSpace.{u} := ⟨PV_obj, hPV⟩
  let π₁ : PV ⟶ U₁.V := ⟨pullback.fst aφ bφ⟩
  let π₂ : PV ⟶ U₂.V := ⟨pullback.snd aφ bφ⟩
  have hπ_hom : π₁.hom ≫ aφ = π₂.hom ≫ bφ := pullback.condition
  have hπ : π₁ ≫ EtaleSiteHom.φ a = π₂ ≫ EtaleSiteHom.φ b := by
    ext : 1
    exact hπ_hom
  have hπ_app : ∀ (c : Scheme.{u}ᵒᵖ) (y : PV_obj.obj c),
      aφ.app c (π₁.hom.app c y) = bφ.app c (π₂.hom.app c y) := fun c y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hπ_hom c) y
  let pv : (ofAlgSpace PV).toSchPseudofunctor.StrongTrans X :=
    HodgeAtoms.Stack.ofPresheafHom π₁.hom ≫
      (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X)
  let isoOfEq : ∀ {F : SchemePresheaf.{u}} {c : Scheme.{u}ᵒᵖ} {x y : F.obj c},
      x = y → (ULift.up (Discrete.mk x) ≅ ULift.up (Discrete.mk y)) :=
    fun h => ⟨⟨h⟩, ⟨h.symm⟩, Discrete.hom_eq, Discrete.hom_eq⟩
  have map_self_id : ∀ {F : SchemePresheaf.{u}} {c : Scheme.{u}ᵒᵖ}
      {B : Type (u + 1)} [Category.{u} B]
      (G : ULift.{u + 1} (Discrete (F.obj c)) ⥤ B) (x : F.obj c)
      (p : ULift.up (Discrete.mk x) ⟶ ULift.up (Discrete.mk x)),
      G.map p = 𝟙 (G.obj (ULift.up (Discrete.mk x))) := by
    intro F c B _ G x p
    rw [show p = 𝟙 _ from Discrete.hom_eq, CategoryTheory.Functor.map_id]
  have map_eq_hom : ∀ {A B : AlgebraicSpaceEtaleObject X} (f : A ⟶ B) {c : Scheme.{u}ᵒᵖ}
      {x₁ x₂ : A.V.obj.obj c} (h : x₁ = x₂),
      (A.v.app ⟨c⟩).toFunctor.map (⟨h⟩ : ULift.up (Discrete.mk x₁) ⟶ ULift.up (Discrete.mk x₂)) ≫
          (f.α c x₂).hom =
        (f.α c x₁).hom ≫ (B.v.app ⟨c⟩).toFunctor.map
          (⟨congrArg (f.φ.hom.app c) h⟩ :
            ULift.up (Discrete.mk (f.φ.hom.app c x₁)) ⟶ ULift.up (Discrete.mk (f.φ.hom.app c x₂))) := by
    rintro A B f c x₁ x₂ rfl
    erw [map_self_id ((A.v.app ⟨c⟩).toFunctor) x₁ _,
      map_self_id ((B.v.app ⟨c⟩).toFunctor) (f.φ.hom.app c x₁) _,
      Category.id_comp, Category.comp_id]
  have map_nat : ∀ {A : AlgebraicSpaceEtaleObject X} {c c' : Scheme.{u}ᵒᵖ} (u : c ⟶ c')
      {x₁ x₂ : A.V.obj.obj c} (h : x₁ = x₂),
      (A.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₁)) ≫
          (X.map u.toLoc).toFunctor.map
            ((A.v.app ⟨c⟩).toFunctor.map (⟨h⟩ : ULift.up (Discrete.mk x₁) ⟶ ULift.up (Discrete.mk x₂))) =
        (A.v.app ⟨c'⟩).toFunctor.map
            (⟨congrArg (A.V.obj.map u) h⟩ :
              ULift.up (Discrete.mk (A.V.obj.map u x₁)) ⟶ ULift.up (Discrete.mk (A.V.obj.map u x₂))) ≫
          (A.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₂)) := by
    rintro A c c' u x₁ x₂ rfl
    erw [map_self_id ((A.v.app ⟨c⟩).toFunctor) x₁ _,
      map_self_id ((A.v.app ⟨c'⟩).toFunctor) (A.V.obj.map u x₁) _,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have pv_nat : ∀ {c c' : Scheme.{u}ᵒᵖ} (u : c ⟶ c') (y : PV_obj.obj c),
      (pv.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk y)) =
        (U₁.v.app ⟨c'⟩).toFunctor.map
          (⟨by exact NatTrans.naturality_apply π₁.hom u y⟩ :
            ULift.up (Discrete.mk (π₁.hom.app c' (PV_obj.map u y))) ⟶
              ULift.up (Discrete.mk (U₁.V.obj.map u (π₁.hom.app c y)))) ≫
        (U₁.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (π₁.hom.app c y))) := by
    intro c c' u y
    change ((HodgeAtoms.Stack.ofPresheafHom π₁.hom ≫
        (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X)).naturality u.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk y)) = _
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  have hpv_etale : IsRepresentableWith (HoldsViaSome @Etale) pv := by
    refine ⟨?_, U₁.isEtale.2.1, ?_⟩
    · intro T
      exact ⟨fun {x y} k =>
        ⟨⟨homOfEq PV_obj (hom_eq PV_obj k).symm, Discrete.hom_eq, Discrete.hom_eq⟩⟩⟩
    · intro T t
      obtain ⟨R₁, hR₁⟩ := U₁.isEtale.2.2 T t
      obtain ⟨R₂, hR₂⟩ := U₂.isEtale.2.2 T t
      obtain ⟨RW, hRW⟩ := W.isEtale.2.2 T t
      have eq_of_equiv_iso : ∀ {A : AlgebraicSpaceEtaleObject X} (R : SpaceRep A.v t)
          (c : Scheme.{u}ᵒᵖ) {z₁ z₂ : R.space.obj c},
          Nonempty ((R.equiv c).obj (ULift.up (Discrete.mk z₁)) ≅
            (R.equiv c).obj (ULift.up (Discrete.mk z₂))) → z₁ = z₂ := by
        intro A R c z₁ z₂ ⟨e⟩
        have := R.isEquivalence c
        exact hom_eq R.space ((R.equiv c).preimage e.hom)
      have cp_hom_eq : ∀ {F : SchemePresheaf.{u}}
          {v : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).StrongTrans X} {c : Scheme.{u}ᵒᵖ}
          {d₁ d₂ : CategoricalPullback (v.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor}
          (k₁ k₂ : d₁ ⟶ d₂), k₁ = k₂ := fun k₁ k₂ =>
        CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq
      have tfp_iso_hom : ∀ {F : SchPseudofunctor.{u}} (f : F.StrongTrans X) {c c' : Scheme.{u}ᵒᵖ}
          (u : c ⟶ c') (d : CategoricalPullback (f.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor),
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj d).iso.hom =
            (f.naturality u.toLoc).hom.toNatTrans.app d.fst ≫
              (X.map u.toLoc).toFunctor.map d.iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app d.snd := by
        intro F f c c' u d
        rfl
      -- Functorial map on categorical pullbacks induced by a morphism `e : U ⟶ W` of `X_et`
      let induceFun : ∀ (U : AlgebraicSpaceEtaleObject X) (e : U ⟶ W) (c : Scheme.{u}ᵒᵖ),
          CategoricalPullback (U.v.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor ⥤
            CategoricalPullback (W.v.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor :=
        fun U e c =>
          { obj := fun d =>
              ⟨ULift.up (Discrete.mk (e.φ.hom.app c (pt U.V.obj d.fst))), d.snd,
                (e.α c (pt U.V.obj d.fst)).symm ≪≫ d.iso⟩
            map := fun {d₁ d₂} k =>
              { fst := ⟨congrArg (e.φ.hom.app c) (hom_eq U.V.obj k.fst)⟩
                snd := k.snd
                w := by
                  rcases d₁ with ⟨⟨⟨x₁⟩⟩, ⟨⟨s₁⟩⟩, i₁⟩
                  rcases d₂ with ⟨⟨⟨x₂⟩⟩, ⟨⟨s₂⟩⟩, i₂⟩
                  have hx : x₁ = x₂ := hom_eq U.V.obj k.fst
                  have hs : s₁ = s₂ := hom_eq (yoneda.obj T) k.snd
                  subst hx
                  subst hs
                  have kw := k.w
                  erw [map_self_id ((U.v.app ⟨c⟩).toFunctor) x₁ k.fst,
                    map_self_id ((t.app ⟨c⟩).toFunctor) s₁ k.snd,
                    Category.id_comp, Category.comp_id] at kw
                  change i₂.hom = i₁.hom at kw
                  erw [map_self_id ((W.v.app ⟨c⟩).toFunctor) (e.φ.hom.app c x₁) _,
                    map_self_id ((t.app ⟨c⟩).toFunctor) s₁ k.snd,
                    Category.id_comp, Category.comp_id]
                  change (e.α c x₁).inv ≫ i₂.hom = (e.α c x₁).inv ≫ i₁.hom
                  rw [kw] }
            map_id := fun _ => cp_hom_eq _ _
            map_comp := fun _ _ => cp_hom_eq _ _ }
      -- Compatibility of `induceFun` with restriction along `u : c ⟶ c'`
      have induceFun_nat : ∀ (U : AlgebraicSpaceEtaleObject X) (e : U ⟶ W)
          {c c' : Scheme.{u}ᵒᵖ} (u : c ⟶ c')
          (d : CategoricalPullback (U.v.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor),
          Nonempty ((induceFun U e c').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U.v t u).obj d) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} W.v t u).obj ((induceFun U e c).obj d)) := by
        intro U e c c' u d
        rcases d with ⟨⟨⟨x⟩⟩, ⟨⟨s⟩⟩, i⟩
        refine ⟨CategoricalPullback.mkIso
          (isoOfEq (NatTrans.naturality_apply e.φ.hom u x)) (Iso.refl _) ?_⟩
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
        change (W.v.app ⟨c'⟩).toFunctor.map
              (⟨NatTrans.naturality_apply e.φ.hom u x⟩ :
                ULift.up (Discrete.mk (e.φ.hom.app c' (U.V.obj.map u x))) ⟶
                  ULift.up (Discrete.mk (W.V.obj.map u (e.φ.hom.app c x)))) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} W.v t u).obj
              ((induceFun U e c).obj ⟨⟨⟨x⟩⟩, ⟨⟨s⟩⟩, i⟩)).iso.hom =
          (e.α c' (U.V.obj.map u x)).inv ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U.v t u).obj ⟨⟨⟨x⟩⟩, ⟨⟨s⟩⟩, i⟩).iso.hom
        rw [tfp_iso_hom W.v u, tfp_iso_hom U.v u]
        dsimp only [induceFun]
        erw [Iso.trans_hom (e.α c x).symm i, Iso.symm_hom (e.α c x),
          CategoryTheory.Functor.map_comp (X.map u.toLoc).toFunctor (e.α c x).inv i.hom]
        apply (cancel_epi (e.α c' (U.V.obj.map u x)).hom).1
        have hnat := e.α_naturality u x
        erw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
          Category.assoc ((e.α c' (U.V.obj.map u x)).hom), ← hnat]
        erw [Category.assoc, Category.assoc, Category.assoc,
          ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]
        rfl
      -- Induced presheaf map `R.space ⟶ RW.space` over `yoneda.obj T`
      have mkInduced : ∀ (U : AlgebraicSpaceEtaleObject X) (e : U ⟶ W) (R : SpaceRep U.v t),
          ∃ (f : R.space ⟶ RW.space),
            f ≫ RW.toBase = R.toBase ∧
            ∀ (c : Scheme.{u}ᵒᵖ) (r : R.space.obj c),
              Nonempty ((RW.equiv c).obj (ULift.up (Discrete.mk (f.app c r))) ≅
                (induceFun U e c).obj ((R.equiv c).obj (ULift.up (Discrete.mk r)))) := by
        intro U e R
        have := RW.isEquivalence
        let fApp : ∀ (c : Scheme.{u}ᵒᵖ), R.space.obj c → RW.space.obj c := fun c r =>
          pt RW.space ((RW.equiv c).inv.obj
            ((induceFun U e c).obj ((R.equiv c).obj (ULift.up (Discrete.mk r)))))
        have hfIso : ∀ (c : Scheme.{u}ᵒᵖ) (r : R.space.obj c),
            (RW.equiv c).obj (ULift.up (Discrete.mk (fApp c r))) ≅
              (induceFun U e c).obj ((R.equiv c).obj (ULift.up (Discrete.mk r))) := fun c r =>
          (RW.equiv c).asEquivalence.counitIso.app
            ((induceFun U e c).obj ((R.equiv c).obj (ULift.up (Discrete.mk r))))
        let f : R.space ⟶ RW.space :=
          { app := fun c => TypeCat.ofHom (fApp c)
            naturality := fun c c' u => by
              ext r
              apply eq_of_equiv_iso RW c'
              obtain ⟨hnat⟩ := induceFun_nat U e u ((R.equiv c).obj (ULift.up (Discrete.mk r)))
              exact ⟨hfIso c' (R.space.map u r) ≪≫
                (induceFun U e c').mapIso ((R.naturality u).app (ULift.up (Discrete.mk r))) ≪≫
                hnat ≪≫
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} W.v t u).mapIso (hfIso c r).symm ≪≫
                ((RW.naturality u).app (ULift.up (Discrete.mk (fApp c r)))).symm⟩ }
        refine ⟨f, ?_, fun c r => ⟨hfIso c r⟩⟩
        ext c r
        exact hom_eq (yoneda.obj T) (hfIso c r).hom.snd
      have cancel_induce : ∀ (U : AlgebraicSpaceEtaleObject X) (e : U ⟶ W) (c : Scheme.{u}ᵒᵖ)
          {d₁ d₂ : CategoricalPullback (U.v.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor},
          Nonempty ((induceFun U e c).obj d₁ ≅ (induceFun U e c).obj d₂) →
          pt U.V.obj d₁.fst = pt U.V.obj d₂.fst → Nonempty (d₁ ≅ d₂) := by
        intro U e c d₁ d₂ ⟨eF⟩ hx
        rcases d₁ with ⟨⟨⟨x₁'⟩⟩, ⟨⟨s₁'⟩⟩, j₁⟩
        rcases d₂ with ⟨⟨⟨x₂'⟩⟩, ⟨⟨s₂'⟩⟩, j₂⟩
        have hs : s₁' = s₂' := hom_eq (yoneda.obj T) eF.hom.snd
        dsimp only [pt] at hx
        subst hx
        subst hs
        refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
        have ew := eF.hom.w
        dsimp only [induceFun, Iso.trans_hom, Iso.symm_hom] at ew
        erw [map_self_id ((W.v.app ⟨c⟩).toFunctor) (e.φ.hom.app c x₁') eF.hom.fst,
          map_self_id ((t.app ⟨c⟩).toFunctor) s₁' eF.hom.snd,
          Category.id_comp, Category.comp_id] at ew
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        exact (cancel_epi (e.α c x₁').inv).1 ew
      have hInduced :
          ∃ (f₁ : R₁.space ⟶ RW.space) (f₂ : R₂.space ⟶ RW.space),
            f₁ ≫ RW.toBase = R₁.toBase ∧ f₂ ≫ RW.toBase = R₂.toBase ∧
            ∃ (RP : SpaceRep pv t) (e : RP.space ≅ pullback f₁ f₂),
              RP.toBase = e.hom ≫ pullback.fst f₁ f₂ ≫ R₁.toBase := by
        obtain ⟨f₁, hf₁_base, hf₁_iso⟩ := mkInduced U₁ a R₁
        obtain ⟨f₂, hf₂_base, hf₂_iso⟩ := mkInduced U₂ b R₂
        let Q : SchemePresheaf.{u} := pullback f₁ f₂
        have hQ : IsAlgebraicSpace Q :=
          isAlgebraicSpace_pullback f₁ f₂ R₁.isAlgebraicSpace R₂.isAlgebraicSpace RW.isAlgebraicSpace
        have hqb := fun c => (Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback f₁ f₂).app c)
        have hpb := fun c => (Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback aφ bφ).app c)
        let r₁Of : ∀ (c : Scheme.{u}ᵒᵖ), Q.obj c → R₁.space.obj c := fun c z =>
          (pullback.fst f₁ f₂).app c z
        let r₂Of : ∀ (c : Scheme.{u}ᵒᵖ), Q.obj c → R₂.space.obj c := fun c z =>
          (pullback.snd f₁ f₂).app c z
        have hz_eq : ∀ (c : Scheme.{u}ᵒᵖ) (z : Q.obj c),
            f₁.app c (r₁Of c z) = f₂.app c (r₂Of c z) := fun c z =>
          ConcreteCategory.congr_hom (hqb c).1 z
        have hPairIso : ∀ (c : Scheme.{u}ᵒᵖ) (z : Q.obj c),
            Nonempty ((induceFun U₁ a c).obj ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))) ≅
              (induceFun U₂ b c).obj ((R₂.equiv c).obj (ULift.up (Discrete.mk (r₂Of c z))))) := by
          intro c z
          obtain ⟨i₁⟩ := hf₁_iso c (r₁Of c z)
          obtain ⟨i₂⟩ := hf₂_iso c (r₂Of c z)
          exact ⟨i₁.symm ≪≫ (RW.equiv c).mapIso (isoOfEq (hz_eq c z)) ≪≫ i₂⟩
        have hExistsY : ∀ (c : Scheme.{u}ᵒᵖ) (z : Q.obj c),
            ∃ y : PV_obj.obj c,
              π₁.hom.app c y = pt U₁.V.obj ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).fst ∧
              π₂.hom.app c y = pt U₂.V.obj ((R₂.equiv c).obj (ULift.up (Discrete.mk (r₂Of c z)))).fst := by
          intro c z
          obtain ⟨eW⟩ := hPairIso c z
          exact (hpb c).2.2 _ _ (hom_eq W.V.obj eW.hom.fst)
        let yOf : ∀ (c : Scheme.{u}ᵒᵖ), Q.obj c → PV_obj.obj c := fun c z =>
          Classical.choose (hExistsY c z)
        have hy₁ : ∀ (c : Scheme.{u}ᵒᵖ) (z : Q.obj c),
            π₁.hom.app c (yOf c z) =
              pt U₁.V.obj ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).fst :=
          fun c z => (Classical.choose_spec (hExistsY c z)).1
        have hy₂ : ∀ (c : Scheme.{u}ᵒᵖ) (z : Q.obj c),
            π₂.hom.app c (yOf c z) =
              pt U₂.V.obj ((R₂.equiv c).obj (ULift.up (Discrete.mk (r₂Of c z)))).fst :=
          fun c z => (Classical.choose_spec (hExistsY c z)).2
        let EP : ∀ (c : Scheme.{u}ᵒᵖ), (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj ⟨c⟩ ⥤
            CategoricalPullback (pv.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor := fun c =>
          { obj := fun x =>
              ⟨ULift.up (Discrete.mk (yOf c (pt Q x))),
                ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c (pt Q x))))).snd,
                (U₁.v.app ⟨c⟩).toFunctor.mapIso (isoOfEq (hy₁ c (pt Q x))) ≪≫
                  ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c (pt Q x))))).iso⟩
            map := fun {x y} k =>
              { fst := ⟨congrArg (yOf c) (hom_eq Q k)⟩
                snd := ⟨congrArg (fun z => pt (yoneda.obj T)
                  ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).snd) (hom_eq Q k)⟩
                w := by
                  rcases x with ⟨⟨z₁⟩⟩
                  rcases y with ⟨⟨z₂⟩⟩
                  have hz : z₁ = z₂ := hom_eq Q k
                  subst hz
                  erw [map_self_id ((pv.app ⟨c⟩).toFunctor) (yOf c z₁) _,
                    map_self_id ((t.app ⟨c⟩).toFunctor) (pt (yoneda.obj T)
                      ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z₁)))).snd) _,
                    Category.id_comp, Category.comp_id] }
            map_id := fun _ => cp_hom_eq _ _
            map_comp := fun _ _ => cp_hom_eq _ _ }
        let RP : SpaceRep pv t :=
          { space := Q
            isAlgebraicSpace := hQ
            equiv := EP
            isEquivalence := fun c =>
              { faithful := ⟨fun _ => Discrete.hom_eq⟩
                full := ⟨fun {x y} k => by
                  rcases x with ⟨⟨z₁⟩⟩
                  rcases y with ⟨⟨z₂⟩⟩
                  have hy : yOf c z₁ = yOf c z₂ := hom_eq PV_obj k.fst
                  have hs₁ : pt (yoneda.obj T) ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z₁)))).snd =
                      pt (yoneda.obj T) ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z₂)))).snd :=
                    hom_eq (yoneda.obj T) k.snd
                  have hx₁ : pt U₁.V.obj ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z₁)))).fst =
                      pt U₁.V.obj ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z₂)))).fst := by
                    rw [← hy₁ c z₁, ← hy₁ c z₂, hy]
                  have hx₂ : pt U₂.V.obj ((R₂.equiv c).obj (ULift.up (Discrete.mk (r₂Of c z₁)))).fst =
                      pt U₂.V.obj ((R₂.equiv c).obj (ULift.up (Discrete.mk (r₂Of c z₂)))).fst := by
                    rw [← hy₂ c z₁, ← hy₂ c z₂, hy]
                  have hr₁ : r₁Of c z₁ = r₁Of c z₂ := by
                    apply eq_of_equiv_iso R₁ c
                    refine ⟨CategoricalPullback.mkIso (isoOfEq hx₁) (isoOfEq hs₁) ?_⟩
                    have kw := k.w
                    let e₁ := (U₁.v.app ⟨c⟩).toFunctor.mapIso (isoOfEq (hy₁ c z₁))
                    change (U₁.v.app ⟨c⟩).toFunctor.map
                          (⟨congrArg (π₁.hom.app c) hy⟩ :
                            ULift.up (Discrete.mk (π₁.hom.app c (yOf c z₁))) ⟶
                              ULift.up (Discrete.mk (π₁.hom.app c (yOf c z₂)))) ≫
                        ((U₁.v.app ⟨c⟩).toFunctor.map (isoOfEq (hy₁ c z₂)).hom ≫
                          ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z₂)))).iso.hom) =
                      (e₁.hom ≫
                        ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z₁)))).iso.hom) ≫
                        (t.app ⟨c⟩).toFunctor.map (isoOfEq hs₁).hom at kw
                    apply (cancel_epi e₁.hom).1
                    have hleft :
                        e₁.hom ≫ ((U₁.v.app ⟨c⟩).toFunctor.map (isoOfEq hx₁).hom ≫
                            ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z₂)))).iso.hom) =
                        (U₁.v.app ⟨c⟩).toFunctor.map
                            (⟨congrArg (π₁.hom.app c) hy⟩ :
                              ULift.up (Discrete.mk (π₁.hom.app c (yOf c z₁))) ⟶
                                ULift.up (Discrete.mk (π₁.hom.app c (yOf c z₂)))) ≫
                            ((U₁.v.app ⟨c⟩).toFunctor.map (isoOfEq (hy₁ c z₂)).hom ≫
                              ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z₂)))).iso.hom) := by
                      erw [← CategoryTheory.Functor.map_comp_assoc,
                        ← CategoryTheory.Functor.map_comp_assoc]
                      congr 2
                      exact Discrete.hom_eq
                    exact hleft.trans (kw.trans (Category.assoc _ _ _))
                  have hf₂_eq : f₂.app c (r₂Of c z₁) = f₂.app c (r₂Of c z₂) := by
                    rw [← hz_eq c z₁, ← hz_eq c z₂, hr₁]
                  have hr₂ : r₂Of c z₁ = r₂Of c z₂ := by
                    obtain ⟨i₁⟩ := hf₂_iso c (r₂Of c z₁)
                    obtain ⟨i₂⟩ := hf₂_iso c (r₂Of c z₂)
                    have eFb : (induceFun U₂ b c).obj ((R₂.equiv c).obj (ULift.up (Discrete.mk (r₂Of c z₁)))) ≅
                        (induceFun U₂ b c).obj ((R₂.equiv c).obj (ULift.up (Discrete.mk (r₂Of c z₂)))) :=
                      i₁.symm ≪≫ (RW.equiv c).mapIso (isoOfEq hf₂_eq) ≪≫ i₂
                    exact eq_of_equiv_iso R₂ c (cancel_induce U₂ b c ⟨eFb⟩ hx₂)
                  have hz : z₁ = z₂ := (hqb c).2.1 z₁ z₂ ⟨hr₁, hr₂⟩
                  exact ⟨homOfEq Q hz, cp_hom_eq _ _⟩⟩
                essSurj := ⟨fun d => by
                  rcases d with ⟨⟨⟨yd⟩⟩, ⟨⟨sd⟩⟩, idIso⟩
                  have := R₁.isEquivalence c
                  have := R₂.isEquivalence c
                  let c₁ : CategoricalPullback (U₁.v.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor :=
                    ⟨ULift.up (Discrete.mk (π₁.hom.app c yd)), ULift.up (Discrete.mk sd), idIso⟩
                  let r₁ : R₁.space.obj c := pt R₁.space ((R₁.equiv c).inv.obj c₁)
                  have er₁ : (R₁.equiv c).obj (ULift.up (Discrete.mk r₁)) ≅ c₁ :=
                    (R₁.equiv c).asEquivalence.counitIso.app c₁
                  let c₂ : CategoricalPullback (U₂.v.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor :=
                    ⟨ULift.up (Discrete.mk (π₂.hom.app c yd)), ULift.up (Discrete.mk sd),
                      b.α c (π₂.hom.app c yd) ≪≫
                        (W.v.app ⟨c⟩).toFunctor.mapIso (isoOfEq (hπ_app c yd).symm) ≪≫
                        (a.α c (π₁.hom.app c yd)).symm ≪≫ idIso⟩
                  let r₂ : R₂.space.obj c := pt R₂.space ((R₂.equiv c).inv.obj c₂)
                  have er₂ : (R₂.equiv c).obj (ULift.up (Discrete.mk r₂)) ≅ c₂ :=
                    (R₂.equiv c).asEquivalence.counitIso.app c₂
                  have hf_eq : f₁.app c r₁ = f₂.app c r₂ := by
                    apply eq_of_equiv_iso RW c
                    obtain ⟨i₁⟩ := hf₁_iso c r₁
                    obtain ⟨i₂⟩ := hf₂_iso c r₂
                    have eMid : (induceFun U₁ a c).obj c₁ ≅ (induceFun U₂ b c).obj c₂ := by
                      refine CategoricalPullback.mkIso (isoOfEq (hπ_app c yd)) (Iso.refl _) ?_
                      dsimp only [induceFun, c₁, c₂]
                      erw [Iso.trans_hom (b.α c (π₂.hom.app c yd)).symm,
                        Iso.trans_hom (a.α c (π₁.hom.app c yd)).symm idIso,
                        Iso.symm_hom (b.α c (π₂.hom.app c yd)),
                        Iso.symm_hom (a.α c (π₁.hom.app c yd))]
                      simp only [Iso.trans_hom]
                      erw [CategoryTheory.Functor.map_id, Category.comp_id]
                      simp only [Iso.inv_hom_id_assoc]
                      erw [← CategoryTheory.Functor.map_comp_assoc,
                        map_self_id ((W.v.app ⟨c⟩).toFunctor) (aφ.app c (π₁.hom.app c yd)) _,
                        Category.id_comp]
                      exact Iso.trans_hom (a.α c (π₁.hom.app c yd)).symm idIso
                    exact ⟨i₁ ≪≫ (induceFun U₁ a c).mapIso er₁ ≪≫ eMid ≪≫
                      ((induceFun U₂ b c).mapIso er₂).symm ≪≫ i₂.symm⟩
                  obtain ⟨z, hz₁, hz₂⟩ := (hqb c).2.2 r₁ r₂ hf_eq
                  refine ⟨ULift.up (Discrete.mk z), ⟨?_⟩⟩
                  have hy_eq : yOf c z = yd := by
                    apply (hpb c).2.1
                    constructor
                    · rw [hy₁ c z, show r₁Of c z = r₁ from hz₁]
                      exact hom_eq U₁.V.obj er₁.hom.fst
                    · rw [hy₂ c z, show r₂Of c z = r₂ from hz₂]
                      exact hom_eq U₂.V.obj er₂.hom.fst
                  have hs_eq : pt (yoneda.obj T) ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).snd = sd := by
                    rw [show r₁Of c z = r₁ from hz₁]
                    exact hom_eq (yoneda.obj T) er₁.hom.snd
                  refine CategoricalPullback.mkIso (isoOfEq hy_eq) (isoOfEq hs_eq) ?_
                  have hr1_eq : r₁Of c z = r₁ := hz₁
                  have ew1 : (U₁.v.app ⟨c⟩).toFunctor.map (isoOfEq (hom_eq U₁.V.obj er₁.hom.fst)).hom ≫ idIso.hom =
                      ((R₁.equiv c).obj (ULift.up (Discrete.mk r₁))).iso.hom ≫
                        (t.app ⟨c⟩).toFunctor.map (isoOfEq (hom_eq (yoneda.obj T) er₁.hom.snd)).hom := er₁.hom.w
                  change (U₁.v.app ⟨c⟩).toFunctor.map (isoOfEq (congrArg (π₁.hom.app c) hy_eq)).hom ≫ idIso.hom =
                    ((U₁.v.app ⟨c⟩).toFunctor.map (isoOfEq (hy₁ c z)).hom ≫
                      ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).iso.hom) ≫
                      (t.app ⟨c⟩).toFunctor.map (isoOfEq hs_eq).hom
                  have hrew : ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).iso.hom ≫
                        (t.app ⟨c⟩).toFunctor.map (isoOfEq hs_eq).hom =
                      (U₁.v.app ⟨c⟩).toFunctor.map
                        (isoOfEq (by rw [hr1_eq]; exact hom_eq U₁.V.obj er₁.hom.fst)).hom ≫ idIso.hom := by
                    generalize hr1' : r₁Of c z = r1' at hr1_eq hs_eq ⊢
                    subst hr1_eq
                    exact ew1.symm
                  erw [Category.assoc, hrew, ← CategoryTheory.Functor.map_comp_assoc]
                  rfl⟩ }
            naturality := fun {c c'} u => NatIso.ofComponents (fun x => by
              rcases x with ⟨⟨z⟩⟩
              have hfst : yOf c' (Q.map u z) = PV_obj.map u (yOf c z) := by
                apply (hpb c').2.1
                constructor
                · have h1 : pt U₁.V.obj ((R₁.equiv c').obj (ULift.up (Discrete.mk (R₁.space.map u (r₁Of c z))))).fst =
                      U₁.V.obj.map u (pt U₁.V.obj ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).fst) :=
                    hom_eq U₁.V.obj ((R₁.naturality u).hom.app (ULift.up (Discrete.mk (r₁Of c z)))).fst
                  rw [hy₁ c' (Q.map u z),
                    show r₁Of c' (Q.map u z) = R₁.space.map u (r₁Of c z) from
                      NatTrans.naturality_apply (pullback.fst f₁ f₂) u z,
                    h1, ← hy₁ c z]
                  exact (NatTrans.naturality_apply π₁.hom u (yOf c z)).symm
                · have h2 : pt U₂.V.obj ((R₂.equiv c').obj (ULift.up (Discrete.mk (R₂.space.map u (r₂Of c z))))).fst =
                      U₂.V.obj.map u (pt U₂.V.obj ((R₂.equiv c).obj (ULift.up (Discrete.mk (r₂Of c z)))).fst) :=
                    hom_eq U₂.V.obj ((R₂.naturality u).hom.app (ULift.up (Discrete.mk (r₂Of c z)))).fst
                  rw [hy₂ c' (Q.map u z),
                    show r₂Of c' (Q.map u z) = R₂.space.map u (r₂Of c z) from
                      NatTrans.naturality_apply (pullback.snd f₁ f₂) u z,
                    h2, ← hy₂ c z]
                  exact (NatTrans.naturality_apply π₂.hom u (yOf c z)).symm
              have hsnd : pt (yoneda.obj T) ((R₁.equiv c').obj (ULift.up (Discrete.mk (r₁Of c' (Q.map u z))))).snd =
                  (yoneda.obj T).map u (pt (yoneda.obj T) ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).snd) := by
                rw [show r₁Of c' (Q.map u z) = R₁.space.map u (r₁Of c z) from
                  NatTrans.naturality_apply (pullback.fst f₁ f₂) u z]
                exact hom_eq (yoneda.obj T)
                  ((R₁.naturality u).hom.app (ULift.up (Discrete.mk (r₁Of c z)))).snd
              refine CategoricalPullback.mkIso (isoOfEq hfst) (isoOfEq hsnd) ?_
              have hnat1 := ((R₁.naturality u).hom.app (ULift.up (Discrete.mk (r₁Of c z)))).w
              have hr1_nat : r₁Of c' (Q.map u z) = R₁.space.map u (r₁Of c z) :=
                NatTrans.naturality_apply (pullback.fst f₁ f₂) u z
              erw [tfp_iso_hom U₁.v u] at hnat1
              change (U₁.v.app ⟨c'⟩).toFunctor.map (isoOfEq (congrArg (π₁.hom.app c') hfst)).hom ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pv t u).obj ((EP c).obj (ULift.up (Discrete.mk z)))).iso.hom =
                ((U₁.v.app ⟨c'⟩).toFunctor.map (isoOfEq (hy₁ c' (Q.map u z))).hom ≫
                  ((R₁.equiv c').obj (ULift.up (Discrete.mk (r₁Of c' (Q.map u z))))).iso.hom) ≫
                  (t.app ⟨c'⟩).toFunctor.map (isoOfEq hsnd).hom
              rw [tfp_iso_hom pv u]
              have hpv_u := pv_nat u (yOf c z)
              erw [hpv_u]
              have hstep :
                  ((R₁.equiv c').obj (ULift.up (Discrete.mk (r₁Of c' (Q.map u z))))).iso.hom ≫
                    (t.app ⟨c'⟩).toFunctor.map (isoOfEq hsnd).hom =
                  (U₁.v.app ⟨c'⟩).toFunctor.map
                    (isoOfEq (by
                      rw [hr1_nat]
                      exact hom_eq U₁.V.obj
                        ((R₁.naturality u).hom.app (ULift.up (Discrete.mk (r₁Of c z)))).fst)).hom ≫
                    ((U₁.v.naturality u.toLoc).hom.toNatTrans.app
                      ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).fst ≫
                    (X.map u.toLoc).toFunctor.map
                      ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).iso.hom ≫
                    (t.naturality u.toLoc).inv.toNatTrans.app
                      ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).snd) := by
                generalize hr1' : r₁Of c' (Q.map u z) = r1' at hr1_nat hsnd ⊢
                subst hr1_nat
                exact hnat1.symm
              have hgoal :
                  (U₁.v.app ⟨c'⟩).toFunctor.map (isoOfEq (congrArg (π₁.hom.app c') hfst)).hom ≫
                    ((U₁.v.app ⟨c'⟩).toFunctor.map
                        (⟨NatTrans.naturality_apply π₁.hom u (yOf c z)⟩ :
                          ULift.up (Discrete.mk (π₁.hom.app c' (PV_obj.map u (yOf c z)))) ⟶
                            ULift.up (Discrete.mk (U₁.V.obj.map u (π₁.hom.app c (yOf c z))))) ≫
                      (U₁.v.naturality u.toLoc).hom.toNatTrans.app
                        (ULift.up (Discrete.mk (π₁.hom.app c (yOf c z))))) ≫
                    (X.map u.toLoc).toFunctor.map
                      ((U₁.v.app ⟨c⟩).toFunctor.map (isoOfEq (hy₁ c z)).hom ≫
                        ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).iso.hom) ≫
                    (t.naturality u.toLoc).inv.toNatTrans.app
                      ((R₁.equiv c).obj (ULift.up (Discrete.mk (r₁Of c z)))).snd =
                  ((U₁.v.app ⟨c'⟩).toFunctor.map (isoOfEq (hy₁ c' (Q.map u z))).hom ≫
                    ((R₁.equiv c').obj (ULift.up (Discrete.mk (r₁Of c' (Q.map u z))))).iso.hom) ≫
                    (t.app ⟨c'⟩).toFunctor.map (isoOfEq hsnd).hom := by
                erw [CategoryTheory.Functor.map_comp ((X.map u.toLoc).toFunctor),
                  Category.assoc, Category.assoc, Category.assoc,
                  reassoc_of% (map_nat u (hy₁ c z)), hstep]
                erw [Category.assoc]
                erw [← CategoryTheory.Functor.map_comp_assoc,
                  ← CategoryTheory.Functor.map_comp_assoc,
                  ← CategoryTheory.Functor.map_comp_assoc]
                congr 2
                exact Discrete.hom_eq
              exact hgoal)
              (fun _ => cp_hom_eq _ _) }
        exact ⟨f₁, f₂, hf₁_base, hf₂_base, RP, Iso.refl Q, by ext c z; rfl⟩
      have hEtaleBase :
          ∀ (f₁ : R₁.space ⟶ RW.space) (f₂ : R₂.space ⟶ RW.space),
            f₁ ≫ RW.toBase = R₁.toBase → f₂ ≫ RW.toBase = R₂.toBase →
            HoldsViaSome @Etale (pullback.fst f₁ f₂ ≫ R₁.toBase) := by
        intro f₁ f₂ hf₁ hf₂
        obtain ⟨π₁, hπ₁⟩ := hR₁
        obtain ⟨π₂, hπ₂⟩ := hR₂
        obtain ⟨πW, hπW⟩ := hRW
        let g₁ : π₁.U ⟶ T := yoneda.preimage (π₁.a ≫ R₁.toBase)
        let g₂ : π₂.U ⟶ T := yoneda.preimage (π₂.a ≫ R₂.toBase)
        let gW : πW.U ⟶ T := yoneda.preimage (πW.a ≫ RW.toBase)
        have : Etale g₁ := hπ₁
        have : Etale g₂ := hπ₂
        have : Etale gW := hπW
        let hrW := πW.isEtaleAtlas.relativelyRepresentable
        let Usch := hrW.pullback (π₁.a ≫ f₁)
        let u₁ : Usch ⟶ π₁.U := hrW.snd (π₁.a ≫ f₁)
        let uW : Usch ⟶ πW.U := hrW.fst' (π₁.a ≫ f₁)
        have sqU : IsPullback (yoneda.map uW) (yoneda.map u₁) πW.a (π₁.a ≫ f₁) :=
          hrW.isPullback' (π₁.a ≫ f₁)
        have : Etale u₁ := πW.isEtaleAtlas.etale_snd (π₁.a ≫ f₁)
        have hu_eq : uW ≫ gW = u₁ ≫ g₁ := yoneda.map_injective (by
          simp only [Functor.map_comp, gW, g₁, Functor.map_preimage]
          rw [sqU.w_assoc, Category.assoc, hf₁])
        have : Etale (uW ≫ gW) := by rw [hu_eq]; infer_instance
        have : Etale uW := AlgebraicGeometry.Etale.of_comp uW gW
        let Vsch := hrW.pullback (π₂.a ≫ f₂)
        let v₂ : Vsch ⟶ π₂.U := hrW.snd (π₂.a ≫ f₂)
        let vW : Vsch ⟶ πW.U := hrW.fst' (π₂.a ≫ f₂)
        have sqV : IsPullback (yoneda.map vW) (yoneda.map v₂) πW.a (π₂.a ≫ f₂) :=
          hrW.isPullback' (π₂.a ≫ f₂)
        have : Etale v₂ := πW.isEtaleAtlas.etale_snd (π₂.a ≫ f₂)
        have hv_eq : vW ≫ gW = v₂ ≫ g₂ := yoneda.map_injective (by
          simp only [Functor.map_comp, gW, g₂, Functor.map_preimage]
          rw [sqV.w_assoc, Category.assoc, hf₂])
        have : Etale (vW ≫ gW) := by rw [hv_eq]; infer_instance
        have : Etale vW := AlgebraicGeometry.Etale.of_comp vW gW
        let Wsch : Scheme.{u} := pullback uW vW
        let wU : Wsch ⟶ Usch := pullback.fst uW vW
        let wV : Wsch ⟶ Vsch := pullback.snd uW vW
        have : Etale wU :=
          MorphismProperty.of_isPullback (IsPullback.of_hasPullback uW vW).flip (inferInstance : Etale vW)
        let c₁ : yoneda.obj Wsch ⟶ R₁.space := yoneda.map (wU ≫ u₁) ≫ π₁.a
        let c₂ : yoneda.obj Wsch ⟶ R₂.space := yoneda.map (wV ≫ v₂) ≫ π₂.a
        have hc : c₁ ≫ f₁ = c₂ ≫ f₂ := by
          dsimp only [c₁, c₂]
          rw [Functor.map_comp, Category.assoc, Category.assoc, ← sqU.w,
            Functor.map_comp, Category.assoc, Category.assoc, ← sqV.w,
            ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
            show wU ≫ uW = wV ≫ vW from pullback.condition]
        let c : yoneda.obj Wsch ⟶ pullback f₁ f₂ := pullback.lift c₁ c₂ hc
        have hc_atlas : EtaleAtlas c := by
          let m₁ : yoneda.obj Wsch ⟶ pullback (π₁.a ≫ f₁) (π₂.a ≫ f₂) :=
            pullback.lift (yoneda.map (wU ≫ u₁)) (yoneda.map (wV ≫ v₂)) hc
          let m₂ : pullback (π₁.a ≫ f₁) (π₂.a ≫ f₂) ⟶ pullback f₁ f₂ :=
            pullback.map (π₁.a ≫ f₁) (π₂.a ≫ f₂) f₁ f₂ π₁.a π₂.a (𝟙 _) (by simp) (by simp)
          have hcm : m₁ ≫ m₂ = c := by
            apply pullback.hom_ext <;> simp [m₁, m₂, c, c₁, c₂]
          have sqW : IsPullback (yoneda.map wU) (yoneda.map wV) (yoneda.map uW) (yoneda.map vW) :=
            (IsPullback.of_hasPullback uW vW).map yoneda
          have sqM₁ : IsPullback (yoneda.map (wU ≫ uW)) m₁ πW.a
              (pullback.fst (π₁.a ≫ f₁) (π₂.a ≫ f₂) ≫ π₁.a ≫ f₁) := by
            refine ⟨⟨by simp [m₁, Functor.map_comp, sqU.w]⟩, ⟨PullbackCone.IsLimit.mk _
              (fun s => sqW.lift
                (sqU.lift s.fst (s.snd ≫ pullback.fst _ _) (by simpa using s.condition))
                (sqV.lift s.fst (s.snd ≫ pullback.snd _ _)
                  (by simpa [pullback.condition] using s.condition))
                (by simp [sqU.lift_fst, sqV.lift_fst]))
              (fun s => by simp [Functor.map_comp, sqW.lift_fst_assoc, sqU.lift_fst])
              (fun s => by
                apply pullback.hom_ext
                · simp [m₁, Functor.map_comp, sqW.lift_fst_assoc, sqU.lift_snd]
                · simp [m₁, Functor.map_comp, sqW.lift_snd_assoc, sqV.lift_snd])
              (fun s k hk₁ hk₂ => by
                apply sqW.hom_ext
                · apply sqU.hom_ext
                  · simpa [Functor.map_comp] using hk₁
                  · simpa [m₁, Functor.map_comp] using hk₂ =≫ pullback.fst _ _
                · apply sqV.hom_ext
                  · have hcond : yoneda.map (wU ≫ uW) = yoneda.map (wV ≫ vW) :=
                      congrArg yoneda.map pullback.condition
                    simpa [hcond, Functor.map_comp] using hk₁
                  · simpa [m₁, Functor.map_comp] using hk₂ =≫ pullback.snd _ _)⟩⟩
          have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderComposition]
              [Q.IsStableUnderBaseChange],
              MorphismProperty.presheaf Q π₁.a →
              MorphismProperty.presheaf Q π₂.a →
              MorphismProperty.presheaf Q πW.a →
              MorphismProperty.presheaf Q c := by
            intro Q _ _ hQ₁ hQ₂ hQW
            have : (MorphismProperty.presheaf Q).IsStableUnderBaseChange :=
              MorphismProperty.relative_isStableUnderBaseChange Q
            have : (MorphismProperty.presheaf Q).IsStableUnderComposition :=
              MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := Q)
            have hm₁ : MorphismProperty.presheaf Q m₁ :=
              (MorphismProperty.presheaf Q).of_isPullback sqM₁ hQW
            have hm₂ : MorphismProperty.presheaf Q m₂ :=
              (MorphismProperty.presheaf Q).pullbackMap hQ₁ hQ₂ rfl rfl
            rw [← hcm]
            exact MorphismProperty.comp_mem _ m₁ m₂ hm₁ hm₂
          have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
            MorphismProperty.IsMultiplicative.toIsStableUnderComposition
          have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
            MorphismProperty.IsMultiplicative.toIsStableUnderComposition
          exact ⟨key @Etale π₁.isEtaleAtlas.etale π₂.isEtaleAtlas.etale πW.isEtaleAtlas.etale,
            key @Surjective π₁.isEtaleAtlas.surjective π₂.isEtaleAtlas.surjective
              πW.isEtaleAtlas.surjective⟩
        refine ⟨⟨Wsch, c, hc_atlas⟩, ?_⟩
        have hpre : yoneda.preimage (c ≫ pullback.fst f₁ f₂ ≫ R₁.toBase) = wU ≫ u₁ ≫ g₁ :=
          yoneda.map_injective (by
            simp only [Functor.map_preimage, Functor.map_comp, g₁]
            simp [c, c₁])
        rw [hpre]
        infer_instance
      obtain ⟨f₁, f₂, hf₁, hf₂, RP, e, hRP_base⟩ := hInduced
      obtain ⟨πP, hπP⟩ := hEtaleBase f₁ f₂ hf₁ hf₂
      refine ⟨RP, ⟨πP.U, πP.a ≫ e.inv, πP.isEtaleAtlas.comp_iso e.symm⟩, ?_⟩
      have heq : (πP.a ≫ e.inv) ≫ RP.toBase = πP.a ≫ pullback.fst f₁ f₂ ≫ R₁.toBase := by
        rw [hRP_base, Category.assoc, e.inv_hom_id_assoc]
      simpa [heq] using hπP
  let P : AlgebraicSpaceEtaleObject X := ⟨PV, pv, hpv_etale⟩
  have α_ofComponents {A B : AlgebraicSpaceEtaleObject X} (φ : A.V ⟶ B.V)
      (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
        (A.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
          (B.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
      (naturality : _) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T) :
      (EtaleSiteHom.ofComponents φ α naturality).α T x = α T x := by
    apply Iso.ext
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α naturality).iso ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk x)) = (α T x).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have α_comp {A B C : AlgebraicSpaceEtaleObject X} (f : A ⟶ B) (g : B ⟶ C)
      (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T) :
      (f ≫ g).α T x = f.α T x ≪≫ g.α T (f.φ.hom.app T x) :=
    α_ofComponents _ _ _ T x
  have α_congr {A B : AlgebraicSpaceEtaleObject X} {f g : A ⟶ B} (h : f = g)
      (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T) :
      (f.α T x).hom ≍ (g.α T x).hom := by
    subst h; rfl
  let p₁ : P ⟶ U₁ :=
    { φ := π₁
      iso := @Iso.refl ((ofAlgSpace PV).toSchPseudofunctor ⟶ X) _ pv }
  have hp₁_α : ∀ (T : Scheme.{u}ᵒᵖ) (y : PV_obj.obj T), (p₁.α T y).hom = 𝟙 _ := by
    intro T y
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (@Iso.refl ((ofAlgSpace PV).toSchPseudofunctor ⟶ X) _ pv) ⟨T⟩)).hom.app
      (ULift.up (Discrete.mk y)) = 𝟙 _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  let p₂_α : ∀ (T : Scheme.{u}ᵒᵖ) (y : PV_obj.obj T),
      (U₁.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (π₁.hom.app T y))) ≅
        (U₂.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (π₂.hom.app T y))) :=
    fun T y =>
      a.α T (π₁.hom.app T y) ≪≫
        (W.v.app ⟨T⟩).toFunctor.mapIso (isoOfEq (hπ_app T y)) ≪≫
        (b.α T (π₂.hom.app T y)).symm
  let p₂ : P ⟶ U₂ := EtaleSiteHom.ofComponents π₂ p₂_α (fun {T T'} u y => by
    apply (cancel_mono ((X.map u.toLoc).toFunctor.map (b.α T (π₂.hom.app T y)).hom)).1
    have hpv_u := pv_nat u y
    have hmapL :
        (X.map u.toLoc).toFunctor.map (p₂_α T y).hom ≫
            (X.map u.toLoc).toFunctor.map (b.α T (π₂.hom.app T y)).hom =
          (X.map u.toLoc).toFunctor.map (a.α T (π₁.hom.app T y)).hom ≫
            (X.map u.toLoc).toFunctor.map
              ((W.v.app ⟨T⟩).toFunctor.map (isoOfEq (hπ_app T y)).hom) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1
      change ((a.α T (π₁.hom.app T y)).hom ≫
          ((W.v.app ⟨T⟩).toFunctor.map (isoOfEq (hπ_app T y)).hom ≫
            (b.α T (π₂.hom.app T y)).inv)) ≫
          (b.α T (π₂.hom.app T y)).hom = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hEqW : aφ.app T' (π₁.hom.app T' (PV_obj.map u y)) =
        W.V.obj.map u (bφ.app T (π₂.hom.app T y)) := by
      rw [NatTrans.naturality_apply π₁.hom u y, NatTrans.naturality_apply aφ u (π₁.hom.app T y),
        hπ_app T y]
    have hLHS :
        ((pv.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk y)) ≫
            (X.map u.toLoc).toFunctor.map (p₂_α T y).hom) ≫
            (X.map u.toLoc).toFunctor.map (b.α T (π₂.hom.app T y)).hom =
          (a.α T' (π₁.hom.app T' (PV_obj.map u y))).hom ≫
            (W.v.app ⟨T'⟩).toFunctor.map (isoOfEq hEqW).hom ≫
            (W.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (bφ.app T (π₂.hom.app T y)))) := by
      erw [Category.assoc, hmapL, hpv_u, Category.assoc,
        reassoc_of% (a.α_naturality u (π₁.hom.app T y)), Category.assoc,
        reassoc_of% (map_eq_hom a (NatTrans.naturality_apply π₁.hom u y)),
        Category.assoc, map_nat u (hπ_app T y), ← CategoryTheory.Functor.map_comp_assoc,
        ← CategoryTheory.Functor.map_comp_assoc]
      congr 2
    have hRHS :
        ((p₂_α T' (PV_obj.map u y)).hom ≫
            (U₂.v.app ⟨T'⟩).toFunctor.map
              (⟨NatTrans.naturality_apply π₂.hom u y⟩ :
                ULift.up (Discrete.mk (π₂.hom.app T' (PV_obj.map u y))) ⟶
                  ULift.up (Discrete.mk (U₂.V.obj.map u (π₂.hom.app T y)))) ≫
            (U₂.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (π₂.hom.app T y)))) ≫
            (X.map u.toLoc).toFunctor.map (b.α T (π₂.hom.app T y)).hom =
          (a.α T' (π₁.hom.app T' (PV_obj.map u y))).hom ≫
            (W.v.app ⟨T'⟩).toFunctor.map (isoOfEq hEqW).hom ≫
            (W.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (bφ.app T (π₂.hom.app T y)))) := by
      change (((a.α T' (π₁.hom.app T' (PV_obj.map u y))).hom ≫
          (W.v.app ⟨T'⟩).toFunctor.map (isoOfEq (hπ_app T' (PV_obj.map u y))).hom ≫
          (b.α T' (π₂.hom.app T' (PV_obj.map u y))).inv) ≫
          (U₂.v.app ⟨T'⟩).toFunctor.map _ ≫
          (U₂.v.naturality u.toLoc).hom.toNatTrans.app _) ≫
          (X.map u.toLoc).toFunctor.map (b.α T (π₂.hom.app T y)).hom = _
      erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        b.α_naturality u (π₂.hom.app T y),
        reassoc_of% (map_eq_hom b (NatTrans.naturality_apply π₂.hom u y)),
        Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp_assoc,
        ← CategoryTheory.Functor.map_comp_assoc]
      congr 2
    exact hLHS.trans hRHS.symm)
  have hcomm : p₁ ≫ a = p₂ ≫ b := by
    apply EtaleSiteHom.ext_α hπ
    intro T y
    rw [α_comp p₁ a T y, α_comp p₂ b T y]
    dsimp only [Iso.trans_hom]
    erw [hp₁_α, Category.id_comp, α_ofComponents]
    dsimp only [p₁, p₂, p₂_α, EtaleSiteHom.ofComponents, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.mapIso_hom]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have aux : ∀ (w₁ w₂ : W.V.obj.obj T) (heq : w₁ = w₂)
        (f : (U₁.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (π₁.hom.app T y))) ⟶
          (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk w₁))),
        f ≍ f ≫ (W.v.app ⟨T⟩).toFunctor.map (isoOfEq heq).hom := by
      rintro w₁ _ rfl f
      erw [map_self_id ((W.v.app ⟨T⟩).toFunctor) w₁ _, Category.comp_id]
    exact aux _ _ (hπ_app T y) (a.α T (π₁.hom.app T y)).hom
  have hLimit : IsLimit (PullbackCone.mk p₁ p₂ hcomm) := by
    have lift_def : ∀ (s : PullbackCone a b),
        ∃ (g : s.pt ⟶ P), g ≫ p₁ = s.fst ∧ g ≫ p₂ = s.snd := by
      intro s
      have hsφ : (EtaleSiteHom.φ s.fst).hom ≫ aφ = (EtaleSiteHom.φ s.snd).hom ≫ bφ :=
        congrArg (fun k => (EtaleSiteHom.φ k).hom) s.condition
      let gφ : s.pt.V ⟶ PV := ⟨pullback.lift (EtaleSiteHom.φ s.fst).hom (EtaleSiteHom.φ s.snd).hom hsφ⟩
      have hg₁ : gφ ≫ π₁ = EtaleSiteHom.φ s.fst := by ext : 1; exact pullback.lift_fst _ _ _
      have hg₂ : gφ ≫ π₂ = EtaleSiteHom.φ s.snd := by ext : 1; exact pullback.lift_snd _ _ _
      have hg₁_app : ∀ (T : Scheme.{u}ᵒᵖ) (x : s.pt.V.obj.obj T),
          π₁.hom.app T (gφ.hom.app T x) = (EtaleSiteHom.φ s.fst).hom.app T x := fun T x =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ hsφ) T) x
      have hg₂_app : ∀ (T : Scheme.{u}ᵒᵖ) (x : s.pt.V.obj.obj T),
          π₂.hom.app T (gφ.hom.app T x) = (EtaleSiteHom.φ s.snd).hom.app T x := fun T x =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ hsφ) T) x
      let gα : ∀ (T : Scheme.{u}ᵒᵖ) (x : s.pt.V.obj.obj T),
          (s.pt.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
            (U₁.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (π₁.hom.app T (gφ.hom.app T x)))) :=
        fun T x =>
          s.fst.α T x ≪≫ (U₁.v.app ⟨T⟩).toFunctor.mapIso (isoOfEq (hg₁_app T x).symm)
      let g : s.pt ⟶ P := EtaleSiteHom.ofComponents gφ gα (fun {T T'} u x => by
        have hpv_u := pv_nat u (gφ.hom.app T x)
        have hEqU : (EtaleSiteHom.φ s.fst).hom.app T' (s.pt.V.obj.map u x) =
            U₁.V.obj.map u (π₁.hom.app T (gφ.hom.app T x)) := by
          rw [NatTrans.naturality_apply (EtaleSiteHom.φ s.fst).hom u x, ← hg₁_app T x]
        have hLHS :
            (s.pt.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
                (X.map u.toLoc).toFunctor.map (gα T x).hom =
              (s.fst.α T' (s.pt.V.obj.map u x)).hom ≫
                (U₁.v.app ⟨T'⟩).toFunctor.map (isoOfEq hEqU).hom ≫
                (U₁.v.naturality u.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk (π₁.hom.app T (gφ.hom.app T x)))) := by
          change (s.pt.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
              (X.map u.toLoc).toFunctor.map
                ((s.fst.α T x).hom ≫ (U₁.v.app ⟨T⟩).toFunctor.map (isoOfEq (hg₁_app T x).symm).hom) = _
          erw [CategoryTheory.Functor.map_comp, reassoc_of% (s.fst.α_naturality u x),
            Category.assoc, Category.assoc, map_nat u (hg₁_app T x).symm,
            ← CategoryTheory.Functor.map_comp_assoc]
          congr 2
        have hRHS :
            (gα T' (s.pt.V.obj.map u x)).hom ≫
                (P.v.app ⟨T'⟩).toFunctor.map
                  (⟨NatTrans.naturality_apply gφ.hom u x⟩ :
                    ULift.up (Discrete.mk (gφ.hom.app T' (s.pt.V.obj.map u x))) ⟶
                      ULift.up (Discrete.mk (PV_obj.map u (gφ.hom.app T x)))) ≫
                (pv.naturality u.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk (gφ.hom.app T x))) =
              (s.fst.α T' (s.pt.V.obj.map u x)).hom ≫
                (U₁.v.app ⟨T'⟩).toFunctor.map (isoOfEq hEqU).hom ≫
                (U₁.v.naturality u.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk (π₁.hom.app T (gφ.hom.app T x)))) := by
          rw [hpv_u]
          have hgoal :
              ((s.fst.α T' (s.pt.V.obj.map u x)).hom ≫
                  (U₁.v.app ⟨T'⟩).toFunctor.map (isoOfEq (hg₁_app T' (s.pt.V.obj.map u x)).symm).hom) ≫
                (U₁.v.app ⟨T'⟩).toFunctor.map
                  (⟨congrArg (π₁.hom.app T') (NatTrans.naturality_apply gφ.hom u x)⟩ :
                    ULift.up (Discrete.mk (π₁.hom.app T' (gφ.hom.app T' (s.pt.V.obj.map u x)))) ⟶
                      ULift.up (Discrete.mk (π₁.hom.app T' (PV_obj.map u (gφ.hom.app T x))))) ≫
                (U₁.v.app ⟨T'⟩).toFunctor.map
                  (⟨NatTrans.naturality_apply π₁.hom u (gφ.hom.app T x)⟩ :
                    ULift.up (Discrete.mk (π₁.hom.app T' (PV_obj.map u (gφ.hom.app T x)))) ⟶
                      ULift.up (Discrete.mk (U₁.V.obj.map u (π₁.hom.app T (gφ.hom.app T x))))) ≫
                (U₁.v.naturality u.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk (π₁.hom.app T (gφ.hom.app T x)))) =
              (s.fst.α T' (s.pt.V.obj.map u x)).hom ≫
                (U₁.v.app ⟨T'⟩).toFunctor.map (isoOfEq hEqU).hom ≫
                (U₁.v.naturality u.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk (π₁.hom.app T (gφ.hom.app T x)))) := by
            erw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
              ← CategoryTheory.Functor.map_comp_assoc]
            congr 2
          exact hgoal
        exact hLHS.trans hRHS.symm)
      refine ⟨g, ?_, ?_⟩
      · apply EtaleSiteHom.ext_α hg₁
        intro T x
        rw [α_comp g p₁ T x]
        dsimp only [Iso.trans_hom]
        erw [hp₁_α, Category.comp_id, α_ofComponents]
        dsimp only [gα, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
        have aux : ∀ (u₁ : U₁.V.obj.obj T) (heq : u₁ = (EtaleSiteHom.φ s.fst).hom.app T x),
            (s.fst.α T x).hom ≫ (U₁.v.app ⟨T⟩).toFunctor.map (isoOfEq heq.symm).hom ≍
              (s.fst.α T x).hom := by
          rintro u₁ heq
          subst heq
          erw [map_self_id ((U₁.v.app ⟨T⟩).toFunctor) ((EtaleSiteHom.φ s.fst).hom.app T x) _,
            Category.comp_id]
        exact aux _ (hg₁_app T x)
      · apply EtaleSiteHom.ext_α hg₂
        intro T x
        rw [α_comp g p₂ T x]
        dsimp only [Iso.trans_hom]
        erw [α_ofComponents, α_ofComponents]
        dsimp only [g, gα, p₂_α, EtaleSiteHom.ofComponents, Iso.trans_hom, Iso.symm_hom,
          CategoryTheory.Functor.mapIso_hom]
        have hcond_α :
            ((s.fst.α T x).hom ≫ (a.α T ((EtaleSiteHom.φ s.fst).hom.app T x)).hom) ≍
              ((s.snd.α T x).hom ≫ (b.α T ((EtaleSiteHom.φ s.snd).hom.app T x)).hom) := by
          have h := α_congr s.condition T x
          rwa [α_comp s.fst a T x, α_comp s.snd b T x] at h
        have auxW : ∀ (w₁ w₂ : W.V.obj.obj T) (hW : w₁ = w₂)
            (k₁ : (s.pt.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
              (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk w₁)))
            (k₂ : (s.pt.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
              (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk w₂))),
            k₁ ≍ k₂ → k₁ ≫ (W.v.app ⟨T⟩).toFunctor.map (isoOfEq hW).hom = k₂ := by
          rintro w₁ _ rfl k₁ k₂ hk
          erw [map_self_id ((W.v.app ⟨T⟩).toFunctor) w₁ _, Category.comp_id]
          exact eq_of_heq hk
        have aux : ∀ (u₁ : U₁.V.obj.obj T) (u₂ : U₂.V.obj.obj T)
            (h₁ : u₁ = (EtaleSiteHom.φ s.fst).hom.app T x)
            (h₂ : u₂ = (EtaleSiteHom.φ s.snd).hom.app T x)
            (hW : aφ.app T u₁ = bφ.app T u₂),
            ((s.fst.α T x).hom ≫ (U₁.v.app ⟨T⟩).toFunctor.map (isoOfEq h₁.symm).hom) ≫
              ((a.α T u₁).hom ≫ (W.v.app ⟨T⟩).toFunctor.map (isoOfEq hW).hom ≫
                (b.α T u₂).inv) ≍ (s.snd.α T x).hom := by
          rintro u₁ u₂ h₁ h₂ hW
          subst h₁
          subst h₂
          erw [map_self_id ((U₁.v.app ⟨T⟩).toFunctor) ((EtaleSiteHom.φ s.fst).hom.app T x) _,
            Category.comp_id]
          apply heq_of_eq
          rw [← Category.assoc, ← Category.assoc]
          rw [auxW _ _ hW _ _ hcond_α, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        exact aux _ _ (hg₁_app T x) (hg₂_app T x) (hπ_app T (gφ.hom.app T x))
    refine PullbackCone.IsLimit.mk hcomm
      (fun s => Classical.choose (lift_def s))
      (fun s => (Classical.choose_spec (lift_def s)).1)
      (fun s => (Classical.choose_spec (lift_def s)).2)
      (fun s m hm₁ hm₂ => ?_)
    let g := Classical.choose (lift_def s)
    have hg₁ : g ≫ p₁ = s.fst := (Classical.choose_spec (lift_def s)).1
    have hg₂ : g ≫ p₂ = s.snd := (Classical.choose_spec (lift_def s)).2
    have hmφ : m.φ = g.φ := by
      ext : 1
      apply pullback.hom_ext
      · exact (congrArg (fun k => (EtaleSiteHom.φ k).hom) hm₁).trans
          (congrArg (fun k => (EtaleSiteHom.φ k).hom) hg₁).symm
      · exact (congrArg (fun k => (EtaleSiteHom.φ k).hom) hm₂).trans
          (congrArg (fun k => (EtaleSiteHom.φ k).hom) hg₂).symm
    apply EtaleSiteHom.ext_α hmφ
    intro T x
    have h1 : (m.α T x).hom ≍ (s.fst.α T x).hom := by
      have h := α_congr hm₁ T x
      rw [α_comp m p₁ T x] at h
      dsimp only [Iso.trans_hom] at h
      erw [hp₁_α, Category.comp_id] at h
      exact h
    have h2 : (g.α T x).hom ≍ (s.fst.α T x).hom := by
      have h := α_congr hg₁ T x
      rw [α_comp g p₁ T x] at h
      dsimp only [Iso.trans_hom] at h
      erw [hp₁_α, Category.comp_id] at h
      exact h
    exact h1.trans h2.symm
  exact ⟨P, p₁, p₂, hcomm, ⟨hLimit, IsPullback.of_hasPullback aφ bφ⟩⟩

end HodgeAtoms.Stack
