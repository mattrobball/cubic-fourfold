module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma udEq {F : SchemePresheaf.{u}} {b : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj b} (k : x ⟶ y) : x = y := by
  have h := hom_eq F k
  cases x with | up x =>
  cases y with | up y =>
  cases x; cases y
  exact congrArg (fun z => ULift.up (Discrete.mk z)) h

private lemma udSub {F : SchemePresheaf.{u}} {b : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj b} (f g : x ⟶ y) : f = g :=
  @Subsingleton.elim _ (inferInstanceAs (Subsingleton (x.down ⟶ y.down))) f g

private def mkStackHom (X : StackInGroupoids.{u}) (T : Scheme.{u})
    (x₀ : X.toSchPseudofunctor.obj ⟨op T⟩) : StackInGroupoids.Hom (schemeStack T) X :=
  Eq.mpr (congrArg (Pseudofunctor.StrongTrans · X.toSchPseudofunctor)
      (schemeStack_toSchPseudofunctor T))
    (CategoryTheory.Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor T x₀)

private lemma isSpecOfField_subsingleton_nonempty {S : Scheme.{u}} (hS : IsSpecOfField S) :
    Subsingleton S ∧ Nonempty S := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hS
  let : Field K := hK.toField
  have hSpecSub : Subsingleton (Spec K) := ⟨fun p q =>
    PrimeSpectrum.ext (((Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top).trans
      ((Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top).symm)⟩
  have hSpecNe : Nonempty (Spec K) :=
    ⟨Classical.choice (inferInstance : Nonempty (PrimeSpectrum K))⟩
  refine ⟨⟨fun a b => ?_⟩, ⟨e.inv (Classical.choice hSpecNe)⟩⟩
  rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
    hSpecSub.elim (e.hom a) (e.hom b)]

/-- The first projection of the base change of an arbitrary algebraic-space chart of `Y`
through a representable open immersion is an equivalence on every fibre when the scheme
points of the chart lie in the range of `jPts`: after base change to any scheme, the open
immersion becomes an open immersion into that scheme whose image is all of it by the point
condition, hence an isomorphism, so the first projection is an equivalence. -/
@[blueprint "etale_object_factor_open_immersion_base_change_equivalence"]
theorem algSpaceBaseChange_fst_equivalence_of_points
    {Y V : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom V Y)
    (hj : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor j)
    (jPts : dmFiniteTypeProperStacks.points V → dmFiniteTypeProperStacks.points Y)
    (hjPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
      jPts (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t j) s)
    (B : Set (dmFiniteTypeProperStacks.points Y))
    (hBV : B ⊆ Set.range jPts)
    (A : AlgSpace.{u})
    (hA : (ofAlgSpace A).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    (hU : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ A) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme Y T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) hA) t ∈ B) :
    ∀ T : Scheme.{u},
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} hA j).app (.mk (op T))).toFunctor.IsEquivalence := by
  have hmkApp : ∀ (Z : StackInGroupoids.{u}) (S L : Scheme.{u})
      (z : Z.toSchPseudofunctor.obj ⟨op S⟩) (f : L ⟶ S),
      ((mkStackHom Z S z).app ⟨op L⟩).toFunctor.obj
        (⟨⟨f⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op L⟩) =
      (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z := by
    intro Z S L z f
    have htransport : ∀ {P : SchPseudofunctor.{u}}
        (hP : P = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S))
        (a : P.obj ⟨op L⟩),
        ((Eq.mpr (congrArg (Pseudofunctor.StrongTrans · Z.toSchPseudofunctor) hP)
          (CategoryTheory.Pseudofunctor.yonedaPullbackObj Z.toSchPseudofunctor S z)).app
            ⟨op L⟩).toFunctor.obj a =
        (Z.toSchPseudofunctor.map
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op L)
            (cast (congrArg (fun Q : SchPseudofunctor.{u} => (Q.obj ⟨op L⟩ : Type (u + 1))) hP)
              a)).op.toLoc).toFunctor.obj z := by
      rintro P rfl a
      exact CategoryTheory.Pseudofunctor.yonedaPullbackApp_toFunctor_obj
        Z.toSchPseudofunctor S z ⟨op L⟩ a
    have hcast : cast (congrArg (fun Q : SchPseudofunctor.{u} => (Q.obj ⟨op L⟩ : Type (u + 1)))
        (schemeStack_toSchPseudofunctor S))
        (⟨⟨f⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op L⟩) = ⟨⟨f⟩⟩ :=
      cast_eq _ _
    rw [mkStackHom, htransport (schemeStack_toSchPseudofunctor S) ⟨⟨f⟩⟩, hcast]
    rfl
  have hjRep := (representableOpenImmersion_iff j).mp hj
  let inRange (p : StackFieldPoint Y.toSchPseudofunctor) : Prop :=
    ∃ v : V.toSchPseudofunctor.obj ⟨op p.S⟩,
      Nonempty ((j.app ⟨op p.S⟩).toFunctor.obj v ≅ p.x)
  have hInRange_of_pullback :
      ∀ {S L : Scheme.{u}} (hS : IsSpecOfField S) (hL : IsSpecOfField L)
        (i : L ⟶ S) (x : Y.toSchPseudofunctor.obj ⟨op S⟩),
        (∃ vL : V.toSchPseudofunctor.obj ⟨op L⟩,
          Nonempty ((j.app ⟨op L⟩).toFunctor.obj vL ≅
            (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x)) →
        ∃ vS : V.toSchPseudofunctor.obj ⟨op S⟩,
          Nonempty ((j.app ⟨op S⟩).toFunctor.obj vS ≅ x) := by
    intro S L hS hL i x ⟨vL, ⟨eL⟩⟩
    let tS : StackInGroupoids.Hom (schemeStack S) Y := mkStackHom Y S x
    obtain ⟨RS, WS, eWS, hOpenWS⟩ := hjRep.2.2 S tS
    let ιS : WS ⟶ S := yoneda.preimage (eWS.inv ≫ RS.toBase)
    have hιS_eq : yoneda.map ιS = eWS.inv ≫ RS.toBase := yoneda.map_preimage _
    have : IsOpenImmersion ιS := hOpenWS
    have := RS.isEquivalence (op L)
    let cL : CategoricalPullback (j.app ⟨op L⟩).toFunctor (tS.app ⟨op L⟩).toFunctor :=
      { fst := vL
        snd := ⟨⟨i⟩⟩
        iso := eL ≪≫ eqToIso (hmkApp Y S L x i).symm }
    let rL : RS.space.obj (op L) := pt RS.space ((RS.equiv (op L)).asEquivalence.inverse.obj cL)
    let ℓ : L ⟶ WS := eWS.hom.app (op L) rL
    have hL_ne : Nonempty L := (isSpecOfField_subsingleton_nonempty hL).2
    have hS_sub : Subsingleton S := (isSpecOfField_subsingleton_nonempty hS).1
    have hSurjS : Function.Surjective ιS.base := fun s =>
      ⟨ℓ (Classical.choice hL_ne), hS_sub.elim _ s⟩
    have : Epi ιS.base := (TopCat.epi_iff_surjective ιS.base).mpr hSurjS
    have : IsIso ιS := IsOpenImmersion.isIso ιS
    let wS : RS.space.obj (op S) := eWS.inv.app (op S) (inv ιS)
    have hwS : RS.toBase.app (op S) wS = 𝟙 S := by
      have h1 : (eWS.inv ≫ RS.toBase).app (op S) (inv ιS) = inv ιS ≫ ιS := by
        rw [← hιS_eq]; rfl
      exact h1.trans (IsIso.inv_hom_id ιS)
    let cS := (RS.equiv (op S)).obj ⟨⟨wS⟩⟩
    have hcS_snd : cS.snd = (⟨⟨𝟙 S⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ S))) :=
      congrArg (fun m => ULift.up (Discrete.mk m)) hwS
    let eS1 : (j.app ⟨op S⟩).toFunctor.obj cS.fst ≅
        (tS.app ⟨op S⟩).toFunctor.obj (⟨⟨𝟙 S⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ S))) :=
      cS.iso ≪≫ eqToIso (congrArg (tS.app ⟨op S⟩).toFunctor.obj hcS_snd)
    let eS2 : (tS.app ⟨op S⟩).toFunctor.obj (⟨⟨𝟙 S⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ S))) ≅ x :=
      eqToIso (hmkApp Y S S x (𝟙 S)) ≪≫
        (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op S⟩)).app x
    exact ⟨cS.fst, ⟨eS1 ≪≫ eS2⟩⟩
  have hCompat : ∀ (p q : StackFieldPoint Y.toSchPseudofunctor),
      (∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ p.S) (i' : L ⟶ q.S),
        Nonempty ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj p.x ≅
          (Y.toSchPseudofunctor.map i'.op.toLoc).toFunctor.obj q.x)) →
      inRange p = inRange q := by
    rintro p q ⟨L, hL, i, i', ⟨α⟩⟩
    apply propext
    constructor
    · rintro ⟨vp, ⟨ep⟩⟩
      let vL := (V.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj vp
      let eL : (j.app ⟨op L⟩).toFunctor.obj vL ≅
          (Y.toSchPseudofunctor.map i'.op.toLoc).toFunctor.obj q.x :=
        ((Cat.Hom.toNatIso (j.naturality i.op.toLoc)).app vp) ≪≫
          (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso ep ≪≫ α
      exact hInRange_of_pullback q.isSpecOfField hL i' q.x ⟨vL, ⟨eL⟩⟩
    · rintro ⟨vq, ⟨eq'⟩⟩
      let vL := (V.toSchPseudofunctor.map i'.op.toLoc).toFunctor.obj vq
      let eL : (j.app ⟨op L⟩).toFunctor.obj vL ≅
          (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj p.x :=
        ((Cat.Hom.toNatIso (j.naturality i'.op.toLoc)).app vq) ≪≫
          (Y.toSchPseudofunctor.map i'.op.toLoc).toFunctor.mapIso eq' ≪≫ α.symm
      exact hInRange_of_pullback p.isSpecOfField hL i p.x ⟨vL, ⟨eL⟩⟩
  let pred : dmFiniteTypeProperStacks.points Y → Prop := Quot.lift inRange hCompat
  have hPred_jPts : ∀ v : dmFiniteTypeProperStacks.points V, pred (jPts v) := by
    intro v
    refine Quot.inductionOn v fun a => ?_
    let vHom : StackInGroupoids.Hom (schemeStack a.S) V := mkStackHom V a.S a.x
    have ha_ne : Nonempty a.S := (isSpecOfField_subsingleton_nonempty a.isSpecOfField).2
    let s₀ : a.S := Classical.choice ha_ne
    have hv_eq : Quot.mk _ a = dmFiniteTypeProperStacks.pointOfScheme V a.S vHom s₀ := by
      refine Quot.sound ⟨Spec (a.S.residueField s₀),
        ⟨a.S.residueField s₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        a.S.fromSpecResidueField s₀, 𝟙 _, ⟨?_⟩⟩
      exact ((V.toSchPseudofunctor.map (a.S.fromSpecResidueField s₀).op.toLoc).toFunctor.mapIso
          (((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapId ⟨op a.S⟩)).app a.x).symm ≪≫
            eqToIso (hmkApp V a.S a.S a.x (𝟙 a.S)).symm)) ≪≫
        ((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapId ⟨op (Spec (a.S.residueField s₀))⟩)).app _).symm
    rw [hv_eq, hjPtsEq a.S vHom s₀]
    exact ⟨(V.toSchPseudofunctor.map (a.S.fromSpecResidueField s₀).op.toLoc).toFunctor.obj
      ((vHom.app ⟨op a.S⟩).toFunctor.obj ⟨⟨𝟙 a.S⟩⟩),
      ⟨(Cat.Hom.toNatIso (j.naturality (a.S.fromSpecResidueField s₀).op.toLoc)).app _⟩⟩
  intro T
  let F := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} hA j).app (.mk (op T))).toFunctor
  have hRepIso : ∀ (x : (ofAlgSpace A).toSchPseudofunctor.obj ⟨op T⟩),
      let g : AlgSpace.ofScheme.obj T ⟶ A := InducedCategory.homMk (yonedaEquiv.symm (pt A.obj x))
      let t : StackInGroupoids.Hom (schemeStack T) Y :=
        Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) hA
      ∃ R : SpaceRep j t, IsIso R.toBase := by
    intro x
    let g : AlgSpace.ofScheme.obj T ⟶ A := InducedCategory.homMk (yonedaEquiv.symm (pt A.obj x))
    let t : StackInGroupoids.Hom (schemeStack T) Y :=
      Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) hA
    obtain ⟨R, W, eW, hOpenW⟩ := hjRep.2.2 T t
    let ι : W ⟶ T := yoneda.preimage (eW.inv ≫ R.toBase)
    have hι_eq : yoneda.map ι = eW.inv ≫ R.toBase := yoneda.map_preimage _
    have : IsOpenImmersion ι := hOpenW
    have hSurj : Function.Surjective ι.base := by
      intro s
      have hsB : dmFiniteTypeProperStacks.pointOfScheme Y T t s ∈ B := hU T g s
      obtain ⟨v, hv⟩ := hBV hsB
      have hPred : pred (dmFiniteTypeProperStacks.pointOfScheme Y T t s) := by
        rw [← hv]; exact hPred_jPts v
      obtain ⟨vs, ⟨evs⟩⟩ := hPred
      let Ks := Spec (T.residueField s)
      let fKs : Ks ⟶ T := T.fromSpecResidueField s
      have hNatKs : ((schemeStack T).toSchPseudofunctor.map fKs.op.toLoc).toFunctor.obj
          (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) =
          (⟨⟨fKs⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op Ks⟩) := by
        change (⟨⟨fKs ≫ 𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op Ks⟩) = ⟨⟨fKs⟩⟩
        rw [Category.comp_id]
      let evs' : (j.app ⟨op Ks⟩).toFunctor.obj vs ≅
          (t.app ⟨op Ks⟩).toFunctor.obj (⟨⟨fKs⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op Ks⟩) :=
        evs ≪≫ ((Cat.Hom.toNatIso (t.naturality fKs.op.toLoc)).app
          (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩)).symm ≪≫
          eqToIso (congrArg (t.app ⟨op Ks⟩).toFunctor.obj hNatKs)
      let cKs : CategoricalPullback (j.app ⟨op Ks⟩).toFunctor (t.app ⟨op Ks⟩).toFunctor :=
        { fst := vs
          snd := ⟨⟨fKs⟩⟩
          iso := evs' }
      have := R.isEquivalence (op Ks)
      let ER := (R.equiv (op Ks)).asEquivalence
      let rKs : R.space.obj (op Ks) := pt R.space (ER.inverse.obj cKs)
      have hrKs_eq : (⟨⟨rKs⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op Ks⟩) =
          ER.inverse.obj cKs := by
        exact (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := R.space) (op Ks)).symm_apply_apply
          (ER.inverse.obj cKs)
      have hrKs : R.toBase.app (op Ks) rKs = fKs := by
        have hε := ER.counitIso.app cKs
        have h1 : pt (yoneda.obj T) (ER.functor.obj (ER.inverse.obj cKs)).snd = fKs :=
          hom_eq (yoneda.obj T) hε.hom.snd
        have h2 : R.toBase.app (op Ks) rKs =
            pt (yoneda.obj T) ((R.equiv (op Ks)).obj ⟨⟨rKs⟩⟩).snd := rfl
        rw [h2, hrKs_eq]
        exact h1
      let ℓ : Ks ⟶ W := eW.hom.app (op Ks) rKs
      have hℓι : ℓ ≫ ι = fKs := by
        have h1 : (yoneda.map ι).app (op Ks) ℓ = (eW.inv ≫ R.toBase).app (op Ks) ℓ :=
          congrArg (fun η => η.app (op Ks) ℓ) hι_eq
        have h2 : eW.inv.app (op Ks) (eW.hom.app (op Ks) rKs) = rKs := by simp
        change ℓ ≫ ι = R.toBase.app (op Ks) (eW.inv.app (op Ks) (eW.hom.app (op Ks) rKs)) at h1
        rw [h2, hrKs] at h1
        exact h1
      have hKs_ne : Nonempty Ks := inferInstance
      let k0 : Ks := Classical.choice hKs_ne
      refine ⟨ℓ.base k0, ?_⟩
      change (ℓ ≫ ι).base k0 = s
      rw [hℓι]
      exact T.fromSpecResidueField_apply s k0
    have : Epi ι.base := (TopCat.epi_iff_surjective ι.base).mpr hSurj
    have : IsIso ι := IsOpenImmersion.isIso ι
    have hRtoBase_eq : R.toBase = eW.hom ≫ yoneda.map ι := by
      rw [hι_eq, Iso.hom_inv_id_assoc]
    have : IsIso R.toBase := by
      rw [hRtoBase_eq]; infer_instance
    exact ⟨R, inferInstance⟩
  have htx_eq : ∀ (x : (ofAlgSpace A).toSchPseudofunctor.obj ⟨op T⟩),
      let g : AlgSpace.ofScheme.obj T ⟶ A := InducedCategory.homMk (yonedaEquiv.symm (pt A.obj x))
      let t : StackInGroupoids.Hom (schemeStack T) Y :=
        Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) hA
      (t.app ⟨op T⟩).toFunctor.obj (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) =
        (hA.app ⟨op T⟩).toFunctor.obj x := by
    intro x
    cases x with | up d => cases d with | mk m =>
    have hm : (yonedaEquiv.symm m).app (op T) (𝟙 T) = m := by simp [yonedaEquiv]
    change (hA.app ⟨op T⟩).toFunctor.obj ⟨⟨(yonedaEquiv.symm m).app (op T) (𝟙 T)⟩⟩ =
      (hA.app ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩
    rw [hm]
  have hF_essSurj : F.EssSurj := ⟨fun x => by
    obtain ⟨R, hRiso⟩ := hRepIso x
    let g : AlgSpace.ofScheme.obj T ⟶ A := InducedCategory.homMk (yonedaEquiv.symm (pt A.obj x))
    let t : StackInGroupoids.Hom (schemeStack T) Y :=
      Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) hA
    let rT : R.space.obj (op T) := (asIso R.toBase).inv.app (op T) (𝟙 T)
    have hrT : R.toBase.app (op T) rT = 𝟙 T := by
      change (inv R.toBase ≫ R.toBase).app (op T) (𝟙 T) = 𝟙 T
      rw [IsIso.inv_hom_id]; rfl
    let cT := (R.equiv (op T)).obj ⟨⟨rT⟩⟩
    have hcT_snd : cT.snd = (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) :=
      congrArg (fun m => ULift.up (Discrete.mk m)) hrT
    let z : CategoricalPullback (hA.app ⟨op T⟩).toFunctor (j.app ⟨op T⟩).toFunctor :=
      { fst := x
        snd := cT.fst
        iso := (cT.iso ≪≫ eqToIso (congrArg (t.app ⟨op T⟩).toFunctor.obj hcT_snd) ≪≫
          eqToIso (htx_eq x)).symm }
    exact ⟨z, ⟨Iso.refl x⟩⟩⟩
  have hF_full_faithful : ∀ (z₁ z₂ : CategoricalPullback (hA.app ⟨op T⟩).toFunctor (j.app ⟨op T⟩).toFunctor)
      (α : F.obj z₁ ⟶ F.obj z₂), ∃! m : z₁ ⟶ z₂, F.map m = α := by
    intro z₁ z₂ α
    have hx : z₁.fst = z₂.fst := udEq α
    rcases z₁ with ⟨x₁, v₁, iso₁⟩
    rcases z₂ with ⟨x₂, v₂, iso₂⟩
    dsimp only at hx
    subst hx
    obtain ⟨R, hRiso⟩ := hRepIso x₁
    let g : AlgSpace.ofScheme.obj T ⟶ A := InducedCategory.homMk (yonedaEquiv.symm (pt A.obj x₁))
    let t : StackInGroupoids.Hom (schemeStack T) Y :=
      Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) hA
    let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
    let w₁ : CategoricalPullback (j.app ⟨op T⟩).toFunctor (t.app ⟨op T⟩).toFunctor :=
      ⟨v₁, idT, iso₁.symm ≪≫ eqToIso (htx_eq x₁).symm⟩
    let w₂ : CategoricalPullback (j.app ⟨op T⟩).toFunctor (t.app ⟨op T⟩).toFunctor :=
      ⟨v₂, idT, iso₂.symm ≪≫ eqToIso (htx_eq x₁).symm⟩
    have := R.isEquivalence (op T)
    let ER := (R.equiv (op T)).asEquivalence
    let r₁ : R.space.obj (op T) := pt R.space (ER.inverse.obj w₁)
    let r₂ : R.space.obj (op T) := pt R.space (ER.inverse.obj w₂)
    have hr₁_eq : (⟨⟨r₁⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op T⟩) =
        ER.inverse.obj w₁ := by
      exact (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := R.space) (op T)).symm_apply_apply
        (ER.inverse.obj w₁)
    have hr₂_eq : (⟨⟨r₂⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op T⟩) =
        ER.inverse.obj w₂ := by
      exact (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := R.space) (op T)).symm_apply_apply
        (ER.inverse.obj w₂)
    have hr₁ : R.toBase.app (op T) r₁ = 𝟙 T := by
      have h1 : pt (yoneda.obj T) (ER.functor.obj (ER.inverse.obj w₁)).snd = 𝟙 T :=
        hom_eq (yoneda.obj T) (ER.counitIso.app w₁).hom.snd
      have h2 : R.toBase.app (op T) r₁ =
          pt (yoneda.obj T) ((R.equiv (op T)).obj ⟨⟨r₁⟩⟩).snd := rfl
      rw [h2, hr₁_eq]; exact h1
    have hr₂ : R.toBase.app (op T) r₂ = 𝟙 T := by
      have h1 : pt (yoneda.obj T) (ER.functor.obj (ER.inverse.obj w₂)).snd = 𝟙 T :=
        hom_eq (yoneda.obj T) (ER.counitIso.app w₂).hom.snd
      have h2 : R.toBase.app (op T) r₂ =
          pt (yoneda.obj T) ((R.equiv (op T)).obj ⟨⟨r₂⟩⟩).snd := rfl
      rw [h2, hr₂_eq]; exact h1
    have hr_eq : r₁ = r₂ := by
      have h1 : (asIso R.toBase).inv.app (op T) (R.toBase.app (op T) r₁) =
          (asIso R.toBase).inv.app (op T) (R.toBase.app (op T) r₂) := by rw [hr₁, hr₂]
      change (R.toBase ≫ inv R.toBase).app (op T) r₁ = (R.toBase ≫ inv R.toBase).app (op T) r₂ at h1
      rw [IsIso.hom_inv_id] at h1
      exact h1
    have hinv_eq : ER.inverse.obj w₁ = ER.inverse.obj w₂ := by
      exact (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := R.space) (op T)).injective hr_eq
    let fw : w₁ ⟶ w₂ := (ER.counitIso.app w₁).inv ≫ ER.functor.map (eqToHom hinv_eq) ≫
      (ER.counitIso.app w₂).hom
    have hfw_w : (hA.app ⟨op T⟩).toFunctor.map (𝟙 x₁) ≫ iso₂.hom =
        iso₁.hom ≫ (j.app ⟨op T⟩).toFunctor.map fw.fst := by
      have hw := fw.w
      have hfsnd : fw.snd = 𝟙 idT := udSub _ _
      rw [hfsnd, (t.app ⟨op T⟩).toFunctor.map_id, Category.comp_id] at hw
      dsimp only [w₁, w₂, Iso.trans_hom, Iso.symm_hom, eqToIso.hom] at hw
      have hcancel := congrArg (· ≫ eqToHom (htx_eq x₁)) hw
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hcancel
      rw [(hA.app ⟨op T⟩).toFunctor.map_id, Category.id_comp]
      have hstep := congrArg (iso₁.hom ≫ · ≫ iso₂.hom) hcancel
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc] at hstep
      exact hstep.symm
    let m0 : (⟨x₁, v₁, iso₁⟩ : CategoricalPullback (hA.app ⟨op T⟩).toFunctor (j.app ⟨op T⟩).toFunctor) ⟶
        ⟨x₁, v₂, iso₂⟩ := ⟨𝟙 x₁, fw.fst, hfw_w⟩
    refine ⟨m0, udSub _ _, fun m _ => ?_⟩
    apply CategoricalPullback.hom_ext (udSub _ _)
    have hm1 : m.fst = 𝟙 x₁ := udSub _ _
    have hm_w : (j.app ⟨op T⟩).toFunctor.map m.snd ≫ w₂.iso.hom =
        w₁.iso.hom ≫ (t.app ⟨op T⟩).toFunctor.map (𝟙 idT) := by
      have hw := m.w
      rw [hm1, (hA.app ⟨op T⟩).toFunctor.map_id, Category.id_comp] at hw
      rw [(t.app ⟨op T⟩).toFunctor.map_id, Category.comp_id]
      dsimp only [w₁, w₂, Iso.trans_hom, Iso.symm_hom]
      have hstep := congrArg (iso₁.inv ≫ · ≫ iso₂.inv ≫ eqToHom (htx_eq x₁).symm) hw
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] at hstep
      exact hstep.symm
    let wm : w₁ ⟶ w₂ := ⟨m.snd, 𝟙 idT, hm_w⟩
    have hwm_eq : wm = fw := ER.inverse.map_injective (udSub _ _)
    exact congrArg CategoricalPullback.Hom.fst hwm_eq
  have : F.Full := ⟨fun {z₁ z₂} α => ⟨(hF_full_faithful z₁ z₂ α).choose,
    (hF_full_faithful z₁ z₂ α).choose_spec.1⟩⟩
  have : F.Faithful := ⟨fun {z₁ z₂} m₁ m₂ hm =>
    ((hF_full_faithful z₁ z₂ (F.map m₁)).choose_spec.2 m₁ rfl).trans
      ((hF_full_faithful z₁ z₂ (F.map m₁)).choose_spec.2 m₂ hm.symm).symm⟩
  exact {}

end HodgeAtoms.Stack
