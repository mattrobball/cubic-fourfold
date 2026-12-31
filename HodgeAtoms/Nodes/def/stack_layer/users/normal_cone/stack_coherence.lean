module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_homotopy_restriction_naturality
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.naturality_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vcomp_naturality_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_compositor_restriction_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.strong_trans_transport


/-!
# Push-forward along chain maps as morphisms of stacks, with coherent modifications

There is one assignment `η`, for all morphisms of sheaves of abelian groups `d : A ⟶ B`,
`d' : A' ⟶ B'` and every chain map `φ` from `d` to `d'`, of a strong transformation
`η φ : [B/A] ⟶ [B'/A']` with components the slice push-forwards `h(φ)_U`, together with
modifications `η id ⟶ id`, `η (ψ ∘ φ) ⟶ η φ ≫ η ψ`, `η (φ + ψ) ⟶ σ` (with `σ` the pointwise tensor
of `h(φ)_U` and `h(ψ)_U` for the selected Picard structure) and `η φ ⟶ η ψ` for every homotopy `k`
from `φ` to `ψ`, whose components are the canonical identity, composition, sum and homotopy
isomorphisms.

This restates, on TauCeti's torsors, the project's old `two_term_complex_functoriality.stack_coherence`.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

open MonoidalCategory

/-- A bare family `η` of strong transformations between quotient-stack pseudofunctors has the
prescribed push-forward data when its component at every `U` is the slice push-forward for the
restricted chain map and its naturality isomorphism along every site arrow is, after identifying
the components at the ends with those slice push-forwards, the canonical restriction pullback
comparison. Bare families not satisfying this (for example a constant-zero family) are not terms
of `PushforwardStackTransformation` below. -/
private abbrev PushforwardStackComponents
    (η : ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
        Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
          (abelianQuotientStack J A' B' d')) : Prop :=
  ∃ hη_app : ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
      (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      (η d d' φ₀ φ₁ comm).app ⟨op U⟩ = ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).toCatHom,
    ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
      (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U),
      (η d d' φ₀ φ₁ comm).naturality g.op.toLoc =
        eqToIso (congrArg (fun F => (abelianQuotientStack J A B d).map g.op.toLoc ≫ F)
          (hη_app d d' φ₀ φ₁ comm V)) ≪≫
        Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm g) ≪≫
        eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc)
          (hη_app d d' φ₀ φ₁ comm U).symm)

/-- The canonical family of strong transformations used in stack coherence: a bare assignment
of a strong transformation to every commutative square of chain maps whose underlying family
satisfies `PushforwardStackComponents`, i.e. whose component at every `U` is the slice
push-forward functor for the restricted chain map and whose naturality isomorphism along every
site arrow is the canonical restriction pullback comparison after those fibre identifications.
The identity square for such a family therefore has the canonical identity-chain-map
push-forward functor as its component, not an arbitrary endofunctor. -/
private abbrev PushforwardStackTransformation :=
  Subtype (PushforwardStackComponents (C := C) (J := J))

/-- The identity modification clause of stack coherence, as a predicate on a canonical family
`η`: it asserts the modification from the assigned transformation of an identity chain map to
the identity transformation whose components are the canonical slice identity isomorphisms
transported along the fibre equalities in `PushforwardStackComponents η.1`. It is not asserted
for arbitrary bare families. -/
private abbrev PushforwardStackIdentityModification (η : PushforwardStackTransformation (C := C) (J := J)) : Prop :=
  ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification (η.1 d d (𝟙 _) (𝟙 _) (by simp))
        (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)),
      ∀ U : C,
        let ι := @Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))
        let e := ι ((J.overPullback AddCommGrpCat U).map d)
        ∃ (hl : (η.1 d d (𝟙 _) (𝟙 _) (by simp)).app ⟨op U⟩ =
            (QuotientObject.pushforward (𝟙 (A.over U)) (𝟙 (B.over U)) (by simp)).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).app ⟨op U⟩ =
            (𝟭 (sliceQuotientObjects J A B d U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm

/-- The composition modification clause of stack coherence, as a predicate on a canonical
family `η`: it asserts the modification from the assigned transformation of a composite chain
map to the composite of the assigned transformations, whose component at each `U` is the
canonical slice composition isomorphism transported along the fibre equalities in
`PushforwardStackComponents η.1` (for the composite and for both factors). It is not asserted
for arbitrary bare families, whose components need not be the slice push-forwards. -/
private abbrev PushforwardStackCompositionModification (η : PushforwardStackTransformation (C := C) (J := J)) : Prop :=
  ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
      {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B')
      (comm : d ≫ φ₁ = φ₀ ≫ d') (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'')
      (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification
        (η.1 d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
          (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]))
        (Pseudofunctor.StrongTrans.vcomp (η.1 d d' φ₀ φ₁ comm) (η.1 d' d'' ψ₀ ψ₁ comm')),
      ∀ U : C,
        let c := @Classical.choose _ _ (Classical.choose_spec
          (QuotientObject.pushforward_coherence (J := J.over U)))
        let e := c ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm])
          ((J.overPullback AddCommGrpCat U).map ψ₀)
          ((J.overPullback AddCommGrpCat U).map ψ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm'])
        ∃ (hl : (η.1 d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
              (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])).app ⟨op U⟩ =
            (QuotientObject.pushforward
              ((J.overPullback AddCommGrpCat U).map φ₀ ≫ (J.overPullback AddCommGrpCat U).map ψ₀)
              ((J.overPullback AddCommGrpCat U).map φ₁ ≫ (J.overPullback AddCommGrpCat U).map ψ₁)
              (by rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm,
                Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm', Category.assoc])).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.vcomp (η.1 d d' φ₀ φ₁ comm)
              (η.1 d' d'' ψ₀ ψ₁ comm')).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
              (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm

/-- The additivity modification clause of stack coherence, as a predicate on a canonical family
`η`: it asserts a strong transformation with pointwise tensor slice components and a modification
from the assigned transformation of the sum, whose components are the canonical slice additivity
isomorphisms transported along the fibre equality in `PushforwardStackComponents η.1` for the
sum chain map. It is not asserted for arbitrary bare families. -/
private abbrev PushforwardStackAdditivityModification (η : PushforwardStackTransformation (C := C) (J := J)) : Prop :=
  ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (comm' : d ≫ ψ₁ = ψ₀ ≫ d'),
      ∃ σ : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
        (abelianQuotientStack J A' B' d'),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification
        (η.1 d d' (φ₀ + ψ₀) (φ₁ + ψ₁)
          (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])) σ,
      ∀ U : C,
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w).2
        ∃ (hl : (η.1 d d' (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']))).w)).toCatHom)
          (hr : σ.app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm

/-- The homotopy modification clause of stack coherence, as a predicate on a canonical family
`η`: for every chain homotopy it asserts the modification between the assigned transformations
whose component at each `U` is the slice homotopy isomorphism transported along the fibre
equalities in `PushforwardStackComponents η.1`. It is not asserted for arbitrary bare families,
whose components need not be the slice push-forwards between which the homotopy isomorphism
is defined. -/
private abbrev PushforwardStackHomotopyModification (η : PushforwardStackTransformation (C := C) (J := J)) : Prop :=
  ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (comm' : d ≫ ψ₁ = ψ₀ ≫ d') (k : B ⟶ A')
      (hk₀ : d ≫ k = ψ₀ - φ₀) (hk₁ : k ≫ d' = ψ₁ - φ₁),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification (η.1 d d' φ₀ φ₁ comm) (η.1 d d' ψ₀ ψ₁ comm'),
      ∀ U : C,
        ∃ (hl : (η.1 d d' φ₀ φ₁ comm).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).toCatHom)
          (hr : (η.1 d d' ψ₀ ψ₁ comm').app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫
            (Cat.Hom.isoMk ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.homotopyIso (J := J.over U) (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w (restrict.map k) (by rw [← Functor.map_comp, hk₀]; rfl) (by rw [← Functor.map_comp, hk₁]; rfl)))).hom ≫
            eqToHom hr.symm

open scoped Pseudofunctor.StrongTrans in
/-- It suffices to check a composite modification on the identified component
functors, using the ordinary pasted square for the two comparisons. -/
private theorem pasted_modification_square
    {X Y Z : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
    (T : X ⟶ Y) (S : Y ⟶ Z) (K : X ⟶ Z)
    {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    {PU : X.obj U ⥤ Y.obj U} {PV : X.obj V ⥤ Y.obj V}
    {QU : Y.obj U ⥤ Z.obj U} {QV : Y.obj V ⥤ Z.obj V}
    {LU : X.obj U ⥤ Z.obj U} {LV : X.obj V ⥤ Z.obj V}
    (hU : T.app U = PU.toCatHom) (hV : T.app V = PV.toCatHom)
    (kU : S.app U = QU.toCatHom) (kV : S.app V = QV.toCatHom)
    (lU : K.app U = LU.toCatHom) (lV : K.app V = LV.toCatHom)
    (a : (X.map f).toFunctor ⋙ PV ≅ PU ⋙ (Y.map f).toFunctor)
    (b : (Y.map f).toFunctor ⋙ QV ≅ QU ⋙ (Z.map f).toFunctor)
    (c : (X.map f).toFunctor ⋙ LV ≅ LU ⋙ (Z.map f).toFunctor)
    (ha : T.naturality f =
      eqToIso (congrArg (fun F => X.map f ≫ F) hV) ≪≫ Cat.Hom.isoMk a ≪≫
        eqToIso (congrArg (fun F => F ≫ Y.map f) hU.symm))
    (hb : S.naturality f =
      eqToIso (congrArg (fun F => Y.map f ≫ F) kV) ≪≫ Cat.Hom.isoMk b ≪≫
        eqToIso (congrArg (fun F => F ≫ Z.map f) kU.symm))
    (hc : K.naturality f =
      eqToIso (congrArg (fun F => X.map f ≫ F) lV) ≪≫ Cat.Hom.isoMk c ≪≫
        eqToIso (congrArg (fun F => F ≫ Z.map f) lU.symm))
    (eU : LU ≅ PU ⋙ QU) (eV : LV ≅ PV ⋙ QV)
    (hsq : ∀ x : X.obj U, c.hom.app x ≫ (Z.map f).toFunctor.map (eU.hom.app x) =
      eV.hom.app ((X.map f).toFunctor.obj x) ≫ QV.map (a.hom.app x) ≫ b.hom.app (PU.obj x)) :
    Bicategory.whiskerLeft (X.map f)
        (eqToHom lV ≫ (Cat.Hom.isoMk eV).hom ≫ eqToHom (congrArg₂ (· ≫ ·) hV kV).symm) ≫
      ((T ≫ S).naturality f).hom =
    (K.naturality f).hom ≫ Bicategory.whiskerRight
      (eqToHom lU ≫ (Cat.Hom.isoMk eU).hom ≫ eqToHom (congrArg₂ (· ≫ ·) hU kU).symm)
      (Z.map f) := by
  rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom, ha, hb, hc]
  have pasted := HodgeAtoms.Stack.vcomp_naturality_conj
    (X.map f).toFunctor (Y.map f).toFunctor (Z.map f).toFunctor hU hV kU kV a b
  erw [pasted]
  refine naturality_eqToHom_conj (X.map f).toFunctor (Z.map f).toFunctor
    lU (congrArg₂ (· ≫ ·) hU kU) lV (congrArg₂ (· ≫ ·) hV kV) c _
    eU.hom eV.hom ?_
  ext x
  simpa using hsq x

set_option backward.isDefEq.respectTransparency false in
/-- The slice push-forwards define a strong transformation family with their canonical components
and restriction naturality isomorphisms. -/
@[blueprint "def.stack_layer.users.normal_cone.stack_coherence.pushforward_transformation"]
private theorem exists_pushforward_stack_transformation :
    ∃ η : PushforwardStackTransformation (C := C) (J := J), PushforwardStackComponents (C := C) (J := J) η.1 := by
  classical
  refine ⟨⟨fun {A B A' B'} d d' φ₀ φ₁ comm =>
    { app := fun a =>
        (let restrict := J.overPullback AddCommGrpCat a.as.unop
         HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over a.as.unop) (restrict.map φ₀)
           (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w).toCatHom
      naturality := fun {a b} f =>
        Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm f.as.unop)
      naturality_naturality := by
        intro ⟨op U⟩ ⟨op V⟩ f g η
        obtain rfl := LocallyDiscrete.eq_of_hom η
        obtain rfl := Subsingleton.elim η (𝟙 f)
        cat_disch
      naturality_id := by
        intro a
        cases a
        rename_i as'
        dsimp only [abelianQuotientStack, LocallyDiscrete.mkPseudofunctor,
          CategoryTheory.pseudofunctorOfIsLocallyDiscrete]
        ext x
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
          Cat.Hom.isoMk_hom, Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app,
          Functor.whiskerLeft_app, Functor.whiskerRight_app,
          NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor,
          LocallyDiscrete.id_as, unop_id, eqToHom_refl,
          Category.comp_id]
        apply QuotientIso.ext
        apply Iso.ext
        apply Sheaf.Torsor.map_hom_ext
        have hα : (QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm (𝟙 (unop as'))).hom.app x =
            (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm (𝟙 (unop as')) x).hom := rfl
        have hq : ∀ {Y Z W' : sliceQuotientObjects J A' B' d' (unop as')} (q : Y ⟶ Z) (r : Z ⟶ W'),
            (q ≫ r).toIso.hom.hom = q.toIso.hom.hom ≫ r.toIso.hom.hom := fun _ _ => rfl
        have hπ' : ∀ y : sliceQuotientObjects J A' B' d' (unop as'),
            ((QuotientObject.pullbackIdIso J A' B' d' (unop as')).hom.app y).toIso.hom.hom =
              (J.overMapPullbackId (Type w) (unop as')).hom.app y.torsor.sheaf := fun _ => rfl
        simp only [hα, hq, hπ', ← Category.assoc]
        have hcomponentToMap :
            Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over (unop as'))).map
                ((J.overPullback AddCommGrpCat (unop as')).map φ₀))
              ((QuotientObject.pullbackFunctor J A B d (𝟙 (unop as'))).toCatHom.toFunctor.obj x).torsor ≫
              ((QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm
                (𝟙 (unop as')) x).hom.toIso.hom.hom) =
              (J.overMapPullback (Type w) (𝟙 (unop as'))).map (x.torsor.toMap _) := by
          simpa only [Functor.comp_obj, QuotientObject.restrictionComparisonComponent,
            QuotientObject.carrierRestrictionComparison,
            QuotientObject.carrierRestrictionComparison_forward]
            using Sheaf.Torsor.toMap_mapLift _ _
        rw [hcomponentToMap]
        have hnat : (J.overMapPullback (Type w) (𝟙 (unop as'))).map (x.torsor.toMap _) ≫
            (J.overMapPullbackId (Type w) (unop as')).hom.app
              ((QuotientObject.pushforward
                ((J.overPullback AddCommGrpCat (unop as')).map φ₀)
                ((J.overPullback AddCommGrpCat (unop as')).map φ₁)
                ((J.overPullback AddCommGrpCat (unop as')).map_commSq (CommSq.mk comm)).w
              ).obj x).torsor.sheaf =
            (J.overMapPullbackId (Type w) (unop as')).hom.app (x.torsor.sheaf) ≫
              (𝟭 _).map (x.torsor.toMap _) :=
          (J.overMapPullbackId (Type w) (unop as')).hom.naturality (x.torsor.toMap _)
        rw [hnat, Functor.id_map]
        have hmap : ((QuotientObject.pushforward
            ((J.overPullback AddCommGrpCat (unop as')).map φ₀)
            ((J.overPullback AddCommGrpCat (unop as')).map φ₁)
            ((J.overPullback AddCommGrpCat (unop as')).map_commSq (CommSq.mk comm)).w).map
            ((QuotientObject.pullbackIdIso J A B d (unop as')).hom.app x)).toIso.hom.hom =
          (((QuotientObject.pullbackIdIso J A B d (unop as')).hom.app x).pushforwardCarrierMap
            ((J.overPullback AddCommGrpCat (unop as')).map φ₀)).hom := rfl
        rw [hmap, QuotientIso.pushforwardCarrierMap, Sheaf.Torsor.toMap_mapLift]
        rfl
      naturality_comp := by
        intro a b c f g
        cases a
        rename_i U
        cases b
        rename_i V
        cases c
        rename_i W
        obtain ⟨f⟩ := f
        obtain ⟨g⟩ := g
        dsimp only [abelianQuotientStack, LocallyDiscrete.mkPseudofunctor,
          CategoryTheory.pseudofunctorOfIsLocallyDiscrete]
        ext x
        simp only [Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
          Cat.Hom.isoMk_hom, Cat.associator_hom_toNatTrans,
          Cat.associator_inv_toNatTrans, Cat.Hom.toNatTrans_comp,
          Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_hom_app, Functor.associator_inv_app,
          NatTrans.comp_app, NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor,
          Functor.comp_obj, Cat.Hom.comp_toFunctor,
          LocallyDiscrete.comp_as, unop_comp,
          Category.comp_id, Category.id_comp]
        apply QuotientIso.ext
        apply Iso.ext
        apply Sheaf.Torsor.map_hom_ext
        have hcomp' : ∀ {Y Z W' : sliceQuotientObjects J A' B' d' (unop W)} (q : Y ⟶ Z) (r : Z ⟶ W'),
            (q ≫ r).toIso.hom.hom = q.toIso.hom.hom ≫ r.toIso.hom.hom := fun _ _ => rfl
        have hα' : ∀ {U' V' : C} (h : V' ⟶ U') (y : sliceQuotientObjects J A B d U'),
            (QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm h).hom.app y =
              (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm h y).hom :=
          fun _ _ => rfl
        have hκ : ∀ y : sliceQuotientObjects J A B d (unop U),
            ((QuotientObject.pullbackCompIso J A B d g.unop f.unop).hom.app y).toIso.hom.hom =
              (J.overMapPullbackComp (Type w) g.unop f.unop).inv.app y.torsor.sheaf :=
          fun _ => rfl
        have hκ' : ∀ y : sliceQuotientObjects J A' B' d' (unop U),
            ((QuotientObject.pullbackCompIso J A' B' d' g.unop f.unop).hom.app y).toIso.hom.hom =
              (J.overMapPullbackComp (Type w) g.unop f.unop).inv.app y.torsor.sheaf :=
          fun _ => rfl
        have hpullMap : ∀ {P Q : Sheaf J AddCommGrpCat.{w}} {e : P ⟶ Q} {U' V' : C} (h : V' ⟶ U')
            {y z : sliceQuotientObjects J P Q e U'} (q : y ⟶ z),
            ((QuotientObject.pullbackFunctor J P Q e h).map q).toIso.hom.hom =
              (J.overMapPullback (Type w) h).map q.toIso.hom.hom := by intros; rfl
        simp only [hcomp', hα', hκ', hpullMap, ← Category.assoc]
        have hcomponentToMap : ∀ {U' V' : C} (h : V' ⟶ U') (y : sliceQuotientObjects J A B d U'),
            Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V')).map
                ((J.overPullback AddCommGrpCat V').map φ₀))
              ((QuotientObject.pullbackFunctor J A B d h).obj y).torsor ≫
              (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm h y).hom.toIso.hom.hom =
              (J.overMapPullback (Type w) h).map (y.torsor.toMap _) := by
          intro U' V' h y
          simpa only [Functor.comp_obj, QuotientObject.restrictionComparisonComponent,
            QuotientObject.carrierRestrictionComparison,
            QuotientObject.carrierRestrictionComparison_forward]
            using Sheaf.Torsor.toMap_mapLift _ _
        have hcomponentToMap' :
            Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over (unop W))).map
                ((J.overPullback AddCommGrpCat (unop W)).map φ₀))
              ((QuotientObject.pullbackFunctor J A B d f.unop ⋙
                QuotientObject.pullbackFunctor J A B d g.unop).obj x).torsor ≫
              (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm g.unop
                ((QuotientObject.pullbackFunctor J A B d f.unop).obj x)).hom.toIso.hom.hom =
            (J.overMapPullback (Type w) g.unop).map
              (((QuotientObject.pullbackFunctor J A B d f.unop).obj x).torsor.toMap _) := by
          simpa only [← Functor.comp_obj]
            using hcomponentToMap g.unop ((QuotientObject.pullbackFunctor J A B d f.unop).obj x)
        have hmap' : ((QuotientObject.pushforward            ((J.overPullback AddCommGrpCat (unop W)).map φ₀)
            ((J.overPullback AddCommGrpCat (unop W)).map φ₁)
            ((J.overPullback AddCommGrpCat (unop W)).map_commSq (CommSq.mk comm)).w).map
            ((QuotientObject.pullbackCompIso J A B d g.unop f.unop).hom.app x)).toIso.hom.hom =
          (((QuotientObject.pullbackCompIso J A B d g.unop f.unop).hom.app x).pushforwardCarrierMap
            ((J.overPullback AddCommGrpCat (unop W)).map φ₀)).hom := rfl
        rw [hmap', QuotientIso.pushforwardCarrierMap, Sheaf.Torsor.toMap_mapLift, hκ]
        rw [hcomponentToMap]
        have hnat' : (J.overMapPullback (Type w) (g.unop ≫ f.unop)).map (x.torsor.toMap _) ≫
            (J.overMapPullbackComp (Type w) g.unop f.unop).inv.app
              ((QuotientObject.pushforward
                ((J.overPullback AddCommGrpCat (unop U)).map φ₀)
                ((J.overPullback AddCommGrpCat (unop U)).map φ₁)
                ((J.overPullback AddCommGrpCat (unop U)).map_commSq (CommSq.mk comm)).w
              ).obj x).torsor.sheaf =
            (J.overMapPullbackComp (Type w) g.unop f.unop).inv.app x.torsor.sheaf ≫
              ((J.overMapPullback (Type w) f.unop) ⋙ (J.overMapPullback (Type w) g.unop)).map
                (x.torsor.toMap _) :=
          (J.overMapPullbackComp (Type w) g.unop f.unop).inv.naturality (x.torsor.toMap _)
        rw [hnat', Functor.comp_map]
        conv_rhs =>
          arg 1
          rw [Category.assoc]
          rw [hcomponentToMap']
        rw [Category.assoc, ← Functor.map_comp, hcomponentToMap] }, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
  · intro A B A' B' d d' φ₀ φ₁ comm U
    rfl
  · intro A B A' B' d d' φ₀ φ₁ comm U V g
    dsimp only
    simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
    rfl
  · intro A B A' B' d d' φ₀ φ₁ comm U
    rfl
  · intro A B A' B' d d' φ₀ φ₁ comm U V g
    dsimp only
    simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a strong transformation family whose components and restriction naturality isomorphisms
are the canonical push-forward data, the identity and composition modifications exist with the
canonical slice coherence components. -/
@[blueprint "def.stack_layer.users.normal_cone.stack_coherence.identity_composition"]
private theorem pushforward_identity_composition_modifications
    (η : PushforwardStackTransformation (C := C) (J := J))
    (hη : PushforwardStackComponents (C := C) (J := J) η.1) :
    PushforwardStackIdentityModification (C := C) (J := J) η ∧ PushforwardStackCompositionModification (C := C) (J := J) η := by
  obtain ⟨hη_app, hη_naturality⟩ := hη
  refine ⟨?_, ?_⟩
  · intro A B d
    let ι (U : C) := @Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))
    let e (U : C) := ι U ((J.overPullback AddCommGrpCat U).map d)
    have hl (U : C) : (η.1 d d (𝟙 _) (𝟙 _) (by simp)).app ⟨op U⟩ =
        (QuotientObject.pushforward (𝟙 (A.over U)) (𝟙 (B.over U)) (by simp)).toCatHom := by
      simpa using hη_app d d (𝟙 A) (𝟙 B) (by simp) U
    have hr (U : C) : (Pseudofunctor.StrongTrans.id
          (abelianQuotientStack J A B d)).app ⟨op U⟩ =
        (𝟭 (sliceQuotientObjects J A B d U)).toCatHom := rfl
    have hunit : ∀ {U V : C} (g : V ⟶ U) (x : sliceQuotientObjects J A B d U),
        (QuotientObject.restrictionPullbackComparison (𝟙 A) (𝟙 B) (by simp) g).hom.app x ≫
            (QuotientObject.pullbackFunctor J A B d g).map ((e U).hom.app x) =
          (e V).hom.app ((QuotientObject.pullbackFunctor J A B d g).obj x) := by
      intro U V g x
      have hform : ∀ (W : C) (y : sliceQuotientObjects J A B d W),
          ((e W).inv.app y).toIso.hom.hom =
            y.torsor.toMap ((abelianSheafToGrpSheaf (J.over W)).map (𝟙 (A.over W))) := by
        intro W y
        ext Z p
        exact (Classical.choose_spec (Classical.choose_spec
          (QuotientObject.pushforward_coherence (J := J.over W)))).2.2.2.2.1
          ((J.overPullback AddCommGrpCat W).map d) y Z.unop p
      have htoMap : ∀ (W : C) (y : sliceQuotientObjects J A B d W),
          y.torsor.toMap ((abelianSheafToGrpSheaf (J.over W)).map (𝟙 (A.over W))) ≫
            ((e W).hom.app y).toIso.hom.hom = 𝟙 y.torsor.sheaf := by
        intro W y
        rw [← hform W y, ← QuotientObject.quotientIso_comp_hom]
        have h2 : (e W).inv.app y ≫ (e W).hom.app y = 𝟙 y := by
          simpa using congrArg (fun τ => τ.app y) (e W).inv_hom_id
        rw [h2]
        rfl
      apply QuotientIso.ext
      apply Iso.ext
      apply Sheaf.Torsor.map_hom_ext
      simp only [QuotientObject.quotientIso_comp_hom,
        QuotientObject.restrictionPullbackComparison_hom_app]
      erw [QuotientObject.pullbackFunctor_map_hom J A B d g ((e U).hom.app x),
        ← Category.assoc, QuotientObject.restrictionComparisonComponent_toMap,
        ← Functor.map_comp, htoMap U x, htoMap V
          ((QuotientObject.pullbackFunctor J A B d g).obj x)]
      simp
      rfl
    have key {U V : C} (g : V ⟶ U) :
        Bicategory.whiskerLeft ((abelianQuotientStack J A B d).map g.op.toLoc)
            (eqToHom (hl V) ≫ (Cat.Hom.isoMk (e V)).hom ≫ eqToHom (hr V).symm) ≫
          ((Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).naturality
            g.op.toLoc).hom =
        ((η.1 d d (𝟙 _) (𝟙 _) (by simp)).naturality g.op.toLoc).hom ≫
          Bicategory.whiskerRight
            (eqToHom (hl U) ≫ (Cat.Hom.isoMk (e U)).hom ≫ eqToHom (hr U).symm)
            ((abelianQuotientStack J A B d).map g.op.toLoc) := by
      have hid : ((Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).naturality
            g.op.toLoc).hom =
          ((Bicategory.rightUnitor ((abelianQuotientStack J A B d).map g.op.toLoc)) ≪≫
            (Bicategory.leftUnitor ((abelianQuotientStack J A B d).map g.op.toLoc)).symm).hom :=
        rfl
      rw [hη_naturality d d (𝟙 _) (𝟙 _) (by simp) g, hid]
      ext x
      simp
      show eqToHom _ ≫ (e V).hom.app ((QuotientObject.pullbackFunctor J A B d g).obj x) ≫ 𝟙 _ =
        eqToHom _ ≫ ((QuotientObject.restrictionPullbackComparison (𝟙 A) (𝟙 B) (by simp) g).hom.app x ≫
          (QuotientObject.pullbackFunctor J A B d g).map ((e U).hom.app x))
      rw [hunit g x]
      simp only [Category.comp_id]
    let Γ : Pseudofunctor.StrongTrans.Modification (η.1 d d (𝟙 _) (𝟙 _) (by simp))
        (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)) :=
      { app := fun a => eqToHom (hl a.as.unop) ≫ (Cat.Hom.isoMk (e a.as.unop)).hom ≫
          eqToHom (hr a.as.unop).symm
        naturality := fun f => key f.as.unop }
    exact ⟨Γ, fun U => ⟨hl U, hr U, rfl⟩⟩
  · intro A B A' B' A'' B'' d d' d'' φ₀ φ₁ comm ψ₀ ψ₁ comm'
    have h : d ≫ (φ₁ ≫ ψ₁) = (φ₀ ≫ ψ₀) ≫ d'' := by
      rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]
    let c (U : C) :=
      let s := J.overPullback AddCommGrpCat U
      QuotientObject.canonicalPushforwardCompositor (J := J.over U)
        (s.map φ₀) (s.map φ₁) (s.map_commSq (CommSq.mk comm)).w
        (s.map ψ₀) (s.map ψ₁) (s.map_commSq (CommSq.mk comm')).w
    have hl (U : C) : (η.1 d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h).app ⟨op U⟩ =
        (QuotientObject.pushforward
          ((J.overPullback AddCommGrpCat U).map φ₀ ≫ (J.overPullback AddCommGrpCat U).map ψ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁ ≫ (J.overPullback AddCommGrpCat U).map ψ₁)
          (by rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm,
            Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm',
            Category.assoc])).toCatHom := by
      simpa only [← Functor.map_comp] using hη_app d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h U
    have hr (U : C) : (Pseudofunctor.StrongTrans.vcomp (η.1 d d' φ₀ φ₁ comm)
          (η.1 d' d'' ψ₀ ψ₁ comm')).app ⟨op U⟩ =
        ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
          (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom :=
      congrArg₂ (· ≫ ·) (hη_app d d' φ₀ φ₁ comm U) (hη_app d' d'' ψ₀ ψ₁ comm' U)
    have key {U V : C} (g : V ⟶ U) :=
      pasted_modification_square
        (X := abelianQuotientStack J A B d) (Y := abelianQuotientStack J A' B' d')
        (Z := abelianQuotientStack J A'' B'' d'')
        (η.1 d d' φ₀ φ₁ comm) (η.1 d' d'' ψ₀ ψ₁ comm')
        (η.1 d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h) g.op.toLoc
        (hη_app d d' φ₀ φ₁ comm U) (hη_app d d' φ₀ φ₁ comm V)
        (hη_app d' d'' ψ₀ ψ₁ comm' U) (hη_app d' d'' ψ₀ ψ₁ comm' V)
        (hl U) (hl V)
        (QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm g)
        (QuotientObject.restrictionPullbackComparison ψ₀ ψ₁ comm' g)
        (QuotientObject.restrictionPullbackComparison (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h g)
        (hη_naturality d d' φ₀ φ₁ comm g) (hη_naturality d' d'' ψ₀ ψ₁ comm' g)
        (hη_naturality d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h g) (c U) (c V)
        (QuotientObject.sliceCompositor_restriction_naturality φ₀ φ₁ comm ψ₀ ψ₁ comm' g)
    let Γ : Pseudofunctor.StrongTrans.Modification
        (η.1 d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h)
        (Pseudofunctor.StrongTrans.vcomp (η.1 d d' φ₀ φ₁ comm) (η.1 d' d'' ψ₀ ψ₁ comm')) :=
      { app := fun a => eqToHom (hl a.as.unop) ≫ (Cat.Hom.isoMk (c a.as.unop)).hom ≫
          eqToHom (hr a.as.unop).symm
        naturality := fun f => key f.as.unop }
    exact ⟨Γ, fun U => ⟨hl U, hr U, by
      rw [← QuotientObject.canonicalPushforwardCompositor_eq_choice]⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a strong transformation family whose components and restriction naturality isomorphisms
are the canonical push-forward data, the additivity modification exists with the canonical slice
sum components. -/
@[blueprint "def.stack_layer.users.normal_cone.stack_coherence.additivity_modification"]
private theorem pushforward_additivity_modification
    (η : PushforwardStackTransformation (C := C) (J := J))
    (hη : PushforwardStackComponents (C := C) (J := J) η.1) :
    PushforwardStackAdditivityModification (C := C) (J := J) η := by
  obtain ⟨hη_app, hη_naturality⟩ := hη
  intro A B A' B' d d' φ₀ ψ₀ φ₁ ψ₁ comm comm'
  let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
  let T := η.1 d d' (φ₀ + ψ₀) (φ₁ + ψ₁)
    (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])
  let S : ∀ a : LocallyDiscrete Cᵒᵖ,
      (abelianQuotientStack J A B d).obj a ⟶ (abelianQuotientStack J A' B' d').obj a :=
    fun a => letI := M' a.as.unop
      ((((let restrict := J.overPullback AddCommGrpCat a.as.unop;
          HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over a.as.unop)
            (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w).prod'
        (let restrict := J.overPullback AddCommGrpCat a.as.unop;
          HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over a.as.unop)
            (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)) ⋙
        tensor (sliceQuotientObjects J A' B' d' a.as.unop)).toCatHom)
  let eU (U : C) := letI := M' U
    Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
      ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map ψ₀)
      ((J.overPullback AddCommGrpCat U).map φ₁) ((J.overPullback AddCommGrpCat U).map ψ₁)
      ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w
      ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm')).w).2
  let i (a : LocallyDiscrete Cᵒᵖ) : T.app a ≅ S a :=
    eqToIso (hη_app d d' (φ₀ + ψ₀) (φ₁ + ψ₁) _ a.as.unop) ≪≫ Cat.Hom.isoMk (eU a.as.unop)
  obtain ⟨σ, hσ, Γ, hΓ⟩ := strongTrans_transport_exists T S i
  refine ⟨σ, Γ, fun U => ⟨hη_app d d' (φ₀ + ψ₀) (φ₁ + ψ₁) _ U, hσ ⟨op U⟩, ?_⟩⟩
  rw [hΓ ⟨op U⟩]
  dsimp only [i, eU]
  simp [Iso.trans_hom, Category.assoc]

/-- For a strong transformation family whose components and restriction naturality isomorphisms
are the canonical push-forward data, the homotopy modification exists with the canonical slice
homotopy components. -/
@[blueprint "def.stack_layer.users.normal_cone.stack_coherence.homotopy_modification"]
private theorem pushforward_homotopy_modification
    (η : PushforwardStackTransformation (C := C) (J := J))
    (hη : PushforwardStackComponents (C := C) (J := J) η.1) :
    PushforwardStackHomotopyModification (C := C) (J := J) η := by
  obtain ⟨hη_app, hη_naturality⟩ := hη
  intro A B A' B' d d' φ₀ ψ₀ φ₁ ψ₁ comm comm' k hk₀ hk₁
  let θ (U : C) :=
    (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.homotopyIso (J := J.over U) (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w (restrict.map k) (by rw [← Functor.map_comp, hk₀]; rfl) (by rw [← Functor.map_comp, hk₁]; rfl))
  let appU (U : C) : (η.1 d d' φ₀ φ₁ comm).app ⟨op U⟩ ⟶ (η.1 d d' ψ₀ ψ₁ comm').app ⟨op U⟩ :=
    eqToHom (hη_app d d' φ₀ φ₁ comm U) ≫ (Cat.Hom.isoMk (θ U)).hom ≫ eqToHom (hη_app d d' ψ₀ ψ₁ comm' U).symm
  have key : ∀ {U V : C} (g : V ⟶ U),
      Bicategory.whiskerLeft ((abelianQuotientStack J A B d).map g.op.toLoc) (appU V) ≫
          ((η.1 d d' ψ₀ ψ₁ comm').naturality g.op.toLoc).hom =
        ((η.1 d d' φ₀ φ₁ comm).naturality g.op.toLoc).hom ≫
          Bicategory.whiskerRight (appU U) ((abelianQuotientStack J A' B' d').map g.op.toLoc) := by
    intro U V g
    rw [hη_naturality d d' φ₀ φ₁ comm g, hη_naturality d d' ψ₀ ψ₁ comm' g]
    exact naturality_eqToHom_conj (XU := (abelianQuotientStack J A B d).obj ⟨op U⟩)
      (XV := (abelianQuotientStack J A B d).obj ⟨op V⟩)
      (YU := (abelianQuotientStack J A' B' d').obj ⟨op U⟩)
      (YV := (abelianQuotientStack J A' B' d').obj ⟨op V⟩)
      (QuotientObject.pullbackFunctor J A B d g) (QuotientObject.pullbackFunctor J A' B' d' g)
      (hη_app d d' φ₀ φ₁ comm U) (hη_app d d' ψ₀ ψ₁ comm' U)
      (hη_app d d' φ₀ φ₁ comm V) (hη_app d d' ψ₀ ψ₁ comm' V) _ _ _ _
      (QuotientObject.sliceHomotopy_restriction_naturality comm comm' k hk₀ hk₁ g)
  let Γ : Pseudofunctor.StrongTrans.Modification
      (η.1 d d' φ₀ φ₁ comm) (η.1 d d' ψ₀ ψ₁ comm') :=
    { app := fun a => appU a.as.unop
      naturality := fun f => key f.as.unop }
  exact ⟨Γ, fun U => ⟨hη_app d d' φ₀ φ₁ comm U, hη_app d d' ψ₀ ψ₁ comm' U, rfl⟩⟩

/-- For a strong transformation family whose components and restriction naturality isomorphisms
are the canonical push-forward data, the additivity and homotopy modifications exist with the
canonical slice components. -/
@[blueprint "def.stack_layer.users.normal_cone.stack_coherence.additivity_homotopy"]
private theorem pushforward_additivity_homotopy_modifications
    (η : PushforwardStackTransformation (C := C) (J := J))
    (hη : PushforwardStackComponents (C := C) (J := J) η.1) :
    PushforwardStackAdditivityModification (C := C) (J := J) η ∧ PushforwardStackHomotopyModification (C := C) (J := J) η := by
  exact ⟨pushforward_additivity_modification η hη, pushforward_homotopy_modification η hη⟩

open MonoidalCategory in
/-- There is one assignment of strong transformations `η φ : [B/A] ⟶ [B'/A']` with components the
slice push-forwards `h(φ)_U`, with modifications for identity, composition, sums and homotopies
whose components are the canonical identity, composition, sum and homotopy isomorphisms. -/
@[blueprint "def.stack_layer.users.normal_cone.stack_coherence"]
theorem QuotientObject.pushforward_stack_coherence :
    ∃ η : ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
      (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
      Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'),
    (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
      (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      (η d d' φ₀ φ₁ comm).app ⟨op U⟩ = ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).toCatHom) ∧
    (∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification (η d d (𝟙 _) (𝟙 _) (by simp))
        (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)),
      ∀ U : C,
        let ι := @Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))
        let e := ι ((J.overPullback AddCommGrpCat U).map d)
        ∃ (hl : (η d d (𝟙 _) (𝟙 _) (by simp)).app ⟨op U⟩ =
            (QuotientObject.pushforward (𝟙 (A.over U)) (𝟙 (B.over U)) (by simp)).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).app ⟨op U⟩ =
            (𝟭 (sliceQuotientObjects J A B d U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
    (∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
      {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B')
      (comm : d ≫ φ₁ = φ₀ ≫ d') (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'')
      (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification
        (η d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
          (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]))
        (Pseudofunctor.StrongTrans.vcomp (η d d' φ₀ φ₁ comm) (η d' d'' ψ₀ ψ₁ comm')),
      ∀ U : C,
        let c := @Classical.choose _ _ (Classical.choose_spec
          (QuotientObject.pushforward_coherence (J := J.over U)))
        let e := c ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm])
          ((J.overPullback AddCommGrpCat U).map ψ₀)
          ((J.overPullback AddCommGrpCat U).map ψ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm'])
        ∃ (hl : (η d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
              (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])).app ⟨op U⟩ =
            (QuotientObject.pushforward
              ((J.overPullback AddCommGrpCat U).map φ₀ ≫ (J.overPullback AddCommGrpCat U).map ψ₀)
              ((J.overPullback AddCommGrpCat U).map φ₁ ≫ (J.overPullback AddCommGrpCat U).map ψ₁)
              (by rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm,
                Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm', Category.assoc])).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.vcomp (η d d' φ₀ φ₁ comm)
              (η d' d'' ψ₀ ψ₁ comm')).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
              (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
    (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (comm' : d ≫ ψ₁ = ψ₀ ≫ d'),
      ∃ σ : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
        (abelianQuotientStack J A' B' d'),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification
        (η d d' (φ₀ + ψ₀) (φ₁ + ψ₁)
          (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])) σ,
      ∀ U : C,
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w).2
        ∃ (hl : (η d d' (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']))).w)).toCatHom)
          (hr : σ.app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
    (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (comm' : d ≫ ψ₁ = ψ₀ ≫ d') (k : B ⟶ A')
      (hk₀ : d ≫ k = ψ₀ - φ₀) (hk₁ : k ≫ d' = ψ₁ - φ₁),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification (η d d' φ₀ φ₁ comm) (η d d' ψ₀ ψ₁ comm'),
      ∀ U : C,
        ∃ (hl : (η d d' φ₀ φ₁ comm).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).toCatHom)
          (hr : (η d d' ψ₀ ψ₁ comm').app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫
            (Cat.Hom.isoMk ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.homotopyIso (J := J.over U) (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w (restrict.map k) (by rw [← Functor.map_comp, hk₀]; rfl) (by rw [← Functor.map_comp, hk₁]; rfl)))).hom ≫
            eqToHom hr.symm) := by
  classical
  obtain ⟨η, hη⟩ := exists_pushforward_stack_transformation (J := J)
  obtain ⟨hη_app, hη_naturality⟩ := hη
  let hη' : PushforwardStackComponents (C := C) (J := J) η.1 := ⟨hη_app, hη_naturality⟩
  obtain ⟨hId, hComp⟩ := pushforward_identity_composition_modifications η hη'
  obtain ⟨hAdd, hHom⟩ := pushforward_additivity_homotopy_modifications η hη'
  exact ⟨η.1, hη_app, hId, hComp, hAdd, hHom⟩

end HodgeAtoms.Stack
