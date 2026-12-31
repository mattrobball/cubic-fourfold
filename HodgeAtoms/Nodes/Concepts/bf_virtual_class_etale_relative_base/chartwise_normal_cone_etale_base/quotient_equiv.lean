module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_quotient_substack_public.NormalConeFactors_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z

/-- If the pushforward along a morphism of coefficient sheaves with identity on the target
sheaf factors through `j`, then the original quotient object factors through `j`. -/
@[blueprint "HodgeAtoms.Stack.normalConeFactors_of_pushforward"]
theorem normalConeFactors_of_pushforward
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ T : C, HasWeakSheafify (J.over T) (Type w)]
    [∀ T : C, (J.over T).WEqualsLocallyBijective (Type w)]
    {A A' B : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B}
    (φ : A' ⟶ A) (hcomm : d' = φ ≫ d)
    (H : Cᵒᵖ ⥤ Type z) (j : ∀ T : C, H.obj (op T) → B.obj.obj (op T))
    (U : C) (x : sliceQuotientObjects J A' B d' U)
    (h : NormalConeFactors J A B d H j U
      ((QuotientObject.pushforward (J := J.over U)
        ((J.overPullback AddCommGrpCat U).map φ)
        (𝟙 ((J.overPullback AddCommGrpCat U).obj B))
        (by rw [hcomm, Functor.map_comp, Category.comp_id])).obj x)) :
    NormalConeFactors J A' B d' H j U x := by
  let R := J.overPullback AddCommGrpCat.{w} U
  let φU : R.obj A' ⟶ R.obj A := R.map φ
  let commU : R.map d' ≫ 𝟙 (R.obj B) = φU ≫ R.map d := by
    rw [hcomm, Functor.map_comp, Category.comp_id]
  change NormalConeFactors J A B d H j U
    ((QuotientObject.pushforward (J := J.over U) φU (𝟙 (R.obj B)) commU).obj x) at h
  obtain ⟨lift, hfac, hnat⟩ := h
  let toMap (W : Over U) (s : x.torsor.sheaf.obj.obj (op W)) :
      ((QuotientObject.pushforward (J := J.over U) φU (𝟙 (R.obj B)) commU).obj x).torsor.sheaf.obj.obj
        (op W) :=
    (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φU)).hom.app (op W) s
  refine ⟨fun W s => lift W (toMap W s), ?_, ?_⟩
  · intro W s
    have h1 := hfac W (toMap W s)
    have h2 := QuotientObject.pushforward_toB_toMap (J := J.over U)
      φU (𝟙 (R.obj B)) commU x W s
    simpa using h1.trans h2
  · intro W W' h p
    have htm : ((QuotientObject.pushforward (J := J.over U) φU (𝟙 (R.obj B)) commU).obj x).torsor.sheaf.obj.map
        h.op (toMap W p) = toMap W' (x.torsor.sheaf.obj.map h.op p) := by
      exact ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φU)).hom.naturality_apply
        h.op p).symm
    change lift W' (toMap W' (x.torsor.sheaf.obj.map h.op p)) =
      H.map h.left.op (lift W (toMap W p))
    rw [← htm]
    exact hnat h (toMap W p)

/-- The factorization predicate is closed under isomorphisms of quotient objects. -/
@[blueprint "HodgeAtoms.Stack.normalConeFactors_of_iso"]
theorem normalConeFactors_of_iso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    (H : Cᵒᵖ ⥤ Type z) (j : ∀ T : C, H.obj (op T) → B.obj.obj (op T))
    {U : C} {x y : sliceQuotientObjects J A B d U}
    (e : x ≅ y) (hx : NormalConeFactors J A B d H j U x) :
    NormalConeFactors J A B d H j U y := by
  obtain ⟨lift, fac, naturality⟩ := hx
  let i : y ⟶ x := e.inv
  refine ⟨fun W p => lift W (i.toIso.hom.hom.hom.app (op W) p), ?_, ?_⟩
  · intro W p
    exact (fac W _).trans (i.compatible W p)
  · intro W W' h p
    exact (congrArg (lift W')
      (NatTrans.naturality_apply i.toIso.hom.hom.hom h.op p)).trans (naturality h _)

/-- Pushforward along an isomorphism of the coefficient sheaves, with identity on the
target sheaf, carries the factorization predicate to the factorization predicate. -/
@[blueprint "HodgeAtoms.Stack.normalConeFactors_pushforward_of_iso"]
theorem normalConeFactors_pushforward_of_iso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ T : C, HasWeakSheafify (J.over T) (Type w)]
    [∀ T : C, (J.over T).WEqualsLocallyBijective (Type w)]
    {A A' B : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B}
    (φ0 : A' ≅ A) (hcomm : d' = φ0.hom ≫ d)
    (H : Cᵒᵖ ⥤ Type z) (j : ∀ T : C, H.obj (op T) → B.obj.obj (op T))
    (U : C) (x : sliceQuotientObjects J A' B d' U)
    (hx : NormalConeFactors J A' B d' H j U x) :
    NormalConeFactors J A B d H j U
      ((QuotientObject.pushforward (J := J.over U)
        ((J.overPullback AddCommGrpCat U).map φ0.hom)
        (𝟙 ((J.overPullback AddCommGrpCat U).obj B))
        (by rw [hcomm, Functor.map_comp, Category.comp_id])).obj x) := by
  let R := J.overPullback AddCommGrpCat.{w} U
  let φh : R.obj A' ⟶ R.obj A := R.map φ0.hom
  let φi : R.obj A ⟶ R.obj A' := R.map φ0.inv
  let comm_phi : R.map d' ≫ 𝟙 (R.obj B) = φh ≫ R.map d := by
    rw [hcomm, Functor.map_comp, Category.comp_id]
  let comm_psi : R.map d ≫ 𝟙 (R.obj B) = φi ≫ R.map d' := by
    have hφiφh : φi ≫ φh = 𝟙 (R.obj A) := by
      change R.map φ0.inv ≫ R.map φ0.hom = 𝟙 (R.obj A)
      rw [← Functor.map_comp, φ0.inv_hom_id]
      exact R.map_id A
    rw [Category.comp_id, hcomm, Functor.map_comp, ← Category.assoc, hφiφh,
      Category.id_comp]
  let y := (QuotientObject.pushforward (J := J.over U) φh (𝟙 (R.obj B)) comm_phi).obj x
  let z := (QuotientObject.pushforward (J := J.over U) φi (𝟙 (R.obj B)) comm_psi).obj y
  have hφhφi : φh ≫ φi = 𝟙 (R.obj A') := by
    change R.map φ0.hom ≫ R.map φ0.inv = 𝟙 (R.obj A')
    rw [← Functor.map_comp, φ0.hom_inv_id]
    exact R.map_id A'
  have h1 : 𝟙 (R.obj B) ≫ 𝟙 (R.obj B) = 𝟙 (R.obj B) := by simp
  let commComp : R.map d' ≫ (𝟙 (R.obj B) ≫ 𝟙 (R.obj B)) =
      (φh ≫ φi) ≫ R.map d' := by
    rw [Category.id_comp, comm_phi, Category.assoc, ← comm_psi, Category.comp_id]
  let commId : R.map d' ≫ 𝟙 (R.obj B) = 𝟙 (R.obj A') ≫ R.map d' := by simp
  have hfun : QuotientObject.pushforward (J := J.over U)
        (φh ≫ φi) (𝟙 (R.obj B) ≫ 𝟙 (R.obj B)) commComp =
      QuotientObject.pushforward (J := J.over U)
        (𝟙 (R.obj A')) (𝟙 (R.obj B)) commId :=
    QuotientObject.pushforward_congr hφhφi h1 commComp commId
  have hobj : (QuotientObject.pushforward (J := J.over U)
        (φh ≫ φi) (𝟙 (R.obj B) ≫ 𝟙 (R.obj B)) commComp).obj x =
      (QuotientObject.pushforward (J := J.over U)
        (𝟙 (R.obj A')) (𝟙 (R.obj B)) commId).obj x :=
    congrArg (fun F => F.obj x) hfun
  let cIso := QuotientObject.canonicalPushforwardCompositor (J := J.over U)
    φh (𝟙 (R.obj B)) comm_phi φi (𝟙 (R.obj B)) comm_psi
  let ι := @Classical.choose _ _
    (QuotientObject.pushforward_coherence (J := J.over U))
  have eZX : z ≅ x :=
    (cIso.app x).symm ≪≫ eqToIso hobj ≪≫ (ι (R.map d')).app x
  have hz : NormalConeFactors J A' B d' H j U z :=
    normalConeFactors_of_iso H j eZX.symm hx
  have hcomm_inv : d = φ0.inv ≫ d' := by
    rw [hcomm, ← Category.assoc, φ0.inv_hom_id, Category.id_comp]
  change NormalConeFactors J A B d H j U y
  exact normalConeFactors_of_pushforward (J := J) φ0.inv hcomm_inv H j U y hz

/-- An isomorphism of the two-term coefficient complexes with identity on the target
sheaf induces an equivalence of the normal-cone quotient substacks. -/
@[blueprint "HodgeAtoms.Stack.normalConeQuotientSubstack_equiv_of_arrowIso"]
theorem normalConeQuotientSubstack_equiv_of_arrowIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ T : C, HasWeakSheafify (J.over T) (Type w)]
    [∀ T : C, (J.over T).WEqualsLocallyBijective (Type w)]
    {A A' B : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B}
    (φ0 : A' ≅ A) (hcomm : d' = φ0.hom ≫ d)
    (H : Cᵒᵖ ⥤ Type z)
    (j : ∀ T : C, H.obj (op T) → B.obj.obj (op T)) :
    ∃ eta : normalConeQuotientSubstack J A' B d' H j ⟶
      normalConeQuotientSubstack J A B d H j,
      ∀ b, (eta.app b).toFunctor.IsEquivalence := by
  let comm : d' ≫ 𝟙 B = φ0.hom ≫ d := by rw [hcomm, Category.comp_id]
  obtain ⟨η, hηapp, -⟩ := QuotientObject.pushforward_stack_coherence (J := J)
  let η0 : abelianQuotientStack J A' B d' ⟶ abelianQuotientStack J A B d :=
    η d' d φ0.hom (𝟙 B) comm
  let P' := normalConeObjectProperty J A' B d' H j
  let P := normalConeObjectProperty J A B d H j
  have : P'.IsClosedUnderMapObj :=
    ⟨fun {_ _ x} hx f =>
      (normalConeObjectProperty_prop J A' B d' H j _ _).mpr
        (NormalConeFactors_pullback J A' B d' H j f.as.unop x
          ((normalConeObjectProperty_prop J A' B d' H j _ _).mp hx))⟩
  have : P.IsClosedUnderMapObj :=
    ⟨fun {_ _ x} hx f =>
      (normalConeObjectProperty_prop J A B d H j _ _).mpr
        (NormalConeFactors_pullback J A B d H j f.as.unop x
          ((normalConeObjectProperty_prop J A B d H j _ _).mp hx))⟩
  let liftedSource : P'.fullsubcategory ⟶ abelianQuotientStack J A B d := P'.ι ≫ η0
  have ht : ∀ b x, P.prop b ((liftedSource.app b).toFunctor.obj x) := by
    intro b x
    rcases b with ⟨b⟩
    rcases b with ⟨U⟩
    let R := J.overPullback AddCommGrpCat.{w} U
    let xo : sliceQuotientObjects J A' B d' U := x.obj
    have hx : NormalConeFactors J A' B d' H j U xo :=
      (normalConeObjectProperty_prop J A' B d' H j ⟨op U⟩ x.obj).mp x.property
    have hηeq := hηapp d' d φ0.hom (𝟙 B) comm U
    have hpush : NormalConeFactors J A B d H j U
        ((QuotientObject.pushforward (J := J.over U)
          (R.map φ0.hom) (𝟙 (R.obj B))
          (by rw [hcomm, Functor.map_comp, Category.comp_id])).obj xo) :=
      normalConeFactors_pushforward_of_iso φ0 hcomm H j U xo hx
    have hgoal : P.prop ⟨op U⟩ ((liftedSource.app ⟨op U⟩).toFunctor.obj x) := by
      change P.prop ⟨op U⟩ ((η0.app ⟨op U⟩).toFunctor.obj x.obj)
      rw [hηeq]
      exact (normalConeObjectProperty_prop J A B d H j ⟨op U⟩ _).mpr hpush
    exact hgoal
  change ∃ eta : P'.fullsubcategory ⟶ P.fullsubcategory,
    ∀ b, (eta.app b).toFunctor.IsEquivalence
  let eta : P'.fullsubcategory ⟶ P.fullsubcategory :=
    { app := fun b => Cat.Hom.ofFunctor ((P.prop b).lift (liftedSource.app b).toFunctor (ht b))
      naturality := fun {a b} f => Cat.Hom.isoMk
        ((((P.prop b).fullyFaithfulι).whiskeringRight _).preimageIso
          (Cat.Hom.toNatIso (liftedSource.naturality f)))
      naturality_naturality := fun {_ _ _ _} α => by
        apply Cat.Hom₂.ext; ext x
        apply (P.prop _).fullyFaithfulι.map_injective
        exact congrArg (fun τ => τ.toNatTrans.app x) (liftedSource.naturality_naturality α)
      naturality_id := fun a => by
        apply Cat.Hom₂.ext; ext x
        apply (P.prop _).fullyFaithfulι.map_injective
        exact congrArg (fun τ => τ.toNatTrans.app x) (liftedSource.naturality_id a)
      naturality_comp := fun f g => by
        apply Cat.Hom₂.ext; ext x
        apply (P.prop _).fullyFaithfulι.map_injective
        exact congrArg (fun τ => τ.toNatTrans.app x) (liftedSource.naturality_comp f g) }
  refine ⟨eta, ?_⟩
  intro b
  rcases b with ⟨b⟩
  rcases b with ⟨U⟩
  let R := J.overPullback AddCommGrpCat.{w} U
  let φh : R.obj A' ⟶ R.obj A := R.map φ0.hom
  let φi : R.obj A ⟶ R.obj A' := R.map φ0.inv
  let commU : R.map d' ≫ 𝟙 (R.obj B) = φh ≫ R.map d := by
    rw [hcomm, Functor.map_comp, Category.comp_id]
  have hφhφi : φh ≫ φi = 𝟙 (R.obj A') := by
    change R.map φ0.hom ≫ R.map φ0.inv = 𝟙 (R.obj A')
    rw [← Functor.map_comp, φ0.hom_inv_id]
    exact R.map_id A'
  have hφiφh : φi ≫ φh = 𝟙 (R.obj A) := by
    change R.map φ0.inv ≫ R.map φ0.hom = 𝟙 (R.obj A)
    rw [← Functor.map_comp, φ0.inv_hom_id]
    exact R.map_id A
  let commInv : R.map d ≫ 𝟙 (R.obj B) = φi ≫ R.map d' := by
    rw [Category.comp_id, hcomm, Functor.map_comp, ← Category.assoc, hφiφh, Category.id_comp]
  let F0 := (η0.app ⟨op U⟩).toFunctor
  have hηeq := hηapp d' d φ0.hom (𝟙 B) comm U
  have hFpush : Functor.IsEquivalence
      (QuotientObject.pushforward (J := J.over U) φh (𝟙 (R.obj B)) commU) := by
    let Fp := QuotientObject.pushforward (J := J.over U) φh (𝟙 (R.obj B)) commU
    let Gp := QuotientObject.pushforward (J := J.over U) φi (𝟙 (R.obj B)) commInv
    have h1 : 𝟙 (R.obj B) ≫ 𝟙 (R.obj B) = 𝟙 (R.obj B) := Category.comp_id _
    let commFG : R.map d' ≫ (𝟙 (R.obj B) ≫ 𝟙 (R.obj B)) = (φh ≫ φi) ≫ R.map d' := by
      rw [Category.id_comp, commU, Category.assoc, ← commInv, Category.comp_id]
    let commGF : R.map d ≫ (𝟙 (R.obj B) ≫ 𝟙 (R.obj B)) = (φi ≫ φh) ≫ R.map d := by
      rw [Category.id_comp, commInv, Category.assoc, ← commU, Category.comp_id]
    let commId' : R.map d' ≫ 𝟙 (R.obj B) = 𝟙 (R.obj A') ≫ R.map d' := by simp
    let commId : R.map d ≫ 𝟙 (R.obj B) = 𝟙 (R.obj A) ≫ R.map d := by simp
    let cFG := QuotientObject.canonicalPushforwardCompositor (J := J.over U)
      φh (𝟙 (R.obj B)) commU φi (𝟙 (R.obj B)) commInv
    let cGF := QuotientObject.canonicalPushforwardCompositor (J := J.over U)
      φi (𝟙 (R.obj B)) commInv φh (𝟙 (R.obj B)) commU
    let ι := @Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))
    have hFG : QuotientObject.pushforward (J := J.over U)
          (φh ≫ φi) (𝟙 (R.obj B) ≫ 𝟙 (R.obj B)) commFG =
        QuotientObject.pushforward (J := J.over U) (𝟙 (R.obj A')) (𝟙 (R.obj B)) commId' :=
      QuotientObject.pushforward_congr hφhφi h1 commFG commId'
    have hGF : QuotientObject.pushforward (J := J.over U)
          (φi ≫ φh) (𝟙 (R.obj B) ≫ 𝟙 (R.obj B)) commGF =
        QuotientObject.pushforward (J := J.over U) (𝟙 (R.obj A)) (𝟙 (R.obj B)) commId :=
      QuotientObject.pushforward_congr hφiφh h1 commGF commId
    let eqv := CategoryTheory.Equivalence.mk Fp Gp
      ((ι (R.map d')).symm ≪≫ eqToIso hFG.symm ≪≫ cFG)
      (cGF.symm ≪≫ eqToIso hGF ≪≫ (ι (R.map d)))
    exact eqv.isEquivalence_functor
  have hF0 : F0.IsEquivalence := by
    change (η0.app ⟨op U⟩).toFunctor.IsEquivalence
    rw [hηeq]
    exact hFpush
  let P0 := P'.prop ⟨op U⟩
  let P1 := P.prop ⟨op U⟩
  have : P1.IsClosedUnderIsomorphisms :=
    (inferInstance : P.IsClosedUnderIsomorphisms).isClosedUnderIsomorphisms ⟨op U⟩
  have hFobj : ∀ X : sliceQuotientObjects J A' B d' U,
      F0.obj X =
        (QuotientObject.pushforward (J := J.over U)
          (R.map φ0.hom) (𝟙 (R.obj B)) commU).obj X := by
    intro X
    change (η0.app ⟨op U⟩).toFunctor.obj X = _
    rw [hηeq]
    rfl
  have hdetect : ∀ X : sliceQuotientObjects J A' B d' U,
      P1 (F0.obj X) ↔ P0 X := by
    intro X
    have e1 : P1 (F0.obj X) = NormalConeFactors J A B d H j U (F0.obj X) :=
      normalConeObjectProperty_prop J A B d H j ⟨op U⟩ (F0.obj X)
    have e0 : P0 X = NormalConeFactors J A' B d' H j U X :=
      normalConeObjectProperty_prop J A' B d' H j ⟨op U⟩ X
    rw [e1, e0, hFobj X]
    constructor
    · intro h
      exact normalConeFactors_of_pushforward (J := J) φ0.hom hcomm H j U X h
    · intro h
      exact normalConeFactors_pushforward_of_iso φ0 hcomm H j U X h
  have : F0.IsEquivalence := hF0
  let Gfun := P1.lift (P0.ι ⋙ F0) fun X => (hdetect X.obj).mpr X.property
  have hG : Gfun.IsEquivalence := by
    have hGff : Gfun.FullyFaithful := Functor.FullyFaithful.ofCompFaithful (G := P1.ι)
      ((P0.fullyFaithfulι.comp F0.asEquivalence.fullyFaithfulFunctor).ofIso
        (P1.liftCompιIso _ _).symm)
    have hEss : Gfun.EssSurj := ⟨fun Y =>
      ⟨⟨F0.asEquivalence.inverse.obj Y.obj,
          (hdetect (F0.asEquivalence.inverse.obj Y.obj)).mp
            (P1.prop_of_iso (F0.asEquivalence.counitIso.app Y.obj).symm Y.property)⟩,
        ⟨P1.fullyFaithfulι.preimageIso (F0.asEquivalence.counitIso.app Y.obj)⟩⟩⟩
    exact { faithful := hGff.faithful, full := hGff.full, essSurj := hEss }
  have heta : (eta.app ⟨op U⟩).toFunctor = Gfun := rfl
  exact heta ▸ hG

end HodgeAtoms.Stack
