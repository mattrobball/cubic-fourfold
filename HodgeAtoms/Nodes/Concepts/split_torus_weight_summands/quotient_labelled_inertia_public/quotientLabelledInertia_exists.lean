module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.CoherentActionTrivialization
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.label_family
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.total_endo
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.group_point
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z r

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2


variable {S : Scheme.{u}} (G : Grp (Over S)) {Y : FppfSliceStack S}
variable {A : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}

/-- Two strong transformations transported along equalities of pseudofunctors are isomorphic
when they differ by a transformation isomorphic to the identity transport. -/
private theorem nonempty_iso_of_transport {B : Type*} [Bicategory B]
    {DF₁ DF₂ F W Z : B ⥤ᵖ Cat} (h₁ : DF₁ = F) (h₂ : DF₂ = F) (hW : W = Z)
    {α : DF₁ ⟶ DF₂} {q'' : DF₂ ⟶ W} {quot'' : DF₁ ⟶ W}
    (μ : α ≅ eqToHom (h₁.trans h₂.symm)) (ν : α ≫ q'' ≅ quot'') :
    Nonempty ((h₂ ▸ hW ▸ q'' : F ⟶ Z) ≅ (h₁ ▸ hW ▸ quot'')) := by
  subst h₁ h₂ hW
  exact ⟨(Bicategory.whiskerRightIso μ q'' ≪≫ Bicategory.leftUnitor _).symm ≪≫ ν⟩

/-- An isomorphism out of the total functor of `q` induces one out of the total functor of
`p ≫ q`, with the same components. -/
private theorem exists_totalComp_iso {C : Type u} [Category.{v} C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (p : F ⟶ G) (q : G ⟶ H)
    {E : Type*} [Category E] {c : H.CoGrothendieck ⥤ E} {d : G.CoGrothendieck ⥤ E}
    (ρ : Pseudofunctor.CoGrothendieck.map q ⋙ c ≅ d) :
    ∃ φ : Pseudofunctor.CoGrothendieck.map (p ≫ q) ⋙ c ≅ Pseudofunctor.CoGrothendieck.map p ⋙ d,
      ∀ a, φ.hom.app a = ρ.hom.app ((Pseudofunctor.CoGrothendieck.map p).obj a) ∧
        φ.inv.app a = ρ.inv.app ((Pseudofunctor.CoGrothendieck.map p).obj a) := by
  refine ⟨Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso p q) c ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map p) ρ, fun a => ⟨?_, ?_⟩⟩
  · simp [Pseudofunctor.CoGrothendieck.mapCompIso]
  · simp [Pseudofunctor.CoGrothendieck.mapCompIso]
    exact (congrArg (ρ.inv.app ((Pseudofunctor.CoGrothendieck.map p).obj a) ≫ ·)
      (c.map_id ((Pseudofunctor.CoGrothendieck.map (p ≫ q)).obj a))).trans (Category.comp_id _)

/-- The automorphism of the composite (q p:T\times_S Y\to [Y/T]) induced by the
group label, after transporting the action to the trivial action. Its components
are the actual labelled arrows of the quotient transformation. -/
@[blueprint "quotient_labelled_inertia"]
theorem quotientLabelledInertia_exists (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A) :
    let P := yonedaGrp.obj G
    let p₀ := (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor
    let J := P.singleObjSection.toFunctor.toPseudofunctor
    let q : (OnBase Y).X.toSchPseudofunctor ⟶ (OnBase Q.stack).X.toSchPseudofunctor :=
      (coherentStackQuotientAtlas G Q).left
    let p : (groupSchemeActionProduct G.X (OnBase Y)).X.toSchPseudofunctor ⟶
        (OnBase Y).X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor G.X (OnBase Y)
    ∃ (q' : (trivialCoherentAction P Y.val).action ⟶ p₀.comp Q.stack.val)
      (_ : triv.hom ≫ q' ≅ Q.quotient)
      (τ : p ≫ q ≅ p ≫ q)
      (ρ :
        let j' : Y.val ⟶ Q.stack.val := (trivialCoherentAction P Y.val).restrict ▸
          identityLabelProjection G Q.stack.val ▸ J.whiskerLeft q'
        Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison Q.stack.val ≅
          sliceExtensionTotalComparison Y.val ⋙ Pseudofunctor.CoGrothendieck.map j'),
      (∀ x, (Pseudofunctor.CoGrothendieck.forget Q.stack.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison Y.val).obj x).base) (ρ.hom.app x)) ∧
      ∀ (V : Scheme.{u})
        (x : CategoricalPullback
          ((schemeOverStack G.X).toBase.app ⟨op V⟩).toFunctor
          ((OnBase Y).toBase.app ⟨op V⟩).toFunctor),
        let z : Pseudofunctor.CoGrothendieck (OnBase Y).X.toSchPseudofunctor := ⟨V, x.snd⟩
        let g := sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V x
        let m := ((Pseudofunctor.StrongTrans.isoApp τ ⟨op V⟩).hom.toNatTrans.app x)
        let m' := m.val
        HEq (ρ.inv.app z ≫ m' ≫ ρ.hom.app z).fiber
          ((trivialActionLabelIso (yonedaGrp.obj G) Y.val Q.stack.val q'
            x.snd.1.base g x.snd.1.fiber).hom ≫
            ((Q.stack.val.mapId ⟨op x.snd.1.base⟩).inv.toNatTrans.app _)) := by
  intro P p₀ J q p
  have : ∀ a, (triv.hom.app a).toFunctor.IsEquivalence := triv.isEquiv
  let e := triv.hom.equivalenceOfIsEquivalence
  let q' : (trivialCoherentAction P Y.val).action ⟶ p₀.comp Q.stack.val := e.inv ≫ Q.quotient
  let iso : triv.hom ≫ q' ≅ Q.quotient := (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso e.unit.symm Q.quotient ≪≫ Bicategory.leftUnitor _
  let j : Y.val ⟶ Q.stack.val := A.restrict ▸ identityLabelProjection G Q.stack.val ▸
    J.whiskerLeft Q.quotient
  let j' : Y.val ⟶ Q.stack.val := (trivialCoherentAction P Y.val).restrict ▸
    identityLabelProjection G Q.stack.val ▸ J.whiskerLeft q'
  obtain ⟨κ⟩ : Nonempty (j' ≅ j) :=
    nonempty_iso_of_transport A.restrict (trivialCoherentAction P Y.val).restrict
      (identityLabelProjection G Q.stack.val) triv.restrictIso
      ((J.whiskerLeftComp triv.hom q').symm ≪≫ (J.precomposition Cat).map₂Iso iso)
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : Pseudofunctor.CoGrothendieck.map q ⋙
        sliceExtensionTotalComparison Q.stack.val ≅
          sliceExtensionTotalComparison Y.val ⋙ Pseudofunctor.CoGrothendieck.map j,
      ∀ x, (Pseudofunctor.CoGrothendieck.forget Q.stack.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison Y.val).obj x).base) (ρ₀.hom.app x) := by
    have hq : q = (StackOver.ofSliceMap Y.property.1 Q.stack.property.1 Y.property.2
        Q.stack.property.2 j).left :=
      congrArg (fun a => a.left) (coherentStackQuotientAtlas_def G Q)
    rw [hq]
    exact StackOver.ofSliceMap_comparison Y.property.1 Q.stack.property.1 Y.property.2
      Q.stack.property.2 j
  let ρ : Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison Q.stack.val ≅
      sliceExtensionTotalComparison Y.val ⋙ Pseudofunctor.CoGrothendieck.map j' :=
    ρ₀ ≪≫ Functor.isoWhiskerLeft (sliceExtensionTotalComparison Y.val)
      (coGrothendieckMapIso κ.symm)
  have hρ : ∀ x, (Pseudofunctor.CoGrothendieck.forget Q.stack.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison Y.val).obj x).base) (ρ.hom.app x) := fun x => by
    have := hρ₀ x
    have : (Pseudofunctor.CoGrothendieck.forget Q.stack.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison Y.val).obj x).base)
        ((Functor.isoWhiskerLeft (sliceExtensionTotalComparison Y.val)
          (coGrothendieckMapIso κ.symm)).hom.app x) := by
      change (Pseudofunctor.CoGrothendieck.forget Q.stack.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison Y.val).obj x).base)
        ((coGrothendieckMapIso κ.symm).hom.app ((sliceExtensionTotalComparison Y.val).obj x))
      rw [coGrothendieckMapIso_hom_app]
      exact IsHomLift.of_fac (Pseudofunctor.CoGrothendieck.forget Q.stack.val) _ _ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact IsHomLift.comp_lift_id_right (Pseudofunctor.CoGrothendieck.forget Q.stack.val) _ _ _
  obtain ⟨L, hL, hLq⟩ := exists_trivialActionLabel_family P Y.val Q.stack.val Y.val Q.stack.val q'
    (trivialCoherentAction P Y.val).restrict (identityLabelProjection G Q.stack.val) j' rfl
  let r := Pseudofunctor.CoGrothendieck.map p ⋙ sliceExtensionTotalComparison Y.val
  let ν : r ⋙ Pseudofunctor.CoGrothendieck.map j' ≅ r ⋙ Pseudofunctor.CoGrothendieck.map j' :=
    NatIso.ofComponents
      (fun a => (Pseudofunctor.CoGrothendieck.ι Q.stack.val (r.obj a).base).mapIso
        (L (r.obj a).base
          (sliceExtensionActionGroupPoint Y.property.1 Y.property.2 a.base a.fiber)
          (r.obj a).fiber))
      (fun {a b} f => hL _ _ (r.map f) _ _
        (sliceExtensionActionGroupPoint_total G Y.property.1 Y.property.2 f))
  obtain ⟨φ, hφ⟩ := exists_totalComp_iso p q ρ
  let μ := φ ≪≫ ν ≪≫ φ.symm
  have hμ : ∀ a, (μ.hom.app a).base = 𝟙 _ := fun a => by
    have h : (μ.hom.app a).base = (φ.hom.app a).base ≫ 𝟙 _ ≫ (φ.inv.app a).base := rfl
    rw [h, Category.id_comp]
    exact congrArg Pseudofunctor.CoGrothendieck.Hom.base (φ.hom_inv_id_app a)
  obtain ⟨τ, hτ⟩ := exists_sliceExtension_iso_of_total Q.stack.val (p ≫ q) μ hμ
  refine ⟨q', iso, τ, ρ, hρ, fun V x => ?_⟩
  intro z g m m'
  have hm : m' = μ.hom.app ⟨V, x⟩ := by
    change ((Pseudofunctor.StrongTrans.isoApp τ ⟨op V⟩).hom.toNatTrans.app x).1 = _
    rw [Pseudofunctor.StrongTrans.isoApp_hom]
    exact hτ V x
  have key : ρ.inv.app z ≫ m' ≫ ρ.hom.app z =
      (Pseudofunctor.CoGrothendieck.ι Q.stack.val x.snd.1.base).map
        (L x.snd.1.base g x.snd.1.fiber).hom := by
    have h : μ.hom.app ⟨V, x⟩ = ρ.hom.app z ≫ ν.hom.app ⟨V, x⟩ ≫ ρ.inv.app z := by
      change φ.hom.app ⟨V, x⟩ ≫ ν.hom.app ⟨V, x⟩ ≫ φ.inv.app ⟨V, x⟩ = _
      rw [(hφ _).1, (hφ _).2]
      rfl
    rw [hm, h]
    simp only [Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
    exact Category.comp_id _
  refine HEq.trans (congr_arg_heq (fun n => n.fiber) key) ?_
  obtain ⟨ho, hl⟩ := hLq x.snd.1.base g x.snd.1.fiber x.snd.1.fiber HEq.rfl
  have gen : ∀ {o o' : Q.stack.val.obj ⟨op x.snd.1.base⟩} (_ : o = o') (l : o ⟶ o) (l' : o' ⟶ o'),
      HEq l l' →
        HEq (l ≫ (Q.stack.val.mapId ⟨op x.snd.1.base⟩).inv.toNatTrans.app o)
          (l' ≫ (Q.stack.val.mapId ⟨op x.snd.1.base⟩).inv.toNatTrans.app o') := by
    intro o o' h l l' hll
    subst h
    rw [eq_of_heq hll]
  exact gen (eq_of_heq ho) _ _ hl

end HodgeAtoms.Stack
