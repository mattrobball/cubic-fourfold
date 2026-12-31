module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_iter
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_iter
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- The quotient scheme of the standard Edidin–Graham stable pair is isomorphic over `Spec k`
to the `r`-fold product of projective spaces of dimension `max c 1 - 1`. -/
theorem mkStandardStablePair_quotient_iso {k : Type u} [Field k] {r : ℕ}
    (v d : ℤ) (c : ℕ) (hc : d - v < (c : ℤ)) :
    let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (max c 1))) k
    let P : Over (Spec (CommRingCat.of k)) :=
      Over.mk (Proj.toSpecZero A ≫ Spec.map
        (CommRingCat.ofHom
          (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin (max c 1))) k).symm.toRingHom))
    let factors : ULift.{u} (Fin r) → Over (Spec (CommRingCat.of k)) := fun _ => P
    Nonempty ((mkStandardStablePair (k := k) (r := r) v d c hc).pair.quotient ≅ ∏ᶜ factors) := by
  intro A P factors
  let h := edidinGrahamStandardPair_geometry (K := k) r (max c 1) (by omega)
  let hex := Classical.choose_spec h
  obtain ⟨e, _⟩ := (Classical.choose_spec hex).2
  exact ⟨e⟩

/-- Unfolding `schemeStackOver`. -/
theorem schemeStackOver_def {S : Scheme.{u}} (X : Over S) :
    schemeStackOver X = ⟨schemeStack X.left, schemeStackMap X.hom⟩ := by
  rfl

/-- Unfolding `overProd`. -/
theorem overProd_def {S : Scheme.{u}} (P Q : Over S) :
    overProd P Q = Over.mk (pullback.fst P.hom Q.hom ≫ P.hom) := by
  rfl

/-- Base case of `constOverProd`. -/
theorem constOverProd_zero {S : Scheme.{u}} (P : Over S) :
    constOverProd P 0 = Over.mk (𝟙 S) := by
  rfl

/-- Inductive step of `constOverProd`. -/
theorem constOverProd_succ {S : Scheme.{u}} (P : Over S) (r : ℕ) :
    constOverProd P (r + 1) = overProd P (constOverProd P r) := by
  rfl

/-- Base case of `projProductIter`. -/
theorem projProductIter_nil (K : Type u) [CommRing K]
    (X : StackOver (Spec (CommRingCat.of K))) :
    projProductIter K [] X = X := by
  rfl

/-- Inductive step of `projProductIter`. -/
theorem projProductIter_cons (K : Type u) [CommRing K] (n : ℕ) (ns : List ℕ)
    (X : StackOver (Spec (CommRingCat.of K))) :
    projProductIter K (n :: ns) X =
      StackOver.twoFibreProduct (toBaseHomL (projStack K n))
        (toBaseHomL (projProductIter K ns X)) := by
  rfl

/-- The iterated projection `P^{n_r} × ... × P^{n_1} × X ⟶ X` over `Spec K`. -/
def projProductIter_proj (K : Type u) [CommRing K] :
    (ns : List ℕ) → (X : StackOver (Spec (CommRingCat.of K))) →
      StackOver.Hom (projProductIter K ns X) X
  | [], X => by
      refine StackOver.Hom.mk' (𝒳 := X) (𝒴 := X)
        (Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor) (fun _ _ => rfl)
  | n :: ns, X => by
      let s := StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
        (toBaseHomL (projProductIter K ns X))
      let p := projProductIter_proj K ns X
      refine StackOver.Hom.mk'
        (𝒳 := StackOver.twoFibreProduct (toBaseHomL (projStack K n))
          (toBaseHomL (projProductIter K ns X))) (𝒴 := X)
        (s.left.vcomp p.left) (fun T x =>
          (StackOver.Hom.str_app p T ((s.left.app ⟨op T⟩).toFunctor.obj x)).trans
            (StackOver.Hom.str_app s T x))

/-- Fibrewise equivalence identifying `X` with `projProductIter K [] X` compatibly with
`projProductIter_proj`. -/
theorem projProductIter_proj_nil_equiv (K : Type u) [CommRing K]
    (X : StackOver (Spec (CommRingCat.of K))) :
    ∃ e : StackOver.Hom X (projProductIter K [] X),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (projProductIter_proj K [] X).left)
        (Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor)) := by
  let e : StackOver.Hom X (projProductIter K [] X) :=
    StackOver.Hom.mk' (𝒳 := X) (𝒴 := X)
      (Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor) (fun _ _ => rfl)
  refine ⟨e, ?_, ?_⟩
  · rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    change (Functor.id _).IsEquivalence
    infer_instance
  · let u : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor
    exact ⟨Bicategory.leftUnitor u⟩

/-- Fibrewise equivalence identifying `P^n_K × projProductIter K ns X` with
`projProductIter K (n :: ns) X` compatibly with `projProductIter_proj`. -/
theorem projProductIter_proj_cons_equiv (K : Type u) [CommRing K] (n : ℕ) (ns : List ℕ)
    (X : StackOver (Spec (CommRingCat.of K))) :
    ∃ e : StackOver.Hom
      (StackOver.twoFibreProduct (toBaseHomL (projStack K n))
        (toBaseHomL (projProductIter K ns X)))
      (projProductIter K (n :: ns) X),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (projProductIter_proj K (n :: ns) X).left)
        ((StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
            (toBaseHomL (projProductIter K ns X))).left.vcomp
          (projProductIter_proj K ns X).left)) := by
  let Y := StackOver.twoFibreProduct (toBaseHomL (projStack K n))
    (toBaseHomL (projProductIter K ns X))
  let e : StackOver.Hom Y (projProductIter K (n :: ns) X) :=
    StackOver.Hom.mk' (𝒳 := Y) (𝒴 := Y)
      (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor) (fun _ _ => rfl)
  refine ⟨e, ?_, ?_⟩
  · rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    change (Functor.id _).IsEquivalence
    infer_instance
  · let u : Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      (StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
          (toBaseHomL (projProductIter K ns X))).left.vcomp
        (projProductIter_proj K ns X).left
    exact ⟨Bicategory.leftUnitor u⟩

/-- Pulling back `pullbackIter K ns B` along a morphism `e : Z ⟶ projProductIter K ns X`
whose composite with the iterated projection is 2-isomorphic to `p : Z ⟶ X` yields a module
whose carrier is isomorphic to the carrier of `p^* B`. -/
theorem pullbackIter_pullback_carrier_iso {K : Type u} [CommRing K]
    {X Z : StackOver (Spec (CommRingCat.of K))}
    (B : StackFiniteLocallyFreeModule X.X) :
    ∀ (ns : List ℕ) (e : StackOver.Hom Z (projProductIter K ns X))
      (p : StackOver.Hom Z X),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (projProductIter_proj K ns X).left) p.left) →
      Nonempty ((stackFiniteLocallyFree_pullback e.left (pullbackIter K ns B)).carrier ≅
        (stackFiniteLocallyFree_pullback p.left B).carrier)
  | [], e, p, ⟨σ⟩ => by
      let ue : Z.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := e.left
      let up : Z.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := p.left
      have hσ : ue ≫ 𝟙 X.X.toSchPseudofunctor ≅ up := σ
      let τ : up ≅ ue := hσ.symm ≪≫ Bicategory.rightUnitor ue
      exact pullback_carrier_iso_of_modification τ B
  | n :: ns, e, p, ⟨σ⟩ => by
      let s := StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
        (toBaseHomL (projProductIter K ns X))
      let e' : StackOver.Hom Z
          (StackOver.twoFibreProduct (toBaseHomL (projStack K n))
            (toBaseHomL (projProductIter K ns X))) := e
      let es : StackOver.Hom Z (projProductIter K ns X) :=
        StackOver.Hom.mk' (e'.left.vcomp s.left) (fun T x =>
          (StackOver.Hom.str_app s T ((e'.left.app ⟨op T⟩).toFunctor.obj x)).trans
            (StackOver.Hom.str_app e' T x))
      let ue : Z.X.toSchPseudofunctor ⟶
          (StackOver.twoFibreProduct (toBaseHomL (projStack K n))
            (toBaseHomL (projProductIter K ns X))).X.toSchPseudofunctor := e'.left
      let us : (StackOver.twoFibreProduct (toBaseHomL (projStack K n))
            (toBaseHomL (projProductIter K ns X))).X.toSchPseudofunctor ⟶
          (projProductIter K ns X).X.toSchPseudofunctor := s.left
      let upn : (projProductIter K ns X).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
        (projProductIter_proj K ns X).left
      let up : Z.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := p.left
      have hσ : ue ≫ (us ≫ upn) ≅ up := σ
      let σ' : (ue ≫ us) ≫ upn ≅ up := Bicategory.associator ue us upn ≪≫ hσ
      obtain ⟨i2⟩ := pullbackIter_pullback_carrier_iso B ns es p ⟨σ'⟩
      let i1 := stackFiniteLocallyFree_pullbackCompIso e'.left s.left (pullbackIter K ns B)
      exact ⟨i1 ≪≫ i2⟩

end HodgeAtoms.Stack
