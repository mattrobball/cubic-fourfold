module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# The small étale site of an algebraic space regarded as a stack

New-layer restatement (all schemes of a universe `u`, no base) of the old
`algebraicSpace_etaleSite_comparison` (stated there over `Spec ℂ` at universe 0, for a presheaf
with the algebraic-space property; nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For an algebraic space `V`, regarded as the stack `h_V`, the site `(h_V)_et` is the usual
small étale site of `V`: every object `(W, v)` is isomorphic, by an isomorphism with identity
underlying map, to `(W, h_φ)` for an étale morphism of algebraic spaces `φ : W ⟶ V`; and for
objects `(W', h_{φ'})` and `(W, h_φ)` the underlying map `ψ` of every morphism satisfies
`ψ ≫ φ = φ'`, and every such `ψ` underlies exactly one morphism. -/
@[blueprint "def.stack_layer.users.relative_duality.algebraic_space_etale_site"]
theorem algebraicSpace_etaleSite_comparison (V : AlgSpace.{u}) :
    (∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor,
      ∃ (φ : U.V ⟶ V) (hφ : IsEtaleSpaceHom φ)
        (e : U ≅ (⟨U.V, HodgeAtoms.Stack.ofPresheafHom φ.hom, (isEtaleSpaceHom_iff φ).1 hφ⟩ :
          AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor)),
        EtaleSiteHom.φ e.hom = 𝟙 U.V) ∧
    (∀ (A B : AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor)
        (φA : A.V ⟶ V) (φB : B.V ⟶ V),
      A.v = HodgeAtoms.Stack.ofPresheafHom φA.hom →
      B.v = HodgeAtoms.Stack.ofPresheafHom φB.hom →
        (∀ f : A ⟶ B, EtaleSiteHom.φ f ≫ φB = φA) ∧
          ∀ ψ : A.V ⟶ B.V, ψ ≫ φB = φA → ∃! f : A ⟶ B, EtaleSiteHom.φ f = ψ) := by
  have disc_eq : ∀ (b : Scheme.{u}ᵒᵖ) {x y : (ofAlgSpace V).toSchPseudofunctor.obj ⟨b⟩}
      (p q : x ⟶ y), p = q := fun b {x y} p q =>
    Subsingleton.elim (α := x.down ⟶ y.down) p q
  refine ⟨?_, ?_⟩
  · intro U
    let φ : U.V ⟶ V := ObjectProperty.homMk (homOfStrongTrans U.v)
    let v' : (ofAlgSpace U.V).toSchPseudofunctor.StrongTrans
        (ofAlgSpace V).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom φ.hom
    let η := mapNatTransHomOfStrongTransIso U.v
    let ηb (b : Scheme.{u}ᵒᵖ) : (v'.app ⟨b⟩).toFunctor ≅ (U.v.app ⟨b⟩).toFunctor :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η (⟨b⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))
    have hφ : IsEtaleSpaceHom φ := by
      rw [isEtaleSpaceHom_iff]
      refine ⟨U.isEtale.1, U.isEtale.2.1, fun T t => ?_⟩
      obtain ⟨R, hR⟩ := U.isEtale.2.2 T t
      let fwd (b : Scheme.{u}ᵒᵖ) :
          CategoricalPullback (U.v.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
            CategoricalPullback (v'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        { obj := fun x => ⟨x.fst, x.snd, (ηb b).app x.fst ≪≫ x.iso⟩
          map := fun k => ⟨k.fst, k.snd, disc_eq b _ _⟩
          map_id := fun _ => CategoricalPullback.hom_ext rfl rfl
          map_comp := fun _ _ => CategoricalPullback.hom_ext rfl rfl }
      let bwd (b : Scheme.{u}ᵒᵖ) :
          CategoricalPullback (v'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
            CategoricalPullback (U.v.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        { obj := fun x => ⟨x.fst, x.snd, ((ηb b).app x.fst).symm ≪≫ x.iso⟩
          map := fun k => ⟨k.fst, k.snd, disc_eq b _ _⟩
          map_id := fun _ => CategoricalPullback.hom_ext rfl rfl
          map_comp := fun _ _ => CategoricalPullback.hom_ext rfl rfl }
      have hEq (b : Scheme.{u}ᵒᵖ) : (fwd b).IsEquivalence :=
        Functor.IsEquivalence.mk' (bwd b)
          (NatIso.ofComponents
            (fun x => CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) (disc_eq b _ _))
            (fun _ => CategoricalPullback.hom_ext (by simp [fwd, bwd]) (by simp [fwd, bwd])))
          (NatIso.ofComponents
            (fun x => CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) (disc_eq b _ _))
            (fun _ => CategoricalPullback.hom_ext (by simp [fwd, bwd]) (by simp [fwd, bwd])))
      let R' : SpaceRep v' t :=
        { space := R.space
          isAlgebraicSpace := R.isAlgebraicSpace
          equiv := fun b => R.equiv b ⋙ fwd b
          isEquivalence := fun b =>
            @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) (hEq b)
          naturality := fun {b b'} u =>
            (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) (fwd b') ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b)
              (show TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U.v t u ⋙ fwd b' ≅
                  fwd b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v' t u from
                NatIso.ofComponents
                  (fun _ => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (disc_eq b' _ _))
                  (fun _ => CategoricalPullback.hom_ext
                    ((Category.comp_id _).trans (Category.id_comp _).symm)
                    ((Category.comp_id _).trans (Category.id_comp _).symm))) ≪≫
            (Functor.associator _ _ _).symm }
      exact ⟨R', hR⟩
    let U' : AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor := ⟨U.V, v', (isEtaleSpaceHom_iff φ).1 hφ⟩
    let eHom : U ⟶ U' := EtaleSiteHom.ofComponents (𝟙 U.V)
      (fun T x => ((ηb T).app (ULift.up (Discrete.mk x))).symm)
      (fun {_ T'} _ _ => disc_eq T' _ _)
    let eInv : U' ⟶ U := EtaleSiteHom.ofComponents (𝟙 U.V)
      (fun T x => (ηb T).app (ULift.up (Discrete.mk x)))
      (fun {_ T'} _ _ => disc_eq T' _ _)
    refine ⟨φ, hφ, ⟨eHom, eInv, ?_, ?_⟩, rfl⟩
    · exact EtaleSiteHom.ext_α (Category.comp_id _) (fun T x => heq_of_eq (disc_eq T _ _))
    · exact EtaleSiteHom.ext_α (Category.comp_id _) (fun T x => heq_of_eq (disc_eq T _ _))
  · intro A B φA φB hA hB
    have mapNatTrans_homOfStrongTrans : ∀ {X Y : AlgSpace.{u}} (g : X ⟶ Y),
        homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom g.hom) = g.hom := by
      intro X Y g
      ext c x
      rfl
    refine ⟨fun f => ?_, fun ψ hψ => ?_⟩
    · apply AlgSpace.toPresheaf.map_injective
      have h1 := homOfStrongTrans_functorial.2.2 f.iso
      have h2 := h1.trans (homOfStrongTrans_functorial.2.1
        (HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ f).hom) B.v)
      rw [hA, hB, mapNatTrans_homOfStrongTrans, mapNatTrans_homOfStrongTrans,
        mapNatTrans_homOfStrongTrans] at h2
      exact h2.symm
    · let f : A ⟶ B := EtaleSiteHom.ofComponents ψ
        (fun T x =>
          { hom := homOfEq V.obj (T := T.unop) (by
              rw [hA, hB]
              exact congrArg (fun (g : A.V ⟶ V) => g.hom.app T x) hψ.symm)
            inv := homOfEq V.obj (T := T.unop) (by
              rw [hA, hB]
              exact congrArg (fun (g : A.V ⟶ V) => g.hom.app T x) hψ)
            hom_inv_id := disc_eq T _ _
            inv_hom_id := disc_eq T _ _ })
        (fun {_ T'} _ _ => disc_eq T' _ _)
      refine ⟨f, rfl, fun g hg => ?_⟩
      cases g with | mk φg isog =>
      dsimp only at hg
      subst hg
      exact EtaleSiteHom.ext_α rfl (fun T x => heq_of_eq (disc_eq T _ _))

end HodgeAtoms.Stack
