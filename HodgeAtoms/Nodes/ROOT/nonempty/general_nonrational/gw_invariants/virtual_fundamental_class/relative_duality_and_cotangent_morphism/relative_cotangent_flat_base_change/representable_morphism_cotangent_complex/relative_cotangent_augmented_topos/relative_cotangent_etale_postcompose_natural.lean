module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.«relative_cotangent_augmented_topos.relativeCechEtaleLiftPostcompose»
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.postcomposition_map_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "Lift" => relativeCechEtaleLift hS f hf a
local notation "P" => relativeCechEtalePullbackRepresentable hS f hf a

/-- Postcomposition on relative Čech étale lifts is natural in the total-site object and
respects identities and composition in `X_et`. -/
@[blueprint "relative_cotangent_etale_postcompose_natural"]
theorem relativeCechEtaleLiftPostcompose_natural (hX : IsDeligneMumford X) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    (∀ {V W : Etale} (k : V ⟶ W) {U₁ U₂ : SimplicialSpaceEtaleSite D}
      (r : U₁ ⟶ U₂) (p : Lift U₂ V),
      (P W).map r.op (relativeCechEtaleLiftPostcompose hS f hf a hX k p) =
        relativeCechEtaleLiftPostcompose hS f hf a hX k ((P V).map r.op p)) ∧
    (∀ (V : Etale) (U : SimplicialSpaceEtaleSite D) (p : Lift U V),
      relativeCechEtaleLiftPostcompose hS f hf a hX (𝟙 V) p = p) ∧
    (∀ {V W Z : Etale} (k₁ : V ⟶ W) (k₂ : W ⟶ Z) (U : SimplicialSpaceEtaleSite D) (p : Lift U V),
      relativeCechEtaleLiftPostcompose hS f hf a hX (k₁ ≫ k₂) p =
        relativeCechEtaleLiftPostcompose hS f hf a hX k₂
          (relativeCechEtaleLiftPostcompose hS f hf a hX k₁ p)) := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · intro V W k U₁ U₂ r p
    have hpost_app : ∀ {U : SimplicialSpaceEtaleSite D} (q : Lift U V)
        (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : U.obj.left.obj.obj T.as),
        ((relativeCechEtaleLiftPostcompose hS f hf a hX k q).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
          (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
            (k.α T.as (q.liftedMap.hom.app T.as x)).hom := by
      intro U q T x
      rfl
    have hres_app : ∀ {V' : Etale}
        (e : relativeCechEtaleObjectAugmentation hS f hf a U₁ ≅
          HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom ≫
            relativeCechEtaleObjectAugmentation hS f hf a U₂)
        (q : Lift U₂ V')
        (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : U₁.obj.left.obj.obj T.as),
        ((relativeCechEtaleLift.restrict hS f hf a r (V := V') e q).comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
          (e.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
            (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.hom.left.hom.app T.as x⟩⟩ := by
      intro V' e q T x
      dsimp only [relativeCechEtaleLift.restrict, relativeCechEtaleLiftRestrict, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app]
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
      rfl
    have hgen : ∀ (e : relativeCechEtaleObjectAugmentation hS f hf a U₁ ≅
        HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom ≫
          relativeCechEtaleObjectAugmentation hS f hf a U₂),
        relativeCechEtaleLift.restrict hS f hf a r (V := W) e
            (relativeCechEtaleLiftPostcompose hS f hf a hX k p) =
          relativeCechEtaleLiftPostcompose hS f hf a hX k
            (relativeCechEtaleLift.restrict hS f hf a r (V := V) e p) := by
      intro e
      refine relativeCechEtaleLift.ext
        (Category.assoc r.hom.left p.liftedMap k.φ).symm (heq_of_eq ?_)
      apply Iso.ext
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro T
      apply Cat.Hom₂.ext
      ext x
      cases x with | up x =>
      cases x with | mk x =>
      rw [hres_app e (relativeCechEtaleLiftPostcompose hS f hf a hX k p) T x,
        hpost_app p T (r.hom.left.hom.app T.as x),
        hpost_app (relativeCechEtaleLift.restrict hS f hf a r (V := V) e p) T x,
        hres_app e p T x]
      exact (Category.assoc _ _ _).symm
    exact hgen (relativeCechEtaleAugmentationNaturality hS f hf a r)
  · intro V U p
    let g := relativeCechSourceAugmentation hS f hf a U.obj.right
    let hD := algebraicSpace_isDeligneMumford (D.obj U.obj.right)
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj U.obj.right)).toSchPseudofunctor :=
      ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom,
        (isEtaleSpaceHom_iff _).1 U.property⟩
    have hid := (sectionPairPostcomposition_laws g hX hD).1 V
    have happ := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hid) (op U₀)) ⟨p.liftedMap, p.comparison.symm⟩
    have hflip : ∀ {q₁ q₂ : (sectionPairPresheaf g V hX hD).obj (op U₀)},
        q₁ = q₂ → (relativeCechEtaleLift.mk q₁.1 q₁.2.symm : Lift U V) =
          relativeCechEtaleLift.mk q₂.1 q₂.2.symm :=
      fun h => by subst h; rfl
    exact (hflip happ).trans (by cases p; rfl)
  · intro V W Z k₁ k₂ U p
    let g := relativeCechSourceAugmentation hS f hf a U.obj.right
    let hD := algebraicSpace_isDeligneMumford (D.obj U.obj.right)
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj U.obj.right)).toSchPseudofunctor :=
      ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom,
        (isEtaleSpaceHom_iff _).1 U.property⟩
    have hcomp := (sectionPairPostcomposition_laws g hX hD).2 k₁ k₂
    have happ := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hcomp) (op U₀)) ⟨p.liftedMap, p.comparison.symm⟩
    have hflip : ∀ {q₁ q₂ : (sectionPairPresheaf g Z hX hD).obj (op U₀)},
        q₁ = q₂ → (relativeCechEtaleLift.mk q₁.1 q₁.2.symm : Lift U Z) =
          relativeCechEtaleLift.mk q₂.1 q₂.2.symm :=
      fun h => by subst h; rfl
    have hss : ∀ (q : (sectionPairPresheaf g W hX hD).obj (op U₀)),
        (⟨q.1, q.2.symm.symm⟩ : (sectionPairPresheaf g W hX hD).obj (op U₀)) = q :=
      fun ⟨_, ⟨_, _, _, _⟩⟩ => rfl
    have hcomp' := happ.trans (congrArg ((sectionPairPostcomposition g k₂ hX hD).hom.app (op U₀))
      (hss ((sectionPairPostcomposition g k₁ hX hD).hom.app (op U₀) ⟨p.liftedMap, p.comparison.symm⟩)).symm)
    exact hflip hcomp'

end HodgeAtoms.Stack
