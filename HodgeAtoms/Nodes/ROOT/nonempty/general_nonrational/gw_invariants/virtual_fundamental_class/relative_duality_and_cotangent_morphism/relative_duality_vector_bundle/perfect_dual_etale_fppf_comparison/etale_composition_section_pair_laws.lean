module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_locally_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_locally_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_hom_of_locally_surjective_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open Bicategory
open scoped Bicategory

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor
local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom

variable {X Y Z : StackInGroupoids.{u}}

set_option maxHeartbeats 1200000 in
/-- Pasting a fixed section pair defines a morphism of section-pair sheaves. -/
def etaleComposeOnSectionPair
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) (U : Site(Y))
    (s : (sectionPairPresheaf f V hX hY).obj (op U)) :
    (sectionPairFunctor g hY hZ).obj U ⟶ (sectionPairFunctor (g.vcomp f) hX hZ).obj V :=
  ⟨{
    app := fun W => TypeCat.ofHom (etaleCompositeSectionPair f g hX hY hZ V U W.unop s)
    naturality := fun W W' b => by
      ext t
      exact (etaleCompositeSectionPairNaturality f g hX hY hZ V).1 U s b t
  }⟩

set_option maxHeartbeats 1200000 in
/-- The adjoint transpose of the pairing of the two section-pair sheaves. -/
def etaleCompositionOnRepresentable
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) :
    (inducedEtaleRingedToposMorphism g hY hZ).geometric.L.obj
        ((sectionPairFunctor f hX hY).obj V) ⟶
      (sectionPairFunctor (g.vcomp f) hX hZ).obj V := by
  let Q := sectionPairFunctor g hY hZ
  let P := (sectionPairFunctor f hX hY).obj V
  let T := (sectionPairFunctor (g.vcomp f) hX hZ).obj V
  let L := uliftYoneda.{u + 1}.leftKanExtension Q
  change L.obj P.obj ⟶ T
  refine ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
    (uliftYoneda.{u + 1}.leftKanExtensionUnit Q)).homEquiv P.obj T).symm ?_
  exact {
    app := fun U => TypeCat.ofHom (fun s => ULift.up (etaleComposeOnSectionPair f g hX hY hZ V U.unop s))
    naturality := fun U U' b => by
      ext s
      apply congrArg ULift.up
      apply ObjectProperty.hom_ext
      ext W t
      exact (etaleCompositeSectionPairNaturality f g hX hY hZ V).2 b s W.unop t }

set_option maxHeartbeats 1400000 in
/-- The maps defined by pasting section pairs are natural isomorphisms on charts. -/
@[blueprint "etale_composition_section_pair_laws"]
theorem etaleCompositionSectionPairLaws
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    let Lg := (inducedEtaleRingedToposMorphism g hY hZ).geometric.L
    let P := sectionPairFunctor f hX hY ⋙ Lg
    let Q := sectionPairFunctor (g.vcomp f) hX hZ
    (∀ {V V' : Site(X)} (a : V ⟶ V'),
      P.map a ≫ etaleCompositionOnRepresentable f g hX hY hZ V' =
        etaleCompositionOnRepresentable f g hX hY hZ V ≫ Q.map a) ∧
    (∀ V, IsIso (etaleCompositionOnRepresentable f g hX hY hZ V)) := by
  intro Lg P Q
  let Q₀ := sectionPairFunctor g hY hZ
  let L := uliftYoneda.{u + 1}.leftKanExtension Q₀
  let adj : L ⊣ Presheaf.restrictedULiftYoneda.{u + 1} Q₀ :=
    Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
      (uliftYoneda.{u + 1}.leftKanExtensionUnit Q₀)
  let c : ∀ V : Site(X), L.obj ((sectionPairFunctor f hX hY).obj V).obj ⟶
      (sectionPairFunctor (g.vcomp f) hX hZ).obj V :=
    fun V => etaleCompositionOnRepresentable f g hX hY hZ V
  have hτ : ∀ (V : Site(X)) (U : Site(Y)ᵒᵖ)
      (s : (sectionPairPresheaf f V hX hY).obj U),
      (adj.homEquiv _ _ (c V)).app U s =
        ULift.up (etaleComposeOnSectionPair f g hX hY hZ V U.unop s) := by
    intro V U s
    change (adj.homEquiv _ _ ((adj.homEquiv _ _).symm _)).app U s = _
    erw [Equiv.apply_symm_apply]
    rfl
  have hnat : ∀ {V V' : Site(X)} (a : V ⟶ V'),
      P.map a ≫ etaleCompositionOnRepresentable f g hX hY hZ V' =
        etaleCompositionOnRepresentable f g hX hY hZ V ≫ Q.map a := by
    intro V V' a
    have key : L.map ((sectionPairFunctor f hX hY).map a).hom ≫ c V' =
        c V ≫ (sectionPairFunctor (g.vcomp f) hX hZ).map a := by
      apply (adj.homEquiv _ _).injective
      rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
      ext U s
      change (adj.homEquiv _ _ (c V')).app U (((sectionPairFunctor f hX hY).map a).hom.app U s) =
        ((Presheaf.restrictedULiftYoneda.{u + 1} Q₀).map
          ((sectionPairFunctor (g.vcomp f) hX hZ).map a)).app U
            ((adj.homEquiv _ _ (c V)).app U s)
      refine (hτ V' U _).trans (Eq.trans ?_ (congrArg _ (hτ V U s).symm))
      refine congrArg ULift.up (?_ :
        etaleComposeOnSectionPair f g hX hY hZ V' U.unop
            (((sectionPairFunctor f hX hY).map a).hom.app U s) =
          etaleComposeOnSectionPair f g hX hY hZ V U.unop s ≫
            (sectionPairFunctor (g.vcomp f) hX hZ).map a)
      apply ObjectProperty.hom_ext
      ext W t
      exact etaleCompositeSectionPair_postcomposition f g hX hY hZ a U.unop W.unop s t
    exact key
  have hiso : ∀ V, IsIso (etaleCompositionOnRepresentable f g hX hY hZ V) := by
    intro V
    let Pv := (sectionPairFunctor f hX hY).obj V
    let T := (sectionPairFunctor (g.vcomp f) hX hZ).obj V
    let I := Σ U : Site(Y), (sectionPairPresheaf f V hX hY).obj (op U)
    let A : I → Sheaf J(Z) (Type (u + 1)) := fun i => Q₀.obj i.1
    let p : ∀ i : I, A i ⟶ T := fun i => etaleComposeOnSectionPair f g hX hY hZ V i.1 i.2
    let ι : ∀ i : I, A i ⟶ L.obj Pv.obj :=
      fun i => ((adj.unit.app Pv.obj).app (op i.1) i.2).down
    have hιc : ∀ i : I, ι i ≫ c V = p i := by
      intro i
      have h₁ := hτ V (op i.1) i.2
      rw [Adjunction.homEquiv_unit] at h₁
      exact congrArg ULift.down h₁
    have hdin : ∀ {U U₁ : Site(Y)} (e : U ⟶ U₁)
        (s₁ : (sectionPairPresheaf f V hX hY).obj (op U₁)),
        Q₀.map e ≫ ι ⟨U₁, s₁⟩ = ι ⟨U, (sectionPairPresheaf f V hX hY).map e.op s₁⟩ := by
      intro U U₁ e s₁
      exact (congrArg ULift.down
        (ConcreteCategory.congr_hom ((adj.unit.app Pv.obj).naturality e.op) s₁)).symm
    have hdin' : ∀ {U U₁ : Site(Y)} (e : U ⟶ U₁)
        (s₁ : (sectionPairPresheaf f V hX hY).obj (op U₁)) (W' : Site(Z))
        (t : (Q₀.obj U).obj.obj (op W')),
        (ι ⟨U₁, s₁⟩).hom.app (op W') ((Q₀.map e).hom.app (op W') t) =
          (ι ⟨U, (sectionPairPresheaf f V hX hY).map e.op s₁⟩).hom.app (op W') t := by
      intro U U₁ e s₁ W' t
      have hc : (Q₀.map e ≫ ι ⟨U₁, s₁⟩).hom.app (op W') =
          (ι ⟨U, (sectionPairPresheaf f V hX hY).map e.op s₁⟩).hom.app (op W') := by
        rw [hdin]
      exact ConcreteCategory.congr_hom hc t
    have hsurj : ∀ (W : Site(Z)) (τ : T.obj.obj (op W)), ∃ S ∈ J(Z) W,
        ∀ ⦃W' : Site(Z)⦄ (b : W' ⟶ W), S b →
          ∃ (i : I) (x : (A i).obj.obj (op W')),
            (p i).hom.app (op W') x = T.obj.map b.op τ := by
      intro W τ
      obtain ⟨S, hS, hl⟩ := etaleCompositeSectionPair_locallySurjective f g hX hY hZ V W τ
      refine ⟨S, hS, fun W' b hb => ?_⟩
      obtain ⟨U, s, t, ht⟩ := hl b hb
      exact ⟨⟨U, s⟩, t, ht⟩
    have hE : Presieve.IsSheaf J(Z) (L.obj Pv.obj).obj :=
      (isSheaf_iff_isSheaf_of_type _ _).1 (L.obj Pv.obj).property
    have hfib : ∀ (W : Site(Z)) (i j : I) (x : (A i).obj.obj (op W)) (y : (A j).obj.obj (op W)),
        (p i).hom.app (op W) x = (p j).hom.app (op W) y →
          (ι i).hom.app (op W) x = (ι j).hom.app (op W) y := by
      intro W i j x y hxy
      obtain ⟨S, hS, hl⟩ := etaleCompositeSectionPair_locallyInjective f g hX hY hZ V W
        i.1 j.1 i.2 j.2 x y hxy
      apply (hE S hS).isSeparatedFor.ext
      intro W' b hb
      obtain ⟨U, e₁, e₂, t, hs, ht₁, ht₂⟩ := hl b hb
      have hn : ∀ (k : I) (z : (A k).obj.obj (op W)),
          (L.obj Pv.obj).obj.map b.op ((ι k).hom.app (op W) z) =
            (ι k).hom.app (op W') ((A k).obj.map b.op z) :=
        fun k z => (ConcreteCategory.congr_hom ((ι k).hom.naturality b.op) z).symm
      rw [hn i x, hn j y]
      refine (congrArg ((ι i).hom.app (op W')) ht₁.symm).trans ?_
      refine Eq.trans ?_ (congrArg ((ι j).hom.app (op W')) ht₂)
      refine (hdin' e₁ i.2 W' t).trans (Eq.trans ?_ (hdin' e₂ j.2 W' t).symm)
      rw [hs]
    obtain ⟨h, hh, -⟩ := HodgeAtoms.existsUnique_sheafHom_of_locallySurjective_family
      p ι hsurj hfib
    obtain ⟨k, -, hk⟩ := HodgeAtoms.existsUnique_sheafHom_of_locallySurjective_family
      p p hsurj (fun _ _ _ _ _ hxy => hxy)
    have h₂ : h ≫ c V = 𝟙 T := by
      have e₁ := hk (h ≫ c V) (fun i => by rw [← Category.assoc, hh, hιc])
      have e₂ := hk (𝟙 T) (fun i => Category.comp_id _)
      exact e₁.trans e₂.symm
    have h₁ : c V ≫ h = 𝟙 (L.obj Pv.obj) := by
      apply (adj.homEquiv _ _).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      ext U s
      refine congrArg ULift.up (?_ :
        ι ⟨U.unop, s⟩ ≫ c V ≫ h = ι ⟨U.unop, s⟩ ≫ 𝟙 _)
      rw [← Category.assoc, hιc, hh, Category.comp_id]
    exact ⟨⟨h, h₁, h₂⟩⟩
  exact ⟨hnat, hiso⟩

end HodgeAtoms.Stack
