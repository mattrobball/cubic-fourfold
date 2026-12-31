module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
public import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transporting a 2-Cartesian square along the equivalence between two normalization
sources: if `ν'` is a normalization of `W` whose source maps to the whole source of `ν̄`
with a 2-Cartesian square over `ν̄` and `r`, and `Φ : S ⟶ S'` is the comparison equivalence
from another normalization `ν` of `W` (with inverse `Ψ` and compatibility over `W`), then
`Φ` followed by the map to the whole source of `ν̄` exhibits `S` as the fibre product
`S̄ ×_{W̄} W`. -/
@[blueprint "localization_normalization_transport_cartesian"]
theorem localizationNormalizationTransportCartesian
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (ν : normalizationDatum (Z₀.openComplement X).1 W)
    (Wbar : IntegralClosedSubstack X)
    (νbar : normalizationDatum X Wbar)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (ν' : normalizationDatum (Z₀.openComplement X).1 W)
    (π : StackOver.Hom ν'.source (νbar.sourceWhole.W.toStackOver νbar.source))
    (hcart' : Nonempty (TwoCartesianSquareAt νbar.nu.left r.left
      (π.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left) ν'.nu.left))
    (Φ : StackOver.Hom ν.source ν'.source)
    (Ψ : StackOver.Hom ν'.source ν.source)
    (hΦΨ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp Ψ.left) (Pseudofunctor.StrongTrans.id _)))
    (hΨΦ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.left.vcomp Φ.left) (Pseudofunctor.StrongTrans.id _)))
    (hΦν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp ν'.nu.left) ν.nu.left)) :
    ∃ i : StackOver.Hom ν.source (νbar.sourceWhole.W.toStackOver νbar.source),
      i.left = Φ.left.vcomp π.left ∧
      Nonempty (TwoCartesianSquareAt νbar.nu.left r.left
        (i.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left) ν.nu.left) := by
  classical
  obtain ⟨ΓΦν⟩ := hΦν
  obtain ⟨ΓΦΨ⟩ := hΦΨ
  obtain ⟨ΓΨΦ⟩ := hΨΦ
  -- The apex square: `Φ` is a fibrewise equivalence over `W`.
  have hapex : IsTwoCartesian Φ.left ν.nu.left ν'.nu.left
      (CategoryTheory.CategoryStruct.id W.W.toStack) := by
    let cellΦν : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (Φ.left.vcomp ν'.nu.left) ν.nu.left :=
      Pseudofunctor.StrongTrans.isoMk
        (fun a => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => @asIso _ _ _ _ ((ΓΦν.app a).toNatTrans.app x)
            ((W.W.toStack.isGroupoid a.as.unop).all_isIso _))
          (fun {x y} φ => (ΓΦν.app a).toNatTrans.naturality φ)))
        (fun {a b} f => ΓΦν.naturality f)
    let cell : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (Φ.left.vcomp ν'.nu.left)
        (ν.nu.left.vcomp (CategoryTheory.CategoryStruct.id W.W.toStack)) :=
      cellΦν ≪≫ @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (CategoryTheory.Category.comp_id ν.nu.left).symm
    let isoΦΨ : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (Φ.left.vcomp Ψ.left)
        (Pseudofunctor.StrongTrans.id ν.source.X.toSchPseudofunctor) :=
      Pseudofunctor.StrongTrans.isoMk
        (fun a => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => @asIso _ _ _ _ ((ΓΦΨ.app a).toNatTrans.app x)
            ((ν.source.X.isGroupoid a.as.unop).all_isIso _))
          (fun {x y} φ => (ΓΦΨ.app a).toNatTrans.naturality φ)))
        (fun {a b} f => ΓΦΨ.naturality f)
    let isoΨΦ : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (Ψ.left.vcomp Φ.left)
        (Pseudofunctor.StrongTrans.id ν'.source.X.toSchPseudofunctor) :=
      Pseudofunctor.StrongTrans.isoMk
        (fun a => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => @asIso _ _ _ _ ((ΓΨΦ.app a).toNatTrans.app x)
            ((ν'.source.X.isGroupoid a.as.unop).all_isIso _))
          (fun {x y} φ => (ΓΨΦ.app a).toNatTrans.naturality φ)))
        (fun {a b} f => ΓΨΦ.naturality f)
    let eΦ : Bicategory.Equivalence ν.source.X.toSchPseudofunctor
        ν'.source.X.toSchPseudofunctor :=
      Bicategory.Equivalence.mkOfAdjointifyCounit (f := Φ.left) (g := Ψ.left)
        isoΦΨ.symm isoΨΦ
    have hΦb : ∀ b : Scheme.{u}ᵒᵖ, ((Φ.left.app ⟨b⟩).toFunctor).IsEquivalence := by
      intro b
      have h := (eΦ.appEquivalence ⟨b⟩).isEquivalence_functor
      rwa [Bicategory.Equivalence.appEquivalence_functor] at h
    refine ⟨{
      isGroupoidValued_source := ν'.source.X.isGroupoid
      isGroupoidValued_target := W.W.toStack.isGroupoid
      isGroupoidValued_base := W.W.toStack.isGroupoid
      apex := ν.source.X.toSchPseudofunctor
      fst := Φ.left
      snd := ν.nu.left
      comm := cell
      isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
    change (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (Φ.left.app ⟨b⟩).toFunctor
      (ν.nu.left.app ⟨b⟩).toFunctor (ν'.nu.left.app ⟨b⟩).toFunctor
      (CategoryTheory.Functor.id _)
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩))).IsEquivalence
    let E : Limits.CategoricalPullback (ν'.nu.left.app ⟨b⟩).toFunctor
          (CategoryTheory.Functor.id _) ≌
        ↥(ν'.source.X.toSchPseudofunctor.obj ⟨b⟩) :=
      CategoryTheory.Equivalence.mk
        (Limits.CategoricalPullback.π₁ (ν'.nu.left.app ⟨b⟩).toFunctor
          (CategoryTheory.Functor.id _))
        ({ obj t := ⟨t, (ν'.nu.left.app ⟨b⟩).toFunctor.obj t, Iso.refl _⟩
           map f := ⟨f, (ν'.nu.left.app ⟨b⟩).toFunctor.map f, by simp⟩
           map_id t := Limits.CategoricalPullback.hom_ext rfl
             ((ν'.nu.left.app ⟨b⟩).toFunctor.map_id t)
           map_comp f g := Limits.CategoricalPullback.hom_ext rfl
             ((ν'.nu.left.app ⟨b⟩).toFunctor.map_comp f g) } :
          (↥(ν'.source.X.toSchPseudofunctor.obj ⟨b⟩) ⥤
            Limits.CategoricalPullback (ν'.nu.left.app ⟨b⟩).toFunctor
              (CategoryTheory.Functor.id _)))
        (NatIso.ofComponents
          (fun x => Limits.CategoricalPullback.mkIso (Iso.refl _) x.iso.symm
            (by
              change (ν'.nu.left.app ⟨b⟩).toFunctor.map (𝟙 x.fst) ≫ 𝟙 _ =
                x.iso.hom ≫ x.iso.inv
              simp))
          (by
            intro x y f
            apply Limits.CategoricalPullback.hom_ext
            · change f.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.fst
              simp
            · simp only [CategoryTheory.Functor.id_map]
              exact f.w'))
        (NatIso.ofComponents (fun t => Iso.refl _) (by
          intro X Y f
          change f ≫ 𝟙 _ = 𝟙 _ ≫ f
          simp))
    haveI : (Limits.CategoricalPullback.π₁ (ν'.nu.left.app ⟨b⟩).toFunctor
        (CategoryTheory.Functor.id _)).IsEquivalence :=
      E.isEquivalence_functor
    haveI : ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (Φ.left.app ⟨b⟩).toFunctor
        (ν.nu.left.app ⟨b⟩).toFunctor (ν'.nu.left.app ⟨b⟩).toFunctor
        (CategoryTheory.Functor.id _)
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩))) ⋙
        Limits.CategoricalPullback.π₁ (ν'.nu.left.app ⟨b⟩).toFunctor
          (CategoryTheory.Functor.id _)).IsEquivalence := by
      have hcomp : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
          (Φ.left.app ⟨b⟩).toFunctor (ν.nu.left.app ⟨b⟩).toFunctor
          (ν'.nu.left.app ⟨b⟩).toFunctor
          (CategoryTheory.Functor.id _)
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩))) ⋙
          Limits.CategoricalPullback.π₁ (ν'.nu.left.app ⟨b⟩).toFunctor
            (CategoryTheory.Functor.id _) =
          (Φ.left.app ⟨b⟩).toFunctor := rfl
      rw [hcomp]
      exact hΦb b
    exact Functor.isEquivalence_of_comp_right _
      (Limits.CategoricalPullback.π₁ (ν'.nu.left.app ⟨b⟩).toFunctor
        (CategoryTheory.Functor.id _))
  have hcartT : IsTwoCartesian
      (π.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left)
      ν'.nu.left νbar.nu.left r.left :=
    ⟨hcart'.some.square, hcart'.some.apex_eq, hcart'.some.fst_heq,
      hcart'.some.snd_heq⟩
  have hpaste := isTwoCartesian_paste_left hcartT hapex
    (top' := Φ.left.vcomp
      (π.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left))
    rfl
    (bottom' := r.left)
    (CategoryTheory.Category.id_comp r.left).symm
  obtain ⟨sq, h1, h2, h3⟩ := hpaste
  refine ⟨StackOver.Hom.mk' (Φ.left.vcomp π.left) (fun T x =>
      (π.str_app T _).trans (Φ.str_app T x)), rfl,
    ⟨TwoCartesianSquareAt.mk sq h1 ?_ h3⟩⟩
  have hcomp : (StackOver.Hom.mk' (Φ.left.vcomp π.left) (fun T x =>
        (π.str_app T _).trans (Φ.str_app T x))).left.vcomp
        (νbar.sourceWhole.W.inclusionOver νbar.source).left =
      Φ.left.vcomp
        (π.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left) := by
    show Pseudofunctor.StrongTrans.vcomp (Φ.left.vcomp π.left)
        (νbar.sourceWhole.W.inclusionOver νbar.source).left = _
    exact @CategoryTheory.Category.assoc _ HodgeAtoms.Stack.stackInGroupoidsCategory
      _ _ _ _ Φ.left π.left _
  rw [hcomp]
  exact h2

end HodgeAtoms.Stack
