module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.isom_to_base_qc
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.separated_hom_of_presheaf_is_separated
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupSpaces.Separation

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- Separated inertia makes the projection of an affine self-relation separated. -/
@[blueprint "finite_inertia_slice_relation_separated"]
theorem finiteInertia_sliceRelationSeparated (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsSeparated R.isomToBase)
    (U : Scheme.{u}) (hU : IsAffine U)
    (a : StackInGroupoids.Hom (schemeStack U) X) (R : SpaceRep a a) :
    IsSeparatedHom R.toBase := by
  classical
  let P := MorphismProperty.presheaf @IsClosedImmersion.{u}
  have hcmp : P (spaceRepComparison R R R) := by
    letI : IsAffine U := hU
    letI : U.IsSeparated := inferInstance
    refine MorphismProperty.relative.of_exists fun V z => ?_
    let f : V ⟶ U := yoneda.preimage (z ≫ pullback.fst R.toBase R.toBase ≫ R.toSource)
    let g : V ⟶ U := yoneda.preimage (z ≫ pullback.snd R.toBase R.toBase ≫ R.toSource)
    let E := equalizer f g
    let e : E ⟶ V := equalizer.ι f g
    have he : IsClosedImmersion e := inferInstance
    have hsrc : (yoneda.map e ≫ z ≫ pullback.fst R.toBase R.toBase ≫ R.toSource) =
        (yoneda.map e ≫ z ≫ pullback.snd R.toBase R.toBase ≫ R.toSource) := by
      have hf : yoneda.map f = z ≫ pullback.fst R.toBase R.toBase ≫ R.toSource :=
        yoneda.map_preimage _
      have hg : yoneda.map g = z ≫ pullback.snd R.toBase R.toBase ≫ R.toSource :=
        yoneda.map_preimage _
      simp only [Category.assoc, ← hf, ← hg, ← yoneda.map_comp]
      exact congrArg yoneda.map (equalizer.condition f g)
    have hz : ((pullback.fst R.toBase R.toBase ≫ R.toSource).app (op E)
        (yonedaEquiv (yoneda.map e ≫ z))) =
        ((pullback.snd R.toBase R.toBase ≫ R.toSource).app (op E)
        (yonedaEquiv (yoneda.map e ≫ z))) := by
      have hh := congrArg yonedaEquiv hsrc
      simpa only [Category.assoc, yonedaEquiv_comp, NatTrans.comp_app, CategoryTheory.comp_apply] using hh
    obtain ⟨x, hx⟩ := (spaceRepComparison_range R R R E _).2 hz
    let l : yoneda.obj E ⟶ pullback R.isomToBase R.toBase := yonedaEquiv.symm x
    have hl : l ≫ spaceRepComparison R R R = yoneda.map e ≫ z := by
      apply yonedaEquiv.injective
      simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply, l] using hx
    have hpb : IsPullback l (yoneda.map e) (spaceRepComparison R R R) z := by
      letI : Mono (spaceRepComparison R R R) := spaceRepComparison_mono R R R
      letI : Mono e := inferInstance
      letI : Mono (yoneda.map e) := inferInstance
      apply IsPullback.of_forall_isPullback_app
      intro W
      rw [Types.isPullback_iff]
      refine ⟨NatTrans.congr_app hl W, ?_, ?_⟩
      · intro p q hpq
        exact (mono_iff_injective ((yoneda.map e).app W)).1 inferInstance hpq.2
      · intro x y hxy
        have hrange := (spaceRepComparison_range R R R W.unop (z.app W y)).1 ⟨x, hxy⟩
        have hf : yoneda.map f = z ≫ pullback.fst R.toBase R.toBase ≫ R.toSource :=
          yoneda.map_preimage _
        have hg : yoneda.map g = z ≫ pullback.snd R.toBase R.toBase ≫ R.toSource :=
          yoneda.map_preimage _
        have hfpt := ConcreteCategory.congr_hom (NatTrans.congr_app hf W) y
        have hgpt := ConcreteCategory.congr_hom (NatTrans.congr_app hg W) y
        simp only [NatTrans.comp_app, CategoryTheory.comp_apply] at hfpt hgpt hrange
        have hfg : y ≫ f = y ≫ g := by
          change y ≫ f = _ at hfpt
          change y ≫ g = _ at hgpt
          exact hfpt.trans (hrange.trans hgpt.symm)
        let v : W.unop ⟶ E := equalizer.lift y hfg
        refine ⟨v, ?_, ?_⟩
        · apply (mono_iff_injective ((spaceRepComparison R R R).app W)).1 inferInstance
          have hp := ConcreteCategory.congr_hom (NatTrans.congr_app hl W) v
          simp only [NatTrans.comp_app, CategoryTheory.comp_apply] at hp
          change (spaceRepComparison R R R).app W (l.app W v) = z.app W (v ≫ e) at hp
          rw [show v ≫ e = y from equalizer.lift_ι y hfg] at hp
          exact hp.trans hxy.symm
        · change v ≫ e = y
          exact equalizer.lift_ι y hfg
    exact ⟨E, l, e, hpb, he⟩
  obtain ⟨s, hs, hsd⟩ : ∃ s : R.space ⟶ pullback R.isomToBase R.toBase,
      s ≫ pullback.snd R.isomToBase R.toBase = 𝟙 R.space ∧
      s ≫ spaceRepComparison R R R = pullback.diagonal R.toBase := by
    let m := spaceRepComparison R R R
    let d := pullback.diagonal R.toBase
    have hm : Mono m := spaceRepComparison_mono R R R
    have hinj (V : Scheme.{u}ᵒᵖ) : Function.Injective (m.app V) :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app m).1 hm V)
    have hex (V : Scheme.{u}ᵒᵖ) (x : R.space.obj V) :
        ∃ y, m.app V y = d.app V x := by
      apply (spaceRepComparison_range R R R V.unop (d.app V x)).2
      have hf := congrArg (fun k => k.app V x) (pullback.diagonal_fst R.toBase)
      have hg := congrArg (fun k => k.app V x) (pullback.diagonal_snd R.toBase)
      change R.toSource.app V ((pullback.fst R.toBase R.toBase).app V (d.app V x)) =
        R.toSource.app V ((pullback.snd R.toBase R.toBase).app V (d.app V x))
      change (pullback.fst R.toBase R.toBase).app V (d.app V x) = x at hf
      change (pullback.snd R.toBase R.toBase).app V (d.app V x) = x at hg
      rw [hf, hg]
    let s : R.space ⟶ pullback R.isomToBase R.toBase :=
      { app := fun V => ↾fun x => Classical.choose (hex V x)
        naturality := by
          intro V W f
          apply ConcreteCategory.hom_ext
          intro x
          apply hinj W
          change m.app W (Classical.choose (hex W (R.space.map f x))) =
            m.app W ((pullback R.isomToBase R.toBase).map f (Classical.choose (hex V x)))
          rw [Classical.choose_spec (hex W (R.space.map f x)), m.naturality_apply,
            Classical.choose_spec (hex V x), ← d.naturality_apply] }
    have hsd : s ≫ m = d := by
      apply NatTrans.ext
      funext V
      apply ConcreteCategory.hom_ext
      intro x
      exact Classical.choose_spec (hex V x)
    refine ⟨s, ?_, hsd⟩
    calc
      s ≫ pullback.snd R.isomToBase R.toBase =
          s ≫ m ≫ pullback.snd R.toBase R.toBase := by rw [spaceRepComparison_snd]
      _ = 𝟙 R.space := by rw [← Category.assoc, hsd]; exact pullback.diagonal_snd _
  have hsep : P.diagonal R.isomToBase := by
    exact (isSeparatedHom_iff R.isomToBase).mp
      (isSeparatedHom_of_presheaf_isSeparated R.isomToBase (hI U a R))
  have hsep' : P.diagonal (pullback.snd R.isomToBase R.toBase) := by
    letI : P.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange _
    letI : P.RespectsIso := MorphismProperty.relative_respectsIso _
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback R.isomToBase R.toBase) hsep
  have hsclosed : P s := by
    letI : P.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange _
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (Stacks.CategoryTheory.Limits.isPullback_section_diagonal _ s hs) hsep'
  apply (isSeparatedHom_iff R.toBase).2
  rw [← hsd]
  letI : MorphismProperty.IsStableUnderComposition (@IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  letI : P.IsStableUnderComposition := MorphismProperty.relative_isStableUnderComposition _
  exact MorphismProperty.IsStableUnderComposition.comp_mem _ _ hsclosed hcmp

end HodgeAtoms.Stack
