module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api

/-!
# The cotangent maps of a square of embedding charts

For a square of embedding charts the cotangent map of the lower chart, pulled back to the upper chart,
followed by the cotangent map of the square of immersions, is the pullback of the cotangent map of the
square of stacks followed by the cotangent map of the upper chart.
-/

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Bicategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Moving two of the sides of a square of isomorphisms. -/
private theorem iso_square_move {C : Type*} [Category* C] {a b c d : C} (P : a ≅ b) (Q : a ≅ c) (R : c ≅ d)
    (S : b ≅ d) (h : P = Q ≪≫ R ≪≫ S.symm) : S ≪≫ R.symm = P.symm ≪≫ Q := by
  subst h
  ext
  simp

/-- The two ways around a square of charts agree, solved for the cells of the sources and the targets. -/
private theorem chart_cells {𝓑 : Type*} [Bicategory 𝓑] {u' p' x' b' u p x b : 𝓑}
    {emb' : u' ⟶ p'} {tgt' : p' ⟶ b'} {src' : u' ⟶ x'} {q' : x' ⟶ b'} {g : x' ⟶ x} {i : b' ⟶ b} {q : x ⟶ b}
    {emb : u ⟶ p} {tgt : p ⟶ b} {src : u ⟶ x} {h : u' ⟶ u} {r : p' ⟶ p}
    (ov' : emb' ≫ tgt' ≅ src' ≫ q') (ov : emb ≫ tgt ≅ src ≫ q) (e : g ≫ q ≅ q' ≫ i)
    (c₁ : src' ≫ g ≅ h ≫ src) (c₂ : tgt' ≫ i ≅ r ≫ tgt) (w : emb' ≫ r ≅ h ≫ emb)
    (pasting : whiskerRightIso ov' i ≪≫ α_ src' q' i ≪≫ whiskerLeftIso src' e.symm ≪≫ (α_ src' g q).symm =
      α_ emb' tgt' i ≪≫ whiskerLeftIso emb' c₂ ≪≫ (α_ emb' r tgt).symm ≪≫ whiskerRightIso w tgt ≪≫
        α_ h emb tgt ≪≫ whiskerLeftIso h ov ≪≫ (α_ h src q).symm ≪≫ whiskerRightIso c₁.symm q) :
    whiskerRightIso c₁ q ≪≫ (α_ h src q ≪≫ whiskerLeftIso h ov.symm ≪≫ (α_ h emb tgt).symm ≪≫
        whiskerRightIso w.symm tgt ≪≫ α_ emb' r tgt) =
      (α_ src' g q ≪≫ whiskerLeftIso src' e ≪≫ (α_ src' q' i).symm ≪≫ whiskerRightIso ov'.symm i ≪≫
        α_ emb' tgt' i) ≪≫ whiskerLeftIso emb' c₂ := by
  have key := iso_square_move
    (whiskerRightIso ov' i ≪≫ α_ src' q' i ≪≫ whiskerLeftIso src' e.symm ≪≫ (α_ src' g q).symm)
    (α_ emb' tgt' i ≪≫ whiskerLeftIso emb' c₂)
    ((α_ emb' r tgt).symm ≪≫ whiskerRightIso w tgt ≪≫ α_ h emb tgt ≪≫ whiskerLeftIso h ov ≪≫ (α_ h src q).symm)
    (whiskerRightIso c₁ q) (pasting.trans (by ext; simp))
  have key' := congrArg Iso.hom key
  ext
  simpa using key'

variable {X X' S S' : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S} {p' : StackInGroupoids.Hom X' S'}
  {g : StackInGroupoids.Hom X' X} {i : StackInGroupoids.Hom S' S}

/-- Composition with the identification of two equal maps. -/
private theorem whisker_eqToIso_trans {𝓑 : Type*} [Bicategory 𝓑] {u p b : 𝓑} {a a' : u ⟶ p} (h : a = a')
    (t : p ⟶ b) {c : u ⟶ b} (o : a' ≫ t ≅ c) (o' : a ≫ t ≅ c) (ho : HEq o o') :
    whiskerRightIso (eqToIso h) t ≪≫ o = o' := by
  subst h
  obtain rfl := eq_of_heq ho
  ext
  simp

/-- The cells of a square of embedding charts, solved for the cells of the sources and the targets. -/
private theorem EmbeddingChartMorphism.cells
    {e : (show X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor from g) ≫ (show _ ⟶ S.toSchPseudofunctor from p) ≅
      (show X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor from p') ≫ (show _ ⟶ S.toSchPseudofunctor from i)}
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism e W W') :
    let src' : (schemeStack W'.U).toSchPseudofunctor ⟶ X'.toSchPseudofunctor := W'.toSource
    let tgt' : (schemeStack W'.P).toSchPseudofunctor ⟶ S'.toSchPseudofunctor := W'.toTarget
    let emb' : (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W'.P).toSchPseudofunctor := schemeStackMap W'.i
    let emb : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor := schemeStackMap W.i
    let arr' : (schemeStack W'.P).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor := schemeStackMap sq.r
    let arr : (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor := schemeStackMap sq.h
    let src : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
    let tgt : (schemeStack W.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := W.toTarget
    let g₀ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
    let p₀ : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor := p
    let p₀' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := p'
    let i₀ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor := i
    let ov' : emb' ≫ tgt' ≅ src' ≫ p₀' := W'.overTarget
    let ov : emb ≫ tgt ≅ src ≫ p₀ := W.overTarget
    ∀ γ : arr ≫ emb ≅ emb' ≫ arr',
      whiskerRightIso sq.c₁ p₀ ≪≫ (α_ arr src p₀ ≪≫ whiskerLeftIso arr ov.symm ≪≫ (α_ arr emb tgt).symm ≪≫
          whiskerRightIso γ tgt ≪≫ α_ emb' arr' tgt) =
        (α_ src' g₀ p₀ ≪≫ whiskerLeftIso src' e ≪≫ (α_ src' p₀' i₀).symm ≪≫ whiskerRightIso ov'.symm i₀ ≪≫
          α_ emb' tgt' i₀) ≪≫ whiskerLeftIso emb' sq.c₂ := by
  intro src' tgt' emb' emb arr' arr src tgt g₀ p₀ p₀' i₀ ov' ov γ
  have h₀ := (chartPastingIsoA_def e W W').symm.trans (sq.pasting.trans
    (chartPastingIsoComm_def W W' sq.h sq.r sq.comm sq.c₁ sq.c₂))
  have h₁ : whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def W'.i)) tgt' ≪≫ W'.overTarget = ov' :=
    whisker_eqToIso_trans _ _ _ _ HEq.rfl
  have h₂ : whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def W.i)) tgt ≪≫ W.overTarget = ov :=
    whisker_eqToIso_trans _ _ _ _ HEq.rfl
  dsimp only at h₀
  rw [h₁, h₂] at h₀
  have h₃ := chart_cells ov' ov e sq.c₁ sq.c₂ _ h₀
  rwa [iso_to_schemeStack_eq (Iso.symm _) γ] at h₃

/-- In a square of embedding charts over a square of stacks, the pullback of the cotangent map of the square
of stacks, followed by the cotangent map of the upper chart, is the pullback of the cotangent map of the
lower chart, followed by the cotangent map of the square of immersions. -/
theorem EmbeddingChartMorphism.cotangentDescent_comp
    {e : (show X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor from g) ≫ (show _ ⟶ S.toSchPseudofunctor from p) ≅
      (show X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor from p') ≫ (show _ ⟶ S.toSchPseudofunctor from i)}
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism e W W')
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (hU : IsDeligneMumford (schemeStack W.U)) (hU' : IsDeligneMumford (schemeStack W'.U))
    (hP : IsAlgebraicStack (schemeStack W.P)) (hP' : IsAlgebraicStack (schemeStack W'.P))
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (I' : RelativeDmCotangentPresentation (schemeStackMap W'.i))
    (γ : (show (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor from schemeStackMap sq.h) ≫
        (show (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor from schemeStackMap W.i) ≅
      (show (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W'.P).toSchPseudofunctor from schemeStackMap W'.i) ≫
        (show (schemeStack W'.P).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor from schemeStackMap sq.r))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack W.U).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor)))] :
    (dmDerivedPullbackCompIso g W'.toSource hX hX' hU').hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback W'.toSource hX' hU').map
          (RelativeDmCotangentDescent hX hX' hS hS' p p' g i e A A').val ≫
        (RelativeDmCotangentDescent hX' hU' hS' hP' p' (schemeStackMap W'.i) W'.toSource W'.toTarget
          W'.overTarget.symm A' I').val =
      (dmEtaleDerivedTwoMorphism hX hU' sq.c₁).hom.app (A.cotangentObject hX hS) ≫
        (dmDerivedPullbackCompIso W.toSource (schemeStackMap sq.h) hX hU hU').hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback (schemeStackMap sq.h) hU hU').map
          (RelativeDmCotangentDescent hX hU hS hP p (schemeStackMap W.i) W.toSource W.toTarget
            W.overTarget.symm A I).val ≫
        (RelativeDmCotangentDescent hU hU' hP hP' (schemeStackMap W.i) (schemeStackMap W'.i)
          (schemeStackMap sq.h) (schemeStackMap sq.r) γ I I').val := by
  refine relativeDmCotangentDescent_comp_eq_comp
    (f := p) (f₁ := p') (f₂ := schemeStackMap W.i) (f₃ := schemeStackMap W'.i)
    (g₁ := g) (h₁ := i) (k₁ := W'.toSource) (l₁ := W'.toTarget) (g₂ := W.toSource) (h₂ := W.toTarget)
    (k₂ := schemeStackMap sq.h) (l₂ := schemeStackMap sq.r) (e₁ := e) (e₁' := W'.overTarget.symm)
    (e₂ := W.overTarget.symm) (e₂' := γ) hX hX' hU hU' hS hS' hP hP' sq.c₁ sq.c₂ ?_ A A' I I'
  exact sq.cells γ

end HodgeAtoms.Stack
