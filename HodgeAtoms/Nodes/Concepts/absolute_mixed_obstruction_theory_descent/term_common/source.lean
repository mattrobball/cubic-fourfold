module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.modules
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.derived
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.components.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
  dmModulePullback_additive
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Lf" => dmStackDerivedPullback
local notation "Free" Z:max => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z)))

/-- Two complexes identified degree by degree with the pullback of one complex
are identified on a common space, by a presented comparison, when the two
identifications carry the same linearizations and their transitions agree on
a common cover. On that cover the comparison is the given one. -/
theorem commonSource_of_transitionsAgree {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackOver S} {act : DmStackGroupAction (G := G) X.X X.toBase}
    {Z Z₁ Z₂ P₁ P₂ W : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X.X) (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hZ : IsDeligneMumford Z) (hZ₁ : IsDeligneMumford Z₁) (hZ₂ : IsDeligneMumford Z₂)
    (hP₁ : IsDeligneMumford P₁) (hP₂ : IsDeligneMumford P₂) (hW : IsDeligneMumford W)
    {g₁ : StackInGroupoids.Hom Z Z₁} {g₂ : StackInGroupoids.Hom Z Z₂}
    {q₁ : StackInGroupoids.Hom P₁ Z₁} {q₂ : StackInGroupoids.Hom P₂ Z₂}
    {p₁ : StackInGroupoids.Hom P₁ X.X} {p₂ : StackInGroupoids.Hom P₂ X.X}
    {π : StackInGroupoids.Hom W Z} {u₁ : StackInGroupoids.Hom W P₁} {u₂ : StackInGroupoids.Hom W P₂}
    (hπ : IsRepresentableWith (fun _ _ _ => True) π)
    {A : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack A) W)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp π))
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp π))
    (σ₁ : (π ≫ g₁ : St W ⟶ St Z₁) ≅ u₁ ≫ q₁) (σ₂ : (π ≫ g₂ : St W ⟶ St Z₂) ≅ u₂ ≫ q₂)
    (κ : (u₂ ≫ p₂ : St W ⟶ St X.X) ≅ u₁ ≫ p₁)
    (O₁ : DmTorsorActionOverlap q₁ p₁ act) (O₂ : DmTorsorActionOverlap q₂ p₂ act)
    (hO : TransitionsAgree σ₁ σ₂ κ O₁ O₂)
    (R₁ : CochainComplex (DifferentialStackModules Z₁) ℤ)
    (R₂ : CochainComplex (DifferentialStackModules Z₂) ℤ)
    (E : CochainComplex (DifferentialStackModules X.X) ℤ)
    (lo₁ : R₁.IsStrictlyGE (-1)) (hi₁ : R₁.IsStrictlyLE 0)
    (lo₂ : R₂.IsStrictlyGE (-1)) (hi₂ : R₂.IsStrictlyLE 0)
    (lo : E.IsStrictlyGE (-1)) (hi : E.IsStrictlyLE 0)
    (neg₁ : (Free Z₁) (R₁.X (-1))) (zero₁ : (Free Z₁) (R₁.X 0))
    (neg₂ : (Free Z₂) (R₂.X (-1))) (zero₂ : (Free Z₂) (R₂.X 0))
    (neg : (Free X.X) (E.X (-1))) (zero : (Free X.X) (E.X 0))
    {E₁ E₀ : DifferentialStackModules X.X} (hE₁ : E₁ = E.X (-1)) (hE₀ : E₀ = E.X 0)
    (l₁ : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj E₁ ≅
      (dmModulePullback act.smul hX hGX).obj E₁)
    (l₀ : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj E₀ ≅
      (dmModulePullback act.smul hX hGX).obj E₀)
    (j₁ : (Lf q₁ hZ₁ hP₁).obj (DerivedCategory.Q.obj R₁) ≅ (Lf p₁ hX hP₁).obj (DerivedCategory.Q.obj E))
    (j₂ : (Lf q₂ hZ₂ hP₂).obj (DerivedCategory.Q.obj R₂) ≅ (Lf p₂ hX hP₂).obj (DerivedCategory.Q.obj E))
    (n₁ : (dmModulePullback q₁ hZ₁ hP₁).obj (R₁.X (-1)) ⟶ (dmModulePullback p₁ hX hP₁).obj E₁)
    (o₁ : (dmModulePullback q₁ hZ₁ hP₁).obj (R₁.X 0) ⟶ (dmModulePullback p₁ hX hP₁).obj E₀)
    (n₂ : (dmModulePullback q₂ hZ₂ hP₂).obj (R₂.X (-1)) ⟶ (dmModulePullback p₂ hX hP₂).obj E₁)
    (o₂ : (dmModulePullback q₂ hZ₂ hP₂).obj (R₂.X 0) ⟶ (dmModulePullback p₂ hX hP₂).obj E₀)
    (hj₁ : IsPresentedWithComponents (inducedEtaleRingedToposMorphism q₁ hZ₁ hP₁)
      (inducedEtaleRingedToposMorphism p₁ hX hP₁) R₁ E j₁ n₁ o₁)
    (hj₂ : IsPresentedWithComponents (inducedEtaleRingedToposMorphism q₂ hZ₂ hP₂)
      (inducedEtaleRingedToposMorphism p₂ hX hP₂) R₂ E j₂ n₂ o₂)
    (hn₁ : DmTorsorModuleMarking q₁ p₁ act O₁ hX hP₁ hZ₁ hGX n₁ l₁)
    (ho₁ : DmTorsorModuleMarking q₁ p₁ act O₁ hX hP₁ hZ₁ hGX o₁ l₀)
    (hn₂ : DmTorsorModuleMarking q₂ p₂ act O₂ hX hP₂ hZ₂ hGX n₂ l₁)
    (ho₂ : DmTorsorModuleMarking q₂ p₂ act O₂ hX hP₂ hZ₂ hGX o₂ l₀) :
    ∃ j : (Lf g₂ hZ₂ hZ).obj (DerivedCategory.Q.obj R₂) ≅ (Lf g₁ hZ₁ hZ).obj (DerivedCategory.Q.obj R₁),
      Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism g₂ hZ₂ hZ)
        (inducedEtaleRingedToposMorphism g₁ hZ₁ hZ) R₂ R₁ j ∧
      (Lf π hZ hW).map j.hom ≫
          (dmDerivedPullbackSquareOfTwoCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.app _ ≫
          (Lf u₁ hP₁ hW).map j₁.hom =
        (dmDerivedPullbackSquareOfTwoCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW).hom.app _ ≫
          (Lf u₂ hP₂ hW).map j₂.hom ≫
          (dmDerivedPullbackSquareOfTwoCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app _ := by
  subst hE₁ hE₀
  obtain ⟨c₁, hc₁, rfl, rfl⟩ := hj₁.exists_dmComponents
  obtain ⟨c₂, hc₂, rfl, rfl⟩ := hj₂.exists_dmComponents
  have iso (c : ((dmModulePullback q₁ hZ₁ hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₁ ≅
      ((dmModulePullback p₁ hX hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) (n : ℤ) :
      IsIso (c.hom.f n) := ((HomologicalComplex.eval _ _ n).mapIso c).isIso_hom
  have iso' (c : ((dmModulePullback q₂ hZ₂ hP₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₂ ≅
      ((dmModulePullback p₂ hX hP₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) (n : ℤ) :
      IsIso (c.hom.f n) := ((HomologicalComplex.eval _ _ n).mapIso c).isIso_hom
  have z₁ (n : ℤ) (h : n ≠ -1) (h' : n ≠ 0) : Limits.IsZero (R₁.X n) := by
    rcases lt_or_ge n (-1) with hn | hn
    · exact R₁.isZero_of_isStrictlyGE (-1) n hn
    · exact R₁.isZero_of_isStrictlyLE 0 n (by omega)
  have z₂ (n : ℤ) (h : n ≠ -1) (h' : n ≠ 0) : Limits.IsZero (R₂.X n) := by
    rcases lt_or_ge n (-1) with hn | hn
    · exact R₂.isZero_of_isStrictlyGE (-1) n hn
    · exact R₂.isZero_of_isStrictlyLE 0 n (by omega)
  have term (n : ℤ) : ∃ ψ : (dmModulePullback g₂ hZ₂ hZ).obj (R₂.X n) ≅
        (dmModulePullback g₁ hZ₁ hZ).obj (R₁.X n),
      (dmModulePullback π hZ hW).map ψ.hom ≫
          (dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.app (R₁.X n) ≫
          (dmModulePullback u₁ hP₁ hW).map (c₁.hom.f n) =
        (dmModuleSquareOfCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW).hom.app (R₂.X n) ≫
          (dmModulePullback u₂ hP₂ hW).map (c₂.hom.f n) ≫
          (dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app (E.X n) := by
    have := iso c₁ n
    have := iso' c₂ n
    by_cases h : n = -1
    · subst h
      exact commonModuleIso hX hGX hZ hZ₁ hZ₂ hP₁ hP₂ hW hπ l he hs σ₁ σ₂ κ O₁ O₂ hO neg₁ neg₂ l₁
        (c₁.hom.f (-1)) (c₂.hom.f (-1)) hn₁ hn₂
    · by_cases h' : n = 0
      · subst h'
        exact commonModuleIso hX hGX hZ hZ₁ hZ₂ hP₁ hP₂ hW hπ l he hs σ₁ σ₂ κ O₁ O₂ hO zero₁ zero₂ l₀
          (c₁.hom.f 0) (c₂.hom.f 0) ho₁ ho₂
      · have a₁ := (dmModulePullback g₁ hZ₁ hZ).map_isZero (z₁ n h h')
        have a₂ := (dmModulePullback g₂ hZ₂ hZ).map_isZero (z₂ n h h')
        exact ⟨a₂.iso a₁, ((dmModulePullback π hZ hW).map_isZero a₂).eq_of_src _ _⟩
  choose ψ hψ using term
  have faith (n m : ℤ) (x y : (dmModulePullback g₂ hZ₂ hZ).obj (R₂.X n) ⟶
      (dmModulePullback g₁ hZ₁ hZ).obj (R₁.X m))
      (hxy : (dmModulePullback π hZ hW).map x = (dmModulePullback π hZ hW).map y) : x = y := by
    by_cases h : m = -1
    · subst h
      exact dmPullback_injective π hW hZ hπ l he hs
        (dmModulePullback_preserves_isFiniteLocallyFree g₁ hZ₁ hZ _ neg₁) hxy
    · by_cases h' : m = 0
      · subst h'
        exact dmPullback_injective π hW hZ hπ l he hs
          (dmModulePullback_preserves_isFiniteLocallyFree g₁ hZ₁ hZ _ zero₁) hxy
      · exact ((dmModulePullback g₁ hZ₁ hZ).map_isZero (z₁ m h h')).eq_of_tgt _ _
  let e : ((dmModulePullback g₂ hZ₂ hZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₂ ≅
      ((dmModulePullback g₁ hZ₁ hZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₁ :=
    HomologicalComplex.Hom.isoOfComponents ψ (by
      intro n m _
      apply faith
      have := iso c₁ m
      have d₁ := c₁.hom.comm n m
      have d₂ := c₂.hom.comm n m
      simp only [Functor.mapHomologicalComplex_obj_d] at d₁ d₂ ⊢
      apply (cancel_mono ((dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.app (R₁.X m) ≫
        (dmModulePullback u₁ hP₁ hW).map (c₁.hom.f m))).mp
      have a₁ := (dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.naturality (R₁.d n m)
      have a₂ := (dmModuleSquareOfCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW).hom.naturality (R₂.d n m)
      have a₃ := (dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.naturality (E.d n m)
      simp only [Functor.comp_map] at a₁ a₂ a₃
      simp only [Functor.map_comp, Category.assoc]
      rw [hψ m, reassoc_of% a₁, ← Functor.map_comp, ← d₁, Functor.map_comp, reassoc_of% (hψ n),
        reassoc_of% a₂, ← Functor.map_comp_assoc, ← d₂, Functor.map_comp_assoc, a₃])
  exact commonSource_of_chainIso hX hZ hZ₁ hZ₂ hP₁ hP₂ hW σ₁ σ₂ κ R₁ R₂ E lo₁ hi₁ lo₂ hi₂ lo hi
    neg₁ zero₁ neg₂ zero₂ neg zero j₁ j₂ c₁ c₂ hc₁ hc₂ e hψ

end HodgeAtoms
