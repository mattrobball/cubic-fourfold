module

public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- A finite surjective projection is independent of the scheme representing the pullback. -/
theorem finite_surjective_of_cartesian_comparison {A A' T : Scheme.{u}}
    {B Q : StackInGroupoids.{u}} {f : A ⟶ T} {f' : A' ⟶ T}
    {g : StackInGroupoids.Hom (schemeStack A) B}
    {g' : StackInGroupoids.Hom (schemeStack A') B}
    {r : StackInGroupoids.Hom (schemeStack T) Q} {b : StackInGroupoids.Hom B Q}
    (h : IsTwoCartesian (schemeStackMap f) g r b)
    (h' : IsTwoCartesian (schemeStackMap f') g' r b)
    (hf : IsFinite f') (hs : Surjective f') : IsFinite f ∧ Surjective f := by
  obtain ⟨e, he, hrest⟩ := exists_apex_equivalence_both_edges h h'
  obtain ⟨j, _⟩ := hrest.2
  obtain ⟨k, hk, -⟩ := schemeStackHom_representation e
  rw [hk] at j
  have hek : ∀ U : Scheme.{u}ᵒᵖ,
      ((schemeStackMap k).app ⟨U⟩).toFunctor.IsEquivalence := by
    intro U
    simpa only [hk] using he U
  have hmap : ∀ {V' V : Scheme.{u}} (φ : V' ⟶ V) {b : Scheme.{u}ᵒᵖ}
      (ψ : b.unop ⟶ V'),
      ((schemeStackMap φ).app ⟨b⟩).toFunctor.obj
          ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := CategoryTheory.yoneda.obj V') b).symm ψ) =
        (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
          (P := CategoryTheory.yoneda.obj V) b).symm (ψ ≫ φ) := by
    intro V' V φ b ψ
    rw [HodgeAtoms.schemeStackMap_def]
    refine (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
      (P := CategoryTheory.yoneda.obj V) b).injective ?_
    rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
      Equiv.apply_symm_apply]
    rfl
  let x : (schemeStack A).toSchPseudofunctor.obj ⟨op A⟩ :=
    (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
      (P := CategoryTheory.yoneda.obj A) (op A)).symm (𝟙 A)
  have hsrc : (((schemeStackMap k).vcomp (schemeStackMap f')).app ⟨op A⟩).toFunctor.obj x =
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := CategoryTheory.yoneda.obj T) (op A)).symm ((𝟙 A ≫ k) ≫ f') := by
    dsimp only [x]
    have happ : ((schemeStackMap k).vcomp (schemeStackMap f')).app ⟨op A⟩ =
        (schemeStackMap k).app ⟨op A⟩ ≫ (schemeStackMap f').app ⟨op A⟩ :=
      CategoryTheory.Pseudofunctor.StrongTrans.comp_app
        (schemeStackMap k) (schemeStackMap f') ⟨op A⟩
    rw [happ, CategoryTheory.Cat.Hom.comp_obj]
    rw [hmap k (b := op A) (ψ := 𝟙 A)]
    rw [hmap f' (b := op A) (ψ := 𝟙 A ≫ k)]
  have htgt : ((schemeStackMap f).app ⟨op A⟩).toFunctor.obj x =
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := CategoryTheory.yoneda.obj T) (op A)).symm (𝟙 A ≫ f) := by
    dsimp only [x]
    rw [hmap f (b := op A) (ψ := 𝟙 A)]
  have hkey := (j.app ⟨op A⟩).toNatTrans.app x
  rw [hsrc, htgt] at hkey
  have hrel : (𝟙 A ≫ k) ≫ f' = 𝟙 A ≫ f := Discrete.eq_of_hom hkey
  have hkf : k ≫ f' = f := by simpa using hrel
  have heK : ∀ U : Scheme.{u}ᵒᵖ,
      ((CategoryTheory.Pseudofunctor.ofPresheafMap
        (CategoryTheory.yoneda.map k)).app ⟨U⟩).toFunctor.IsEquivalence := by
    intro U
    rw [← HodgeAtoms.schemeStackMap_def]
    exact hek U
  have hbij : ∀ L : Scheme.{u},
      Function.Bijective ((CategoryTheory.yoneda.map k).app (op L)) := by
    intro L
    haveI : ((CategoryTheory.Pseudofunctor.ofPresheafMap
        (CategoryTheory.yoneda.map k)).app
          (⟨op L⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)).toFunctor.IsEquivalence := heK (op L)
    exact CategoryTheory.Pseudofunctor.bijective_app_of_isEquivalence_ofPresheafMap_app
      (CategoryTheory.yoneda.map k) ⟨op L⟩
  have hinj : ∀ (L : Scheme.{u}) {x y : L ⟶ A}, x ≫ k = y ≫ k → x = y := by
    intro L x y hxy
    refine (hbij L).1 ?_
    simpa [CategoryTheory.yoneda_map_app, TypeCat.ofHom_apply] using hxy
  have hsurj : ∀ (L : Scheme.{u}) (y : L ⟶ A'), ∃ x : L ⟶ A, x ≫ k = y := by
    intro L y
    obtain ⟨x, hx⟩ := (hbij L).2 y
    exact ⟨x, by
      simpa [CategoryTheory.yoneda_map_app, TypeCat.ofHom_apply] using hx⟩
  obtain ⟨g, hg⟩ := hsurj A' (𝟙 A')
  have hkg : k ≫ g = 𝟙 A := by
    refine hinj A ?_
    rw [Category.assoc, hg, Category.comp_id, Category.id_comp]
  haveI : IsIso k := ⟨⟨g, hkg, hg⟩⟩
  rw [← hkf]
  exact ⟨inferInstance, inferInstance⟩

end HodgeAtoms.Stack
