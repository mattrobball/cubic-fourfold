module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_swap_naturality
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.Analysis.RCLike.Basic

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Two pointed étale charts with the same image have a common pointed scheme refinement. -/
@[blueprint "pointed_etale_chart_refinement"]
theorem pointedEtaleChartRefinement {X : StackInGroupoids.{u}}
    {U V : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X)
    (q : StackInGroupoids.Hom (schemeStack V) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (x : U) (y : V) (hxy : StackPoints.ofScheme p x = StackPoints.ofScheme q y) :
    ∃ (W : Scheme.{u}) (a : W ⟶ U) (b : W ⟶ V) (w : W)
      (r : StackInGroupoids.Hom (schemeStack W) X),
      Etale a ∧ Etale b ∧ a w = x ∧ b w = y ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification r ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp p)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification r ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map b)).vcomp q)) := by
  classical
  -- Step 1: Common field-valued refinement (child lemma).
  have hpointL : ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (iU : L ⟶ U) (jV : L ⟶ V),
      (∀ l : L, iU l = x) ∧ (∀ l : L, jV l = y) ∧
      Nonempty ((p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iU)) ≅
        (q.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk jV))) :=
    pointedEtaleChartRefinementCommonFieldPoint p q x y hxy
  -- Step 2: Build the represented 2-fibre product `O : SpaceRep p q` and its swapped `O' : SpaceRep q p`
  -- on the exact same algebraic space, and obtain étale presentations for both projections.
  obtain ⟨O, π, hb₁⟩ := hp.2.2 V q
  let b₁ : π.U ⟶ V := yoneda.preimage (π.a ≫ O.toBase)
  have hb₁_eq : yoneda.map b₁ = π.a ≫ O.toBase := yoneda.map_preimage _
  let swapFunctor : ∀ (b₀ : Scheme.{u}ᵒᵖ),
      CategoricalPullback (p.app ⟨b₀⟩).toFunctor (q.app ⟨b₀⟩).toFunctor ⥤
        CategoricalPullback (q.app ⟨b₀⟩).toFunctor (p.app ⟨b₀⟩).toFunctor := fun b₀ =>
    ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p q).app ⟨b₀⟩).toFunctor
  have swapIsEquiv : ∀ (b₀ : Scheme.{u}ᵒᵖ), (swapFunctor b₀).IsEquivalence := fun b₀ =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} p q ⟨b₀⟩
  have swapNat : ∀ {b₀ b₁' : Scheme.{u}ᵒᵖ} (u : b₀ ⟶ b₁'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q u ⋙ swapFunctor b₁' ≅
        swapFunctor b₀ ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q p u := fun {b₀ b₁'} u =>
    (pointedEtaleChartRefinementSwapNaturality p q u).choose
  let O' : SpaceRep q p :=
    { space := O.space
      isAlgebraicSpace := O.isAlgebraicSpace
      equiv := fun b₀ => O.equiv b₀ ⋙ swapFunctor b₀
      isEquivalence := fun b₀ =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ (O.equiv b₀) (swapFunctor b₀)
          (O.isEquivalence b₀) (swapIsEquiv b₀)
      naturality := fun {b₀ b₁'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (O.naturality u) (swapFunctor b₁') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (O.equiv b₀) (swapNat u) ≪≫
          (Functor.associator _ _ _).symm }
  obtain ⟨R', π₀, ha₀⟩ := hq.2.2 U p
  obtain ⟨eSpace, heSpace⟩ := space_representation_iso_over_base R' O'
  let π' : EtalePresentation O.space :=
    ⟨π₀.U, π₀.a ≫ eSpace.hom, π₀.isEtaleAtlas.comp_iso eSpace⟩
  have hπ'_eq : π'.a ≫ O'.toBase = π₀.a ≫ R'.toBase := by
    simp [π', Category.assoc, heSpace]
  let a₂ : π'.U ⟶ U := yoneda.preimage (π'.a ≫ O'.toBase)
  have ha₂ : Etale a₂ := by
    change Etale (yoneda.preimage (π'.a ≫ O'.toBase))
    rw [hπ'_eq]
    exact ha₀
  have ha₂_eq : yoneda.map a₂ = π'.a ≫ O'.toBase := yoneda.map_preimage _
  -- Form the scheme pullback `W` of `π.a` and `π'.a` over `O.space`.
  let hrep := π.isEtaleAtlas.relativelyRepresentable
  let W : Scheme.{u} := hrep.pullback π'.a
  let f₁ : W ⟶ π.U := hrep.fst' π'.a
  let f₂ : W ⟶ π'.U := hrep.snd π'.a
  have hsq : IsPullback (yoneda.map f₁) (yoneda.map f₂) π.a π'.a := hrep.isPullback' π'.a
  have hf₂ : Etale f₂ := π.isEtaleAtlas.etale_snd π'.a
  have hf₁ : Etale f₁ := π'.isEtaleAtlas.etale.property π.a (yoneda.map f₂) f₁ hsq.flip
  have hf₁_surj : Surjective f₁ :=
    π'.isEtaleAtlas.surjective.property π.a (yoneda.map f₂) f₁ hsq.flip
  let a : W ⟶ U := f₂ ≫ a₂
  let b : W ⟶ V := f₁ ≫ b₁
  have ha : Etale a := by
    have : Etale f₂ := hf₂
    have : Etale a₂ := ha₂
    exact inferInstance
  have hb : Etale b := by
    have : Etale f₁ := hf₁
    have : Etale b₁ := hb₁
    exact inferInstance
  let φ : yoneda.obj W ⟶ O.space := yoneda.map f₁ ≫ π.a
  have hφ_b : φ ≫ O.toBase = yoneda.map b := by
    rw [show φ = yoneda.map f₁ ≫ π.a from rfl, Category.assoc, ← hb₁_eq, ← Functor.map_comp]
  have hφ_a : φ ≫ O'.toBase = yoneda.map a := by
    calc
      φ ≫ O'.toBase = (yoneda.map f₁ ≫ π.a) ≫ O'.toBase := rfl
      _ = (yoneda.map f₂ ≫ π'.a) ≫ O'.toBase := by rw [hsq.w]
      _ = yoneda.map f₂ ≫ (π'.a ≫ O'.toBase) := Category.assoc _ _ _
      _ = yoneda.map f₂ ≫ yoneda.map a₂ := by rw [← ha₂_eq]
      _ = yoneda.map a := (Functor.map_comp _ _ _).symm
  -- Step 3: Lift the field-valued point of `O.space` to a point `w : W` with `a w = x` and `b w = y`.
  obtain ⟨L, hL, iU, jV, hiU, hjV, ⟨eL⟩⟩ := hpointL
  let cL : CategoricalPullback (p.app ⟨op L⟩).toFunctor (q.app ⟨op L⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk iU), ULift.up (Discrete.mk jV), eL⟩
  have : (O.equiv (op L)).IsEquivalence := O.isEquivalence (op L)
  obtain ⟨z_obj, ⟨hz_iso⟩⟩ := Functor.EssSurj.mem_essImage (F := O.equiv (op L)) cL
  let z : O.space.obj (op L) := pt O.space z_obj
  have hz_iso' : (O.equiv (op L)).obj (ULift.up (Discrete.mk z)) ≅ cL := hz_iso
  have hz_V : O.toBase.app (op L) z = jV := hom_eq (yoneda.obj V) hz_iso'.hom.snd
  have hz_U : O'.toBase.app (op L) z = iU := hom_eq (yoneda.obj U) hz_iso'.hom.fst
  let g : yoneda.obj L ⟶ O.space := yonedaEquiv.symm z
  have hg_V : g ≫ O.toBase = yoneda.map jV := by
    apply yonedaEquiv.injective
    change O.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ jV
    have hg0 : g.app (op L) (𝟙 L) = z := by simp [g, yonedaEquiv]
    rw [hg0, hz_V, Category.id_comp]
  have hg_U : g ≫ O'.toBase = yoneda.map iU := by
    apply yonedaEquiv.injective
    change O'.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ iU
    have hg0 : g.app (op L) (𝟙 L) = z := by simp [g, yonedaEquiv]
    rw [hg0, hz_U, Category.id_comp]
  let P₁ : Scheme.{u} := hrep.pullback g
  let t₁ : P₁ ⟶ π.U := hrep.fst' g
  let s₁ : P₁ ⟶ L := hrep.snd g
  have hs₁ : Surjective s₁ := π.isEtaleAtlas.surjective_snd g
  have hsq₁ : IsPullback (yoneda.map t₁) (yoneda.map s₁) π.a g := hrep.isPullback' g
  let a₁ : π.U ⟶ U := yoneda.preimage (π.a ≫ O'.toBase)
  have ha₁_eq : yoneda.map a₁ = π.a ≫ O'.toBase := yoneda.map_preimage _
  have ha_fac : f₁ ≫ a₁ = a := by
    apply yoneda.map_injective
    rw [Functor.map_comp, ha₁_eq, ← Category.assoc]
    exact hφ_a
  have ht₁_a : t₁ ≫ a₁ = s₁ ≫ iU := by
    apply yoneda.map_injective
    rw [Functor.map_comp, ha₁_eq, ← Category.assoc, hsq₁.w, Category.assoc, hg_U,
      ← Functor.map_comp]
  have ht₁_b : t₁ ≫ b₁ = s₁ ≫ jV := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hb₁_eq, ← Category.assoc, hsq₁.w, Category.assoc, hg_V,
      ← Functor.map_comp]
  have fieldPoints : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun s₁ s₂ => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e s₁, ← Scheme.hom_inv_apply e s₂,
      Subsingleton.elim (e.hom s₁) (e.hom s₂)]
  obtain ⟨l₀⟩ := (fieldPoints hL).2
  obtain ⟨p₁, hp₁⟩ := hs₁.surj l₀
  obtain ⟨w, hw⟩ := hf₁_surj.surj (t₁ p₁)
  have hax : a w = x := by
    rw [← ha_fac, Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, ht₁_a,
      Scheme.Hom.comp_apply, hp₁]
    exact hiU l₀
  have hby : b w = y := by
    change (f₁ ≫ b₁) w = y
    rw [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, ht₁_b,
      Scheme.Hom.comp_apply, hp₁]
    exact hjV l₀
  -- Step 4: Construct `r` and the two modifications.
  let pa : StackInGroupoids.Hom (schemeStack W) X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp p
  let qb : StackInGroupoids.Hom (schemeStack W) X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map b)).vcomp q
  have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification pa qb) :=
    pointedEtaleChartRefinementModification p q a b O O' rfl (fun _ _ => rfl) φ hφ_b hφ_a
  exact ⟨W, a, b, w, pa, ha, hb, hax, hby, ⟨Pseudofunctor.StrongTrans.Modification.id pa⟩, hmod⟩

end HodgeAtoms.Stack
