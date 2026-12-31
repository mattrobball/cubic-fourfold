module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Basic
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_chart_ker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_order_reflection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- Any strong transformation between representable stacks `schemeStack A ⟶ schemeStack B` is
`schemeStackMap` of the corresponding scheme morphism `yoneda.preimage (homOfStrongTrans φ)`. -/
private theorem schemeStackMap_yoneda_preimage {A B : Scheme.{0}}
    (φ : (schemeStack A).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) :
    schemeStackMap (yoneda.preimage (homOfStrongTrans φ)) = φ := by
  apply strongTrans_eq_of_pt
  intro T x
  rw [schemeStackMap_def, yoneda.map_preimage]
  rfl

/-- Uniqueness of a scheme apex of a 2-Cartesian square: two schemes forming 2-Cartesian squares
over the same `(right, bottom)` are canonically isomorphic over the base scheme `C`, compatibly
with the top maps up to 2-isomorphism. -/
private theorem schemeIso_of_isTwoCartesian
    {A₁ A₂ C : Scheme.{0}} {B D : StackInGroupoids.{0}}
    {top₁ : StackInGroupoids.Hom (schemeStack A₁) B}
    {top₂ : StackInGroupoids.Hom (schemeStack A₂) B}
    {f₁ : A₁ ⟶ C} {f₂ : A₂ ⟶ C}
    {right : StackInGroupoids.Hom B D}
    {bottom : StackInGroupoids.Hom (schemeStack C) D}
    (h₁ : IsTwoCartesian top₁ (schemeStackMap f₁) right bottom)
    (h₂ : IsTwoCartesian top₂ (schemeStackMap f₂) right bottom) :
    ∃ e : A₁ ≅ A₂, e.hom ≫ f₂ = f₁ ∧
      Nonempty (@Iso ((schemeStack A₁).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap e.hom).vcomp top₂) top₁) := by
  obtain ⟨c₁, hL₁⟩ := h₁.exists_lift_isEquivalence
  obtain ⟨c₂, hL₂⟩ := h₂.exists_lift_isEquivalence
  let P := TauCeti.Stack.twoFiberProduct.{1, 0} right bottom
  let L₁ : (schemeStack A₁).toSchPseudofunctor ⟶ P :=
    TauCeti.Stack.twoFiberProduct.lift.{1, 0} right bottom top₁ (schemeStackMap f₁) c₁
  let L₂ : (schemeStack A₂).toSchPseudofunctor ⟶ P :=
    TauCeti.Stack.twoFiberProduct.lift.{1, 0} right bottom top₂ (schemeStackMap f₂) c₂
  let : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (L₁.app c).toFunctor.IsEquivalence := fun c => hL₁ c.as
  let : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (L₂.app c).toFunctor.IsEquivalence := fun c => hL₂ c.as
  let E₁ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L₁
  let E₂ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L₂
  let φ : (schemeStack A₁).toSchPseudofunctor ⟶ (schemeStack A₂).toSchPseudofunctor :=
    E₁.hom ≫ E₂.inv
  let ψ : (schemeStack A₂).toSchPseudofunctor ⟶ (schemeStack A₁).toSchPseudofunctor :=
    E₂.hom ≫ E₁.inv
  let eHom : A₁ ⟶ A₂ := yoneda.preimage (homOfStrongTrans φ)
  let eInv : A₂ ⟶ A₁ := yoneda.preimage (homOfStrongTrans ψ)
  have hφ : schemeStackMap eHom = φ := schemeStackMap_yoneda_preimage φ
  have hψ : schemeStackMap eInv = ψ := schemeStackMap_yoneda_preimage ψ
  have hschemeInj : ∀ {X Y : Scheme.{0}} {u v : X ⟶ Y},
      schemeStackMap u = schemeStackMap v → u = v := by
    intro X Y u v huv
    apply yoneda.map_injective
    have hmap : ∀ {Z W : Scheme.{0}} (w : Z ⟶ W),
        homOfStrongTrans (schemeStackMap w) = yoneda.map w := by
      intro Z W w
      ext S x
      rw [schemeStackMap_def]
      rfl
    rw [← hmap u, ← hmap v, huv]
  have hφψ : φ ≫ ψ ≅ 𝟙 (schemeStack A₁).toSchPseudofunctor :=
    (α_ E₁.hom E₂.inv (E₂.hom ≫ E₁.inv)) ≪≫
      Bicategory.whiskerLeftIso E₁.hom ((α_ E₂.inv E₂.hom E₁.inv).symm ≪≫
        Bicategory.whiskerRightIso E₂.counit E₁.inv ≪≫ λ_ E₁.inv) ≪≫ E₁.unit.symm
  have hψφ : ψ ≫ φ ≅ 𝟙 (schemeStack A₂).toSchPseudofunctor :=
    (α_ E₂.hom E₁.inv (E₁.hom ≫ E₂.inv)) ≪≫
      Bicategory.whiskerLeftIso E₂.hom ((α_ E₁.inv E₁.hom E₂.inv).symm ≪≫
        Bicategory.whiskerRightIso E₁.counit E₂.inv ≪≫ λ_ E₂.inv) ≪≫ E₂.unit.symm
  have hhom_inv : eHom ≫ eInv = 𝟙 A₁ := by
    apply hschemeInj
    rw [schemeStackMap_comp_eq, schemeStackMap_id_eq, hφ, hψ]
    exact hom_schemeStack_eq_of_iso hφψ
  have hinv_hom : eInv ≫ eHom = 𝟙 A₂ := by
    apply hschemeInj
    rw [schemeStackMap_comp_eq, schemeStackMap_id_eq, hψ, hφ]
    exact hom_schemeStack_eq_of_iso hψφ
  let p₁ : P ⟶ B.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{1, 0} right bottom
  let p₂ : P ⟶ (schemeStack C).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} right bottom
  have h1fst : L₁ ≫ p₁ ≅ top₁ :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} right bottom top₁ (schemeStackMap f₁) c₁
  have h2fst : L₂ ≫ p₁ ≅ top₂ :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} right bottom top₂ (schemeStackMap f₂) c₂
  have h1snd : L₁ ≫ p₂ ≅ schemeStackMap f₁ :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} right bottom top₁ (schemeStackMap f₁) c₁
  have h2snd : L₂ ≫ p₂ ≅ schemeStackMap f₂ :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} right bottom top₂ (schemeStackMap f₂) c₂
  have hφ_snd : φ ≫ schemeStackMap f₂ ≅ schemeStackMap f₁ :=
    (α_ E₁.hom E₂.inv (schemeStackMap f₂)) ≪≫
      Bicategory.whiskerLeftIso E₁.hom
        (Bicategory.whiskerLeftIso E₂.inv h2snd.symm ≪≫
          (α_ E₂.inv E₂.hom p₂).symm ≪≫
          Bicategory.whiskerRightIso E₂.counit p₂ ≪≫ λ_ p₂) ≪≫ h1snd
  have hf : eHom ≫ f₂ = f₁ := by
    apply hschemeInj
    rw [schemeStackMap_comp_eq, hφ]
    exact hom_schemeStack_eq_of_iso hφ_snd
  have hφ_fst : φ ≫ top₂ ≅ top₁ :=
    (α_ E₁.hom E₂.inv top₂) ≪≫
      Bicategory.whiskerLeftIso E₁.hom
        (Bicategory.whiskerLeftIso E₂.inv h2fst.symm ≪≫
          (α_ E₂.inv E₂.hom p₁).symm ≪≫
          Bicategory.whiskerRightIso E₂.counit p₁ ≪≫ λ_ p₁) ≪≫ h1fst
  refine ⟨⟨eHom, eInv, hhom_inv, hinv_hom⟩, hf, ?_⟩
  change Nonempty (@Iso ((schemeStack A₁).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    Pseudofunctor.StrongTrans.homCategory ((schemeStackMap eHom).vcomp top₂) top₁)
  rw [hφ]
  exact ⟨hφ_fst⟩

/-- Pulling back a prestable family `f : X ⟶ S` restricted over an affine open `V ⊆ S` along a
morphism `q_U : U_T ⟶ V` from an affine open `U_T ⊆ T` pulls back the relative singular locus. -/
private theorem singularLocus_comap_of_pullback_affine
    {X S T : Scheme.{0}} (f : X ⟶ S) [PrestableFamily f]
    (V : S.affineOpens) (q : T ⟶ S) (U_T : T.affineOpens) (hV : U_T.val ≤ q ⁻¹ᵁ V.val) :
    let U_X : X.Opens := f ⁻¹ᵁ V.val
    let X_V : Scheme.{0} := U_X.toScheme
    let f_V : X_V ⟶ Spec (.of Γ(S, V)) := (f ∣_ V.val) ≫ V.property.isoSpec.hom
    letI : X_V.Over (Spec (.of Γ(S, V))) := OverClass.ofHom f_V
    let q_U : U_T.val.toScheme ⟶ V.val.toScheme := q.resLE V.val U_T.val hV
    let X_T : Scheme.{0} := pullback (f ∣_ V.val) q_U
    let g_X : X_T ⟶ X_V := pullback.fst (f ∣_ V.val) q_U
    let f_TS : X_T ⟶ Spec (.of Γ(T, U_T)) :=
      pullback.snd (f ∣_ V.val) q_U ≫ U_T.property.isoSpec.hom
    letI : X_T.Over (Spec (.of Γ(T, U_T))) := OverClass.ofHom f_TS
    haveI : AtWorstNodalOfRelativeDimensionOne (X_V ↘ Spec (.of Γ(S, V))) :=
      (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
        V.property.isoSpec.hom).mpr
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f ∣_ V.val))
    haveI : SyntomicOfRelativeDimension 1 (X_V ↘ Spec (.of Γ(S, V))) :=
      (‹AtWorstNodalOfRelativeDimensionOne (X_V ↘ Spec (.of Γ(S, V)))›).syntomic
    haveI : Flat (X_V ↘ Spec (.of Γ(S, V))) :=
      (‹SyntomicOfRelativeDimension 1 (X_V ↘ Spec (.of Γ(S, V)))›).flat
    haveI : LocallyOfFinitePresentation (X_V ↘ Spec (.of Γ(S, V))) :=
      (‹SyntomicOfRelativeDimension 1 (X_V ↘ Spec (.of Γ(S, V)))›).locallyOfFinitePresentation
    haveI : PureRelativeDimension 1 (X_V ↘ Spec (.of Γ(S, V))) := inferInstance
    haveI : Flat (X_T ↘ Spec (.of Γ(T, U_T))) := by
      have : Flat (f ∣_ V.val) :=
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f ∣_ V.val)).syntomic.flat
      change Flat (pullback.snd (f ∣_ V.val) q_U ≫ U_T.property.isoSpec.hom)
      infer_instance
    haveI : LocallyOfFinitePresentation (X_T ↘ Spec (.of Γ(T, U_T))) := by
      have : LocallyOfFinitePresentation (f ∣_ V.val) :=
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne
          (f := f ∣_ V.val)).syntomic.locallyOfFinitePresentation
      change LocallyOfFinitePresentation (pullback.snd (f ∣_ V.val) q_U ≫ U_T.property.isoSpec.hom)
      infer_instance
    haveI : PureRelativeDimension 1 (X_T ↘ Spec (.of Γ(T, U_T))) := by
      have h1 : SyntomicOfRelativeDimension 1 (f ∣_ V.val) :=
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f ∣_ V.val)).syntomic
      have : LocallyOfFinitePresentation (f ∣_ V.val) := h1.locallyOfFinitePresentation
      have : PureRelativeDimension 1 (f ∣_ V.val) := inferInstance
      have : PureRelativeDimension 1 (pullback.snd (f ∣_ V.val) q_U) := inferInstance
      exact (MorphismProperty.cancel_right_of_respectsIso (@PureRelativeDimension 1) _
        U_T.property.isoSpec.hom).mpr inferInstance
    (X_V.singularLocus Γ(S, V)).comap g_X = X_T.singularLocus Γ(T, U_T) := by
  dsimp only
  let U_X : X.Opens := f ⁻¹ᵁ V.val
  let X_V : Scheme.{0} := U_X.toScheme
  let f_V : X_V ⟶ Spec (.of Γ(S, V)) := (f ∣_ V.val) ≫ V.property.isoSpec.hom
  let : X_V.Over (Spec (.of Γ(S, V))) := OverClass.ofHom f_V
  let q_U : U_T.val.toScheme ⟶ V.val.toScheme := q.resLE V.val U_T.val hV
  let X_T : Scheme.{0} := pullback (f ∣_ V.val) q_U
  let g_X : X_T ⟶ X_V := pullback.fst (f ∣_ V.val) q_U
  let f_TS : X_T ⟶ Spec (.of Γ(T, U_T)) :=
    pullback.snd (f ∣_ V.val) q_U ≫ U_T.property.isoSpec.hom
  let : X_T.Over (Spec (.of Γ(T, U_T))) := OverClass.ofHom f_TS
  have : AtWorstNodalOfRelativeDimensionOne (X_V ↘ Spec (.of Γ(S, V))) :=
    (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
      V.property.isoSpec.hom).mpr
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f ∣_ V.val))
  have : SyntomicOfRelativeDimension 1 (X_V ↘ Spec (.of Γ(S, V))) :=
    (‹AtWorstNodalOfRelativeDimensionOne (X_V ↘ Spec (.of Γ(S, V)))›).syntomic
  have : Flat (X_V ↘ Spec (.of Γ(S, V))) :=
    (‹SyntomicOfRelativeDimension 1 (X_V ↘ Spec (.of Γ(S, V)))›).flat
  have : LocallyOfFinitePresentation (X_V ↘ Spec (.of Γ(S, V))) :=
    (‹SyntomicOfRelativeDimension 1 (X_V ↘ Spec (.of Γ(S, V)))›).locallyOfFinitePresentation
  have : PureRelativeDimension 1 (X_V ↘ Spec (.of Γ(S, V))) := inferInstance
  have : Flat (f ∣_ V.val) :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f ∣_ V.val)).syntomic.flat
  have : LocallyOfFinitePresentation (f ∣_ V.val) :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := f ∣_ V.val)).syntomic.locallyOfFinitePresentation
  have : PureRelativeDimension 1 (f ∣_ V.val) := by
    have : SyntomicOfRelativeDimension 1 (f ∣_ V.val) :=
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f ∣_ V.val)).syntomic
    infer_instance
  have : Flat (X_T ↘ Spec (.of Γ(T, U_T))) := by
    change Flat (pullback.snd (f ∣_ V.val) q_U ≫ U_T.property.isoSpec.hom)
    infer_instance
  have : LocallyOfFinitePresentation (X_T ↘ Spec (.of Γ(T, U_T))) := by
    change LocallyOfFinitePresentation (pullback.snd (f ∣_ V.val) q_U ≫ U_T.property.isoSpec.hom)
    infer_instance
  have : PureRelativeDimension 1 (X_T ↘ Spec (.of Γ(T, U_T))) :=
    (MorphismProperty.cancel_right_of_respectsIso (@PureRelativeDimension 1) _
      U_T.property.isoSpec.hom).mpr inferInstance
  let φ : Γ(S, V) ⟶ Γ(T, U_T) :=
    Spec.preimage (U_T.property.isoSpec.inv ≫ q_U ≫ V.property.isoSpec.hom)
  let : Algebra Γ(S, V) Γ(T, U_T) := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(T, U_T))) =
      U_T.property.isoSpec.inv ≫ q_U ≫ V.property.isoSpec.hom := by
    have : CommRingCat.ofHom (algebraMap Γ(S, V) Γ(T, U_T)) = φ := rfl
    rw [this, Spec.map_preimage]
  have hpb : IsPullback g_X (X_T ↘ Spec (.of Γ(T, U_T))) (X_V ↘ Spec (.of Γ(S, V)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(T, U_T)))) := by
    rw [hφ]
    exact IsPullback.of_iso (IsPullback.of_hasPullback (f ∣_ V.val) q_U)
      (Iso.refl _) (Iso.refl _) U_T.property.isoSpec V.property.isoSpec
      (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp)
  exact (Scheme.singularLocus_eq_comap_of_isPullback hpb).symm

/-- An isomorphism `e : X ≅ Y` over `Spec R` pulls back `Y.singularLocus R` to `X.singularLocus R`. -/
private theorem singularLocus_comap_of_iso_over
    (R : Type) [CommRing R] {X Y : Scheme.{0}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [Flat (X ↘ Spec (.of R))] [LocallyOfFinitePresentation (X ↘ Spec (.of R))]
    [PureRelativeDimension 1 (X ↘ Spec (.of R))]
    [Flat (Y ↘ Spec (.of R))] [LocallyOfFinitePresentation (Y ↘ Spec (.of R))]
    [PureRelativeDimension 1 (Y ↘ Spec (.of R))]
    (e : X ≅ Y) (he : e.hom ≫ (Y ↘ Spec (.of R)) = (X ↘ Spec (.of R))) :
    (Y.singularLocus R).comap e.hom = X.singularLocus R := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) := by
    have : CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) := by
      ext x
      rfl
    rw [this, Spec.map_id]
  have hpb : IsPullback e.hom (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
    rw [hid]
    exact IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  exact (Scheme.singularLocus_eq_comap_of_isPullback hpb).symm

/-- On any affine open `U_T` of a common smooth base cover `T` mapping into `V ⊆ A.base` and
`W ⊆ ambient.chart.base`, the pullbacks of `j_V.ker` and `C_V.singularLocus Γ(A.base, V)` along
`C_T ⟶ C_V` coincide. -/
private theorem ker_comap_eq_singularLocus_comap_on_overlap
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (ambient : GWSmoothingAmbient π)
    (A : NodalSchemeChart π.left)
    {U_Z : Scheme.{0}} (j : U_Z ⟶ A.curve) [AlgebraicGeometry.IsClosedImmersion j]
    (toZ : StackInGroupoids.Hom (schemeStack U_Z)
      (StackOver.twoFibreProduct ambient.toTotal ambient.inc).X)
    (hsq : IsTwoCartesian toZ (schemeStackMap j)
      (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left A.toCurve)
    (V : A.base.affineOpens)
    {T : Scheme.{0}} (q : T ⟶ A.base) (r : T ⟶ ambient.chart.base)
    (α : @Iso ((schemeStack T).toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap r).vcomp ambient.chart.toBase)
          ((schemeStackMap q).vcomp (A.toBase.vcomp ambient.toBase.left)))
    (U_T : T.affineOpens) (W : ambient.chart.base.affineOpens)
    (hV : U_T.val ≤ q ⁻¹ᵁ V.val) (hW : U_T.val ≤ r ⁻¹ᵁ W.val) :
    let U_C : A.curve.Opens := A.family ⁻¹ᵁ V.val
    let C_V : Scheme.{0} := U_C.toScheme
    let f_V : C_V ⟶ Spec (.of Γ(A.base, V)) := (A.family ∣_ V.val) ≫ V.property.isoSpec.hom
    letI : C_V.Over (Spec (.of Γ(A.base, V))) := OverClass.ofHom f_V
    let q_U : U_T.val.toScheme ⟶ V.val.toScheme := q.resLE V.val U_T.val hV
    let g_C : pullback (A.family ∣_ V.val) q_U ⟶ C_V := pullback.fst (A.family ∣_ V.val) q_U
    haveI : PrestableFamily (A.family ∣_ V.val) :=
      letI := A.prestable
      inferInstance
    haveI : AtWorstNodalOfRelativeDimensionOne (C_V ↘ Spec (.of Γ(A.base, V))) :=
      (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
        V.property.isoSpec.hom).mpr
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := A.family ∣_ V.val))
    haveI : SyntomicOfRelativeDimension 1 (C_V ↘ Spec (.of Γ(A.base, V))) :=
      (‹AtWorstNodalOfRelativeDimensionOne (C_V ↘ Spec (.of Γ(A.base, V)))›).syntomic
    (j ∣_ U_C).ker.comap g_C = (C_V.singularLocus Γ(A.base, V)).comap g_C := by
  dsimp only
  let U_C : A.curve.Opens := A.family ⁻¹ᵁ V.val
  let C_V : Scheme.{0} := U_C.toScheme
  let f_V : C_V ⟶ Spec (.of Γ(A.base, V)) := (A.family ∣_ V.val) ≫ V.property.isoSpec.hom
  let : C_V.Over (Spec (.of Γ(A.base, V))) := OverClass.ofHom f_V
  let q_U : U_T.val.toScheme ⟶ V.val.toScheme := q.resLE V.val U_T.val hV
  let g_C : pullback (A.family ∣_ V.val) q_U ⟶ C_V := pullback.fst (A.family ∣_ V.val) q_U
  have : PrestableFamily A.family := A.prestable
  have : PrestableFamily ambient.chart.family := ambient.chart.prestable
  have : AlgebraicGeometry.IsClosedImmersion ambient.inclusion := ambient.closed
  let U_X : ambient.chart.curve.Opens := ambient.chart.family ⁻¹ᵁ W.val
  let X_W : Scheme.{0} := U_X.toScheme
  let f_W : X_W ⟶ Spec (.of Γ(ambient.chart.base, W)) :=
    (ambient.chart.family ∣_ W.val) ≫ W.property.isoSpec.hom
  let : X_W.Over (Spec (.of Γ(ambient.chart.base, W))) := OverClass.ofHom f_W
  let r_U : U_T.val.toScheme ⟶ W.val.toScheme := r.resLE W.val U_T.val hW
  let C_T : Scheme.{0} := pullback (A.family ∣_ V.val) q_U
  let X_T : Scheme.{0} := pullback (ambient.chart.family ∣_ W.val) r_U
  let f_C : C_T ⟶ U_T.val.toScheme := pullback.snd (A.family ∣_ V.val) q_U
  let f_X : X_T ⟶ U_T.val.toScheme := pullback.snd (ambient.chart.family ∣_ W.val) r_U
  let g_X : X_T ⟶ X_W := pullback.fst (ambient.chart.family ∣_ W.val) r_U
  let f_CS : C_T ⟶ Spec (.of Γ(T, U_T)) := f_C ≫ U_T.property.isoSpec.hom
  let f_XS : X_T ⟶ Spec (.of Γ(T, U_T)) := f_X ≫ U_T.property.isoSpec.hom
  let : C_T.Over (Spec (.of Γ(T, U_T))) := OverClass.ofHom f_CS
  let : X_T.Over (Spec (.of Γ(T, U_T))) := OverClass.ofHom f_XS
  -- Step 1: Identify `C_T ≅ X_T` over `U_T.val.toScheme` and compatibly to `ambient.total`.
  have hpb_C : IsPullback (g_C ≫ U_C.ι) f_C A.family (U_T.val.ι ≫ q) := by
    have hq_res : q_U ≫ V.val.ι = U_T.val.ι ≫ q := by
      simp [q_U, Scheme.Hom.resLE, morphismRestrict_ι]
    rw [← hq_res]
    exact (IsPullback.of_hasPullback (A.family ∣_ V.val) q_U).paste_horiz
      (isPullback_morphismRestrict A.family V.val).flip
  have hpb_X : IsPullback (g_X ≫ U_X.ι) f_X ambient.chart.family (U_T.val.ι ≫ r) := by
    have hr_res : r_U ≫ W.val.ι = U_T.val.ι ≫ r := by
      simp [r_U, Scheme.Hom.resLE, morphismRestrict_ι]
    rw [← hr_res]
    exact (IsPullback.of_hasPullback (ambient.chart.family ∣_ W.val) r_U).paste_horiz
      (isPullback_morphismRestrict ambient.chart.family W.val).flip
  have hA_cart : IsTwoCartesian A.toCurve (schemeStackMap A.family) π.left A.toBase :=
    ⟨A.cartesian.square, A.cartesian.apex_eq, A.cartesian.fst_heq, A.cartesian.snd_heq⟩
  have hAmb_chart_cart : IsTwoCartesian ambient.chart.toCurve
      (schemeStackMap ambient.chart.family) ambient.family.left ambient.chart.toBase :=
    ⟨ambient.chart.cartesian.square, ambient.chart.cartesian.apex_eq,
      ambient.chart.cartesian.fst_heq, ambient.chart.cartesian.snd_heq⟩
  have hA_amb : IsTwoCartesian (A.toCurve.vcomp ambient.toTotal.left) (schemeStackMap A.family)
      ambient.family.left (A.toBase.vcomp ambient.toBase.left) :=
    isTwoCartesian_paste_left ambient.cartesian hA_cart rfl rfl
  let toTotal_C : StackInGroupoids.Hom (schemeStack C_T) ambient.total.X :=
    (schemeStackMap (g_C ≫ U_C.ι)).vcomp (A.toCurve.vcomp ambient.toTotal.left)
  let toTotal_X : StackInGroupoids.Hom (schemeStack X_T) ambient.total.X :=
    (schemeStackMap (g_X ≫ U_X.ι)).vcomp ambient.chart.toCurve
  let bot_C : StackInGroupoids.Hom (schemeStack U_T.val.toScheme) ambient.base.X :=
    (schemeStackMap (U_T.val.ι ≫ q)).vcomp (A.toBase.vcomp ambient.toBase.left)
  let bot_X : StackInGroupoids.Hom (schemeStack U_T.val.toScheme) ambient.base.X :=
    (schemeStackMap (U_T.val.ι ≫ r)).vcomp ambient.chart.toBase
  have hCT_cart : IsTwoCartesian toTotal_C (schemeStackMap f_C) ambient.family.left bot_C :=
    isTwoCartesian_paste_left hA_amb (schemePullbackIsTwoCartesian hpb_C) rfl rfl
  have hXT_cart_X : IsTwoCartesian toTotal_X (schemeStackMap f_X) ambient.family.left bot_X :=
    isTwoCartesian_paste_left hAmb_chart_cart (schemePullbackIsTwoCartesian hpb_X) rfl rfl
  let bot_C' : (schemeStack U_T.val.toScheme).toSchPseudofunctor ⟶
      ambient.base.X.toSchPseudofunctor := bot_C
  let bot_X' : (schemeStack U_T.val.toScheme).toSchPseudofunctor ⟶
      ambient.base.X.toSchPseudofunctor := bot_X
  have hbot_iso : bot_X' ≅ bot_C' := by
    let uT : (schemeStack U_T.val.toScheme).toSchPseudofunctor ⟶
        (schemeStack T).toSchPseudofunctor := schemeStackMap U_T.val.ι
    let rM : (schemeStack T).toSchPseudofunctor ⟶
        (schemeStack ambient.chart.base).toSchPseudofunctor := schemeStackMap r
    let qM : (schemeStack T).toSchPseudofunctor ⟶
        (schemeStack A.base).toSchPseudofunctor := schemeStackMap q
    let fA : (schemeStack ambient.chart.base).toSchPseudofunctor ⟶
        ambient.base.X.toSchPseudofunctor := ambient.chart.toBase
    let gB : (schemeStack A.base).toSchPseudofunctor ⟶
        ambient.base.X.toSchPseudofunctor := A.toBase.vcomp ambient.toBase.left
    have e1 : bot_X' ≅ uT ≫ (rM ≫ fA) :=
      eqToIso (by dsimp [bot_X', bot_X, uT, rM, fA]; rw [schemeStackMap_comp_eq]; rfl) ≪≫
        (α_ uT rM fA)
    have e2 : uT ≫ (qM ≫ gB) ≅ bot_C' :=
      (α_ uT qM gB).symm ≪≫
        eqToIso (by dsimp [bot_C', bot_C, uT, qM, gB]; rw [schemeStackMap_comp_eq]; rfl)
    exact e1 ≪≫ Bicategory.whiskerLeftIso uT α ≪≫ e2
  have hXT_cart : IsTwoCartesian toTotal_X (schemeStackMap f_X) ambient.family.left bot_C :=
    isTwoCartesian_of_iso_bottom hbot_iso hXT_cart_X
  obtain ⟨e, he_base, ⟨he_tot⟩⟩ := schemeIso_of_isTwoCartesian hCT_cart hXT_cart
  -- Step 2: Compare the pulled-back closed immersions on `C_T` and `X_T`.
  let j_V : (j ⁻¹ᵁ U_C).toScheme ⟶ C_V := j ∣_ U_C
  let i_W : (ambient.inclusion ⁻¹ᵁ U_X).toScheme ⟶ X_W := ambient.inclusion ∣_ U_X
  have : AlgebraicGeometry.IsClosedImmersion j_V :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion)
      (isPullback_morphismRestrict j U_C).flip inferInstance
  have : AlgebraicGeometry.IsClosedImmersion i_W :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion)
      (isPullback_morphismRestrict ambient.inclusion U_X).flip inferInstance
  let Z_CT : Scheme.{0} := pullback j_V g_C
  let j_T : Z_CT ⟶ C_T := pullback.snd j_V g_C
  let Z_XT : Scheme.{0} := pullback i_W g_X
  let i_T : Z_XT ⟶ X_T := pullback.snd i_W g_X
  have hpb_jT : IsPullback (pullback.fst j_V g_C ≫ (j ⁻¹ᵁ U_C).ι) j_T j (g_C ≫ U_C.ι) :=
    (IsPullback.of_hasPullback j_V g_C).paste_horiz (isPullback_morphismRestrict j U_C).flip
  have hpb_iT : IsPullback (pullback.fst i_W g_X ≫ (ambient.inclusion ⁻¹ᵁ U_X).ι) i_T
      ambient.inclusion (g_X ≫ U_X.ι) :=
    (IsPullback.of_hasPullback i_W g_X).paste_horiz
      (isPullback_morphismRestrict ambient.inclusion U_X).flip
  have hZ_cart : IsTwoCartesian
      (StackOver.twoFibreProductSnd ambient.toTotal ambient.inc).left
      (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left
      ambient.inc.left ambient.toTotal.left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian
      ambient.toTotal.left ambient.inc.left)
  have hj_cart : IsTwoCartesian
      (toZ.vcomp (StackOver.twoFibreProductSnd ambient.toTotal ambient.inc).left)
      (schemeStackMap j) ambient.inc.left (A.toCurve.vcomp ambient.toTotal.left) :=
    isTwoCartesian_paste_left hZ_cart hsq rfl rfl
  have hjT_cart : IsTwoCartesian
      ((schemeStackMap (pullback.fst j_V g_C ≫ (j ⁻¹ᵁ U_C).ι)).vcomp
        (toZ.vcomp (StackOver.twoFibreProductSnd ambient.toTotal ambient.inc).left))
      (schemeStackMap j_T) ambient.inc.left toTotal_C :=
    isTwoCartesian_paste_left hj_cart (schemePullbackIsTwoCartesian hpb_jT) rfl rfl
  have hiT_cart_X : IsTwoCartesian
      ((schemeStackMap (pullback.fst i_W g_X ≫ (ambient.inclusion ⁻¹ᵁ U_X).ι)).vcomp
        ambient.toNodes)
      (schemeStackMap i_T) ambient.inc.left toTotal_X :=
    isTwoCartesian_paste_left ambient.nodeSquare (schemePullbackIsTwoCartesian hpb_iT) rfl rfl
  have hpb_iTe : IsPullback (𝟙 Z_XT) (i_T ≫ e.inv) i_T e.hom := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp
  have hiT_cart : IsTwoCartesian
      ((schemeStackMap (𝟙 Z_XT)).vcomp
        ((schemeStackMap (pullback.fst i_W g_X ≫ (ambient.inclusion ⁻¹ᵁ U_X).ι)).vcomp
          ambient.toNodes))
      (schemeStackMap (i_T ≫ e.inv)) ambient.inc.left toTotal_C :=
    isTwoCartesian_of_iso_bottom he_tot
      (isTwoCartesian_paste_left hiT_cart_X (schemePullbackIsTwoCartesian hpb_iTe) rfl rfl)
  obtain ⟨eZ, heZ, -⟩ := schemeIso_of_isTwoCartesian hjT_cart hiT_cart
  -- Step 3: Equate `j_V.ker.comap g_C` and `(C_V.singularLocus Γ(A.base, V)).comap g_C`.
  have hker_eq : j_T.ker = (i_T ≫ e.inv).ker := by
    rw [← heZ, Scheme.Hom.ker_comp_of_isIso]
  have hker_jT : j_T.ker = j_V.ker.comap g_C :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback j_V (IsPullback.of_hasPullback j_V g_C).flip
  have hker_iT : i_T.ker = i_W.ker.comap g_X :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback i_W (IsPullback.of_hasPullback i_W g_X).flip
  have hker_iTe : (i_T ≫ e.inv).ker = i_T.ker.comap e.hom :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback i_T hpb_iTe.flip
  have : Flat (A.family ∣_ V.val) :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := A.family ∣_ V.val)).syntomic.flat
  have : LocallyOfFinitePresentation (A.family ∣_ V.val) :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := A.family ∣_ V.val)).syntomic.locallyOfFinitePresentation
  have : PureRelativeDimension 1 (A.family ∣_ V.val) := by
    have : SyntomicOfRelativeDimension 1 (A.family ∣_ V.val) :=
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := A.family ∣_ V.val)).syntomic
    infer_instance
  have : Flat (C_V ↘ Spec (.of Γ(A.base, V))) := by
    change Flat ((A.family ∣_ V.val) ≫ V.property.isoSpec.hom)
    infer_instance
  have : LocallyOfFinitePresentation (C_V ↘ Spec (.of Γ(A.base, V))) := by
    change LocallyOfFinitePresentation ((A.family ∣_ V.val) ≫ V.property.isoSpec.hom)
    infer_instance
  have : PureRelativeDimension 1 (C_V ↘ Spec (.of Γ(A.base, V))) :=
    (MorphismProperty.cancel_right_of_respectsIso (@PureRelativeDimension 1) _
      V.property.isoSpec.hom).mpr inferInstance
  have : Flat (C_T ↘ Spec (.of Γ(T, U_T))) := by
    change Flat (f_C ≫ U_T.property.isoSpec.hom)
    infer_instance
  have : LocallyOfFinitePresentation (C_T ↘ Spec (.of Γ(T, U_T))) := by
    change LocallyOfFinitePresentation (f_C ≫ U_T.property.isoSpec.hom)
    infer_instance
  have : PureRelativeDimension 1 (C_T ↘ Spec (.of Γ(T, U_T))) :=
    (MorphismProperty.cancel_right_of_respectsIso (@PureRelativeDimension 1) _
      U_T.property.isoSpec.hom).mpr inferInstance
  have : Flat (ambient.chart.family ∣_ W.val) :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := ambient.chart.family ∣_ W.val)).syntomic.flat
  have : LocallyOfFinitePresentation (ambient.chart.family ∣_ W.val) :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := ambient.chart.family ∣_ W.val)).syntomic.locallyOfFinitePresentation
  have : PureRelativeDimension 1 (ambient.chart.family ∣_ W.val) := by
    have : SyntomicOfRelativeDimension 1 (ambient.chart.family ∣_ W.val) :=
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne
        (f := ambient.chart.family ∣_ W.val)).syntomic
    infer_instance
  have : Flat (X_W ↘ Spec (.of Γ(ambient.chart.base, W))) := by
    change Flat ((ambient.chart.family ∣_ W.val) ≫ W.property.isoSpec.hom)
    infer_instance
  have : LocallyOfFinitePresentation (X_W ↘ Spec (.of Γ(ambient.chart.base, W))) := by
    change LocallyOfFinitePresentation ((ambient.chart.family ∣_ W.val) ≫ W.property.isoSpec.hom)
    infer_instance
  have : PureRelativeDimension 1 (X_W ↘ Spec (.of Γ(ambient.chart.base, W))) :=
    (MorphismProperty.cancel_right_of_respectsIso (@PureRelativeDimension 1) _
      W.property.isoSpec.hom).mpr inferInstance
  have : Flat (X_T ↘ Spec (.of Γ(T, U_T))) := by
    change Flat (f_X ≫ U_T.property.isoSpec.hom)
    infer_instance
  have : LocallyOfFinitePresentation (X_T ↘ Spec (.of Γ(T, U_T))) := by
    change LocallyOfFinitePresentation (f_X ≫ U_T.property.isoSpec.hom)
    infer_instance
  have : PureRelativeDimension 1 (X_T ↘ Spec (.of Γ(T, U_T))) :=
    (MorphismProperty.cancel_right_of_respectsIso (@PureRelativeDimension 1) _
      U_T.property.isoSpec.hom).mpr inferInstance
  have hiW_sing : i_W.ker = X_W.singularLocus Γ(ambient.chart.base, W) :=
    gwSmoothingAmbient_chart_inclusion_ker_eq_singularLocus ambient W
  have hCT_sing : (C_V.singularLocus Γ(A.base, V)).comap g_C = C_T.singularLocus Γ(T, U_T) :=
    singularLocus_comap_of_pullback_affine A.family V q U_T hV
  have hXT_sing : (X_W.singularLocus Γ(ambient.chart.base, W)).comap g_X =
      X_T.singularLocus Γ(T, U_T) :=
    singularLocus_comap_of_pullback_affine ambient.chart.family W r U_T hW
  have he_over : e.hom ≫ (X_T ↘ Spec (.of Γ(T, U_T))) = (C_T ↘ Spec (.of Γ(T, U_T))) := by
    change e.hom ≫ (f_X ≫ U_T.property.isoSpec.hom) = f_C ≫ U_T.property.isoSpec.hom
    rw [← Category.assoc, he_base]
  have he_sing : (X_T.singularLocus Γ(T, U_T)).comap e.hom = C_T.singularLocus Γ(T, U_T) :=
    singularLocus_comap_of_iso_over Γ(T, U_T) e he_over
  rw [← hker_jT, hker_eq, hker_iTe, hker_iT, hiW_sing, hXT_sing, he_sing, ← hCT_sing]

/-- For any `GWSmoothingAmbient π`, on any nodal scheme chart `A : NodalSchemeChart π.left` and
any affine open `V` of `A.base`, the pulled-back nodal closed immersion `j : U_Z ⟶ A.curve`
satisfies `(j ∣_ (A.family ⁻¹ᵁ V)).ker = C_V.singularLocus Γ(A.base, V)`. -/
theorem gwSmoothingAmbient_nodalChart_pullback_ker_eq_singularLocus
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (ambient : GWSmoothingAmbient π)
    (A : NodalSchemeChart π.left)
    {U_Z : Scheme.{0}} (j : U_Z ⟶ A.curve) [AlgebraicGeometry.IsClosedImmersion j]
    (toZ : StackInGroupoids.Hom (schemeStack U_Z)
      (StackOver.twoFibreProduct ambient.toTotal ambient.inc).X)
    (hsq : IsTwoCartesian toZ (schemeStackMap j)
      (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left A.toCurve)
    (V : A.base.affineOpens) :
    let U_C : A.curve.Opens := A.family ⁻¹ᵁ V.val
    let C_V : Scheme.{0} := U_C.toScheme
    let f_V : C_V ⟶ Spec (.of Γ(A.base, V)) := (A.family ∣_ V.val) ≫ V.property.isoSpec.hom
    letI : C_V.Over (Spec (.of Γ(A.base, V))) := OverClass.ofHom f_V
    haveI : PrestableFamily (A.family ∣_ V.val) :=
      letI := A.prestable
      inferInstance
    haveI : AtWorstNodalOfRelativeDimensionOne (C_V ↘ Spec (.of Γ(A.base, V))) :=
      (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
        V.property.isoSpec.hom).mpr
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := A.family ∣_ V.val))
    haveI : SyntomicOfRelativeDimension 1 (C_V ↘ Spec (.of Γ(A.base, V))) :=
      (‹AtWorstNodalOfRelativeDimensionOne (C_V ↘ Spec (.of Γ(A.base, V)))›).syntomic
    (j ∣_ U_C).ker = C_V.singularLocus Γ(A.base, V) := by
  dsimp only
  let U_C : A.curve.Opens := A.family ⁻¹ᵁ V.val
  let C_V : Scheme.{0} := U_C.toScheme
  let f_V : C_V ⟶ Spec (.of Γ(A.base, V)) := (A.family ∣_ V.val) ≫ V.property.isoSpec.hom
  let : C_V.Over (Spec (.of Γ(A.base, V))) := OverClass.ofHom f_V
  have : PrestableFamily (A.family ∣_ V.val) :=
    letI := A.prestable
    inferInstance
  have : AtWorstNodalOfRelativeDimensionOne (C_V ↘ Spec (.of Γ(A.base, V))) :=
    (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
      V.property.isoSpec.hom).mpr
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := A.family ∣_ V.val))
  have : SyntomicOfRelativeDimension 1 (C_V ↘ Spec (.of Γ(A.base, V))) :=
    (‹AtWorstNodalOfRelativeDimensionOne (C_V ↘ Spec (.of Γ(A.base, V)))›).syntomic
  have hBaseSmooth : IsRepresentableWith (HoldsViaSome @Smooth) ambient.chart.toBase :=
    ⟨ambient.etale.1, ambient.etale.2.1, fun T s => by
      obtain ⟨R, π', hπ'⟩ := ambient.etale.2.2 T s
      exact ⟨R, π', @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ'⟩⟩
  let V_amb : SmoothAtlas ambient.base.X.toSchPseudofunctor :=
    ⟨ambient.chart.base, ambient.chart.toBase, hBaseSmooth, ambient.covers⟩
  obtain ⟨R, π_R, hqSmooth, hqSurj⟩ :=
    SmoothAtlas.atlasPullback_smooth_surj_etale_presentation ambient.base.X V_amb
      (A.toBase.vcomp ambient.toBase.left)
  let T : Scheme.{0} := π_R.U
  let q : T ⟶ A.base := yoneda.preimage (π_R.a ≫ R.toBase)
  have : Smooth q := hqSmooth
  have : Surjective q := hqSurj
  let f_amb : (schemeStack ambient.chart.base).toSchPseudofunctor ⟶
      ambient.base.X.toSchPseudofunctor := ambient.chart.toBase
  let g_base : (schemeStack A.base).toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor :=
    A.toBase.vcomp ambient.toBase.left
  let m : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{1, 0} f_amb g_base :=
    (ofPresheafHom π_R.a : (schemeStack T).toSchPseudofunctor ⟶
      Pseudofunctor.ofPresheaf.{1} R.space) ≫ R.bicategoricalEquivalence.hom
  let m₁ : (schemeStack T).toSchPseudofunctor ⟶
      (schemeStack ambient.chart.base).toSchPseudofunctor :=
    m ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} f_amb g_base
  let r : T ⟶ ambient.chart.base := yoneda.preimage (homOfStrongTrans m₁)
  have hr : (schemeStackMap r : (schemeStack T).toSchPseudofunctor ⟶
      (schemeStack ambient.chart.base).toSchPseudofunctor) = m₁ :=
    schemeStackMap_yoneda_preimage m₁
  have hq_map : (schemeStackMap q : (schemeStack T).toSchPseudofunctor ⟶
      (schemeStack A.base).toSchPseudofunctor) =
      (ofPresheafHom π_R.a : (schemeStack T).toSchPseudofunctor ⟶
        Pseudofunctor.ofPresheaf.{1} R.space) ≫ ofPresheafHom R.toBase := by
    apply strongTrans_eq_of_pt
    intro S x
    rw [schemeStackMap_def, yoneda.map_preimage]
    rfl
  let α : @Iso ((schemeStack T).toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp ambient.chart.toBase)
      ((schemeStackMap q).vcomp (A.toBase.vcomp ambient.toBase.left)) :=
    Bicategory.whiskerRightIso (eqToIso hr) f_amb ≪≫
      α_ m (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f_amb g_base) f_amb ≪≫
      Bicategory.whiskerLeftIso m (TauCeti.Stack.twoFiberProduct.iso.{1, 0} f_amb g_base) ≪≫
      (α_ m (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f_amb g_base) g_base).symm ≪≫
      Bicategory.whiskerRightIso
        (α_ (ofPresheafHom π_R.a) R.bicategoricalEquivalence.hom
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f_amb g_base) ≪≫
          Bicategory.whiskerLeftIso (ofPresheafHom π_R.a) R.bicategoricalEquivalenceToBase ≪≫
          eqToIso hq_map.symm)
        g_base
  let Idx := { p : T.affineOpens × ambient.chart.base.affineOpens //
    p.1.val ≤ q ⁻¹ᵁ V.val ∧ p.1.val ≤ r ⁻¹ᵁ p.2.val }
  let Ta : Idx → Scheme.{0} := fun a => pullback (A.family ∣_ V.val) (q.resLE V.val a.1.1.val a.2.1)
  let p : ∀ a : Idx, Ta a ⟶ C_V := fun a =>
    pullback.fst (A.family ∣_ V.val) (q.resLE V.val a.1.1.val a.2.1)
  have : ∀ a : Idx, Flat (p a) := fun a => by
    have : Flat (q.resLE V.val a.1.1.val a.2.1) := by
      change Flat (T.homOfLE a.2.1 ≫ (q ∣_ V.val))
      infer_instance
    change Flat (pullback.fst (A.family ∣_ V.val) (q.resLE V.val a.1.1.val a.2.1))
    infer_instance
  have hcover : ∀ x : C_V, ∃ (a : Idx) (z : Ta a), p a z = x := by
    intro x
    obtain ⟨t, ht⟩ := hqSurj.1 (V.val.ι ((A.family ∣_ V.val) x))
    have htV : t ∈ q ⁻¹ᵁ V.val := by
      change q t ∈ V.val
      rw [ht]
      exact ((A.family ∣_ V.val) x).2
    obtain ⟨W₀, hW₀_aff, hrtW₀, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp ambient.chart.base.isBasis_affineOpens
        (U := ⊤) (x := r t) trivial
    let W : ambient.chart.base.affineOpens := ⟨W₀, hW₀_aff⟩
    have ht_inter : t ∈ (q ⁻¹ᵁ V.val) ⊓ (r ⁻¹ᵁ W.val) := ⟨htV, hrtW₀⟩
    obtain ⟨U₀, hU₀_aff, htU₀, hU₀_sub⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
        (U := (q ⁻¹ᵁ V.val) ⊓ (r ⁻¹ᵁ W.val)) (x := t) ht_inter
    let U_T : T.affineOpens := ⟨U₀, hU₀_aff⟩
    have hV_sub : U_T.val ≤ q ⁻¹ᵁ V.val := le_trans hU₀_sub inf_le_left
    have hW_sub : U_T.val ≤ r ⁻¹ᵁ W.val := le_trans hU₀_sub inf_le_right
    let a : Idx := ⟨(U_T, W), hV_sub, hW_sub⟩
    let tU : U_T.val.toScheme := ⟨t, htU₀⟩
    have hpt : (A.family ∣_ V.val) x = (q.resLE V.val U_T.val hV_sub) tU := by
      apply Subtype.ext
      have h1 : V.val.ι ((q.resLE V.val U_T.val hV_sub) tU) = q t := by
        have hres : q.resLE V.val U_T.val hV_sub ≫ V.val.ι = U_T.val.ι ≫ q := by
          simp [Scheme.Hom.resLE, morphismRestrict_ι]
        exact congrArg (fun k : U_T.val.toScheme ⟶ A.base => k tU) hres
      exact ht.symm.trans h1.symm
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x tU hpt
    exact ⟨a, z, hz⟩
  have hcomp : ∀ a : Idx, (j ∣_ U_C).ker.comap (p a) =
      (C_V.singularLocus Γ(A.base, V)).comap (p a) := fun a =>
    ker_comap_eq_singularLocus_comap_on_overlap ambient A j toZ hsq V q r α
      a.1.1 a.1.2 a.2.1 a.2.2
  exact le_antisymm
    (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection p hcover _ _ fun a =>
      (hcomp a).le)
    (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection p hcover _ _ fun a =>
      (hcomp a).symm.le)

end HodgeAtoms.Stack
