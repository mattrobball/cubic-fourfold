module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeRankOpenInt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.openImmersionBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomGlue

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n

/-- On an empty scheme every object of the derived category is zero. -/
theorem isZero_derivedCategory_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y] (K : DerivedCategory Y.Modules) :
    Limits.IsZero K := by
  have hC (C : CochainComplex Y.Modules ℤ) : Limits.IsZero C := by
    rw [Limits.IsZero.iff_id_eq_zero]
    ext n : 1
    exact (Stacks.AlgebraicGeometry.Scheme.Modules.isZero_of_isEmpty (C.X n)).eq_of_src _ _
  exact (DerivedCategory.Q.map_isZero (hC _)).of_iso (DerivedCategory.Q.objObjPreimageIso K).symm

/-- The derived direct image of a zero object is zero. -/
theorem isZero_derivedPushforward_obj {C P : Scheme.{u}} (i : C ⟶ P) {K : DerivedCategory C.Modules}
    (h : Limits.IsZero K) : Limits.IsZero (R[i].obj K) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  exact ((Scheme.Modules.derivedAdjunction i).homEquiv _ _).symm.injective (h.eq_of_tgt _ _)

/-- The derived pullback of a zero object is zero. -/
theorem isZero_derivedPullback_obj {C P : Scheme.{u}} (i : C ⟶ P) {K : DerivedCategory P.Modules}
    (h : Limits.IsZero K) : Limits.IsZero (L[i].obj K) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  exact ((Scheme.Modules.derivedAdjunction i).homEquiv _ _).injective (h.eq_of_src _ _)

/-- A map out of a composite of two functors factors through an isomorphic functor. -/
theorem eq_hom_app_comp_inv_app_comp {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (e : F ⋙ G ≅ H) (X : C) {Z : E}
    (f : G.obj (F.obj X) ⟶ Z) : f = e.hom.app X ≫ e.inv.app X ≫ f :=
  (e.hom_inv_id_app_assoc X f).symm

/-- The derived direct image along a morphism vanishes on an open whose preimage is empty. -/
theorem isZero_derivedPullback_derivedPushforward_of_isPullback {C P X Y : Scheme.{u}} (i : C ⟶ P)
    (a : X ⟶ P) (i' : Y ⟶ X) (k : Y ⟶ C) [IsOpenImmersion a] [IsEmpty Y] (sq : IsPullback k i' i a)
    (K : DerivedCategory C.Modules) : Limits.IsZero (L[a].obj (R[i].obj K)) := by
  have h1 := isIso_derivedPushforwardBaseChange_of_isOpenImmersion i i' a k sq K
  have h2 : Limits.IsZero (R[i'].obj (L[k].obj K)) :=
    isZero_derivedPushforward_obj i' (isZero_derivedCategory_of_isEmpty _)
  exact h2.of_iso (@asIso _ _ _ _ ((derivedPushforwardBaseChange i i' a k ⟨sq.w⟩).app K) h1)

/-- The derived direct image along a morphism vanishes on an open that does not meet its image. -/
theorem isZero_derivedPullback_derivedPushforward_of_disjoint {C P X : Scheme.{u}} (i : C ⟶ P)
    (a : X ⟶ P) [IsOpenImmersion a] (h : ∀ y : C, i y ∉ Set.range a) (K : DerivedCategory C.Modules) :
    Limits.IsZero (L[a].obj (R[i].obj K)) := by
  have : IsEmpty (Limits.pullback i a : Scheme.{u}) := by
    constructor
    intro z
    refine h (Limits.pullback.fst i a z) ⟨Limits.pullback.snd i a z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Limits.pullback.condition, Scheme.Hom.comp_apply]
  exact isZero_derivedPullback_derivedPushforward_of_isPullback i a _ _
    (IsPullback.of_hasPullback i a) K

/-- Maps out of a derived direct image along a closed immersion that are determined on affine charts
covering the closed subscheme come from one map on the whole scheme. -/
theorem exists_derivedHom_of_closed_charts {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i]
    (K : DerivedCategory C.Modules) (L : DerivedCategory P.Modules)
    (Q : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), (L[a].obj (R[i].obj K) ⟶ L[a].obj L) → Prop)
    (hQ : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P) τ, Q a τ → IsOpenImmersion a)
    (huniq : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P) τ τ', Q a τ → Q a τ' → τ = τ')
    (hres : ∀ {A A' : CommRingCat.{u}} (a : Spec A ⟶ P) (j : Spec A' ⟶ Spec A) [IsOpenImmersion j]
      τ τ', Q a τ → L[j].map τ ≫ (Scheme.Modules.derivedPullbackComp j a).hom.app L =
        (Scheme.Modules.derivedPullbackComp j a).hom.app (R[i].obj K) ≫ τ' → Q (j ≫ a) τ')
    (hExt : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P) τ, Q a τ → ∀ n : ℤ, n < 0 →
      Subsingleton (ShiftedHom (L[a].obj (R[i].obj K)) (L[a].obj L) n))
    (hcov : ∀ y : C, ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P) (τ : _) (z : Spec A), Q a τ ∧ a z = i y) :
    ∃ κ : R[i].obj K ⟶ L, ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P) τ, Q a τ → L[a].map κ = τ := by
  classical
  have hz {A : CommRingCat.{u}} (a : Spec A ⟶ P) (ho : IsOpenImmersion a)
      (h : ∀ y : C, i y ∉ Set.range a) : Limits.IsZero (L[a].obj (R[i].obj K)) :=
    isZero_derivedPullback_derivedPushforward_of_disjoint i a h K
  refine (exists_derivedHom_of_affine_cover (R[i].obj K) L
    (fun a => IsOpenImmersion a ∧ ((∀ y : C, i y ∉ Set.range a) ∨ ∃ τ, Q a τ))
    (fun a h => h.1) (fun p => ?_) (fun a j _ h => ?_) (fun a h n hn => ?_)
    (fun a h => if h' : ∃ τ, Q a τ then h'.choose else 0) (fun a j _ h => ?_)).imp fun κ hκ A a τ h => ?_
  · by_cases hp : p ∈ Set.range i
    · obtain ⟨y, rfl⟩ := hp
      obtain ⟨A, a, τ, z, h, hz⟩ := hcov y
      exact ⟨A, a, z, ⟨hQ a τ h, Or.inr ⟨τ, h⟩⟩, hz⟩
    · obtain ⟨_, ⟨U, hU, rfl⟩, hpU, hUV⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
        (show p ∈ (Set.range i)ᶜ from hp) i.isClosedEmbedding.isClosed_range.isOpen_compl
      replace hU : IsAffineOpen U := hU
      have hr : Set.range hU.fromSpec = U := hU.range_fromSpec
      obtain ⟨z, hz⟩ : p ∈ Set.range hU.fromSpec := hr ▸ hpU
      exact ⟨_, hU.fromSpec, z, ⟨inferInstance, Or.inl fun y hy => hUV (hr ▸ hy) ⟨y, rfl⟩⟩, hz⟩
  · obtain ⟨ho, h⟩ := h
    refine ⟨inferInstance, h.imp (fun h y hy => h y ?_) fun ⟨τ, h⟩ => ?_⟩
    · obtain ⟨z, hz⟩ := hy
      exact ⟨j z, by rw [← hz, Scheme.Hom.comp_apply]⟩
    · exact ⟨_, hres a j τ ((Scheme.Modules.derivedPullbackComp j a).inv.app _ ≫ L[j].map τ ≫
        (Scheme.Modules.derivedPullbackComp j a).hom.app L) h (eq_hom_app_comp_inv_app_comp (Scheme.Modules.derivedPullbackComp j a) _ _)⟩
  · obtain ⟨ho, h | ⟨τ, h⟩⟩ := h
    · exact ⟨fun x y => (hz a ho h).eq_of_src x y⟩
    · exact hExt a τ h n hn
  · obtain ⟨ho, h⟩ := h
    by_cases h' : ∃ τ, Q a τ
    · have h1 := hres a j h'.choose ((Scheme.Modules.derivedPullbackComp j a).inv.app _ ≫
        L[j].map h'.choose ≫ (Scheme.Modules.derivedPullbackComp j a).hom.app L) h'.choose_spec
          (eq_hom_app_comp_inv_app_comp (Scheme.Modules.derivedPullbackComp j a) _ _)
      have h2 : ∃ τ, Q (j ≫ a) τ := ⟨_, h1⟩
      rw [dite_eq_left h', dite_eq_left h2, huniq _ _ _ h2.choose_spec h1]
      exact (eq_hom_app_comp_inv_app_comp (Scheme.Modules.derivedPullbackComp j a) _ _)
    · have h3 := h.resolve_right h'
      exact (isZero_derivedPullback_obj j (hz a ho h3)).eq_of_src _ _
  · have h' : ∃ τ, Q a τ := ⟨τ, h⟩
    refine (hκ a ⟨hQ a τ h, Or.inr h'⟩).trans ?_
    rw [dite_eq_left h']
    exact huniq a _ _ h'.choose_spec h

end HodgeAtoms
