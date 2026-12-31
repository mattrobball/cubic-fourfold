module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.matrixRule.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.scaling.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api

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

/-- The diagram chase for changing both frames in the trace equation. -/
theorem traceEquation_scale {𝒟 : Type*} [Category 𝒟] {X₀ X₁ Z Z' W : 𝒟} (η : X₀ ⟶ X₁)
    (m₀ m : Z ⟶ X₁) (ρ : X₁ ⟶ X₁) (α : X₀ ⟶ X₀) (τ : Z ⟶ Z') (p₀ p : Z' ⟶ W) (w : W ⟶ W)
    (N₀ N : X₀ ⟶ W) [IsIso m₀] (hρ : IsIso ρ) (hα' : IsIso α) (hm : m = m₀ ≫ ρ) (hp : p = p₀ ≫ w)
    (hα : α ≫ η = η ≫ ρ) (hN : α ≫ N = N₀ ≫ w)
    (H : η ≫ inv m₀ ≫ τ ≫ p₀ = N₀) : ∃ _ : IsIso m, η ≫ inv m ≫ τ ≫ p = N := by
  subst hm hp
  refine ⟨inferInstance, ?_⟩
  rw [← cancel_epi α, hN, ← H, reassoc_of% hα]
  simp only [IsIso.inv_comp, Category.assoc, IsIso.hom_inv_id_assoc]

/-- The diagram chase for `isSchemeAffineKoszulModelMap_map_comp`. -/
theorem modelMap_chase_left {ℳ 𝒟 𝒟' : Type*} [Category ℳ] [Category 𝒟] [Category 𝒟'] {S : ℳ ⥤ 𝒟}
    {S' : ℳ ⥤ 𝒟'} (F : 𝒟 ⥤ 𝒟') (e : S' ⟶ S ⋙ F) {B B' : ℳ} {Y : 𝒟} {Z : 𝒟'} (f : B ⟶ B') (σ : S.obj B' ⟶ Y)
    (z : F.obj Y ⟶ Z) :
    S'.map f ≫ e.app B' ≫ F.map σ ≫ z = e.app B ≫ F.map (S.map f ≫ σ) ≫ z := by
  have := e.naturality f
  simp only [Functor.comp_map] at this
  rw [reassoc_of% this, Functor.map_comp, Category.assoc]

/-- The diagram chase for `isSchemeAffineKoszulModelMap_comp_map`. -/
theorem modelMap_chase_right {ℳ 𝒟 𝒟' : Type*} [Category ℳ] [Category 𝒟] [Category 𝒟'] {S : ℳ ⥤ 𝒟}
    {S' : ℳ ⥤ 𝒟'} (F : 𝒟 ⥤ 𝒟') (e : S ⋙ F ⟶ S') {B B' : ℳ} {Y : 𝒟} {Z : 𝒟'} (f : B ⟶ B') (σ : Y ⟶ S.obj B)
    (z : Z ⟶ F.obj Y) :
    (z ≫ F.map σ ≫ e.app B) ≫ S'.map f = z ≫ F.map (σ ≫ S.map f) ≫ e.app B' := by
  have := e.naturality f
  simp only [Functor.comp_map] at this
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, ← this]


/-- Objects that depend only on the ideal are equal for equal ideals. -/
theorem koszulTraceObjects_eq {A : Type u} [CommRing A] (I₀ I : Ideal A) (h : I₀ = I) :
    (D[Spec (CommRingCat.of A), -1]).obj ((tilde.functor (CommRingCat.of A)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ I₀)))) =
      (D[Spec (CommRingCat.of A), -1]).obj ((tilde.functor (CommRingCat.of A)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ I)))) ∧
    R[Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I₀))].obj ((D[Spec (CommRingCat.of (A ⧸ I₀)), -1]).obj
        (tilde (ModuleCat.of (A ⧸ I₀) (ULift.{u} (A ⧸ I₀))))) =
      R[Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))].obj ((D[Spec (CommRingCat.of (A ⧸ I)), -1]).obj
        (tilde (ModuleCat.of (A ⧸ I) (ULift.{u} (A ⧸ I))))) := by
  subst h
  exact ⟨rfl, rfl⟩

/-- The structure-sheaf comparison depends on the regular sequence only through its ideal. -/
theorem isSchemeAffineKoszulEta_heq {A : Type u} [CommRing A] {c : ℕ} (r₀ r : Fin c → A)
    (h : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))) = (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) :
    HEq (isSchemeAffineKoszulEta r₀) (isSchemeAffineKoszulEta r) := by
  have key : ∀ (I₀ I : Ideal A), I₀ = I → HEq (let B := A ⧸ I₀
      let X := Spec (CommRingCat.of A)
      let Y := Spec (CommRingCat.of B)
      let q := CommRingCat.ofHom (Ideal.Quotient.mk I₀)
      let i' := Spec.map q
      let L' := ModuleCat.of B (ULift.{u} B)
      let B' := ModuleCat.of A (ULift.{u} B)
      let F := tilde.functor (CommRingCat.of A)
      ((D[X, -1]).map (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward q L').hom ≫
        DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex (pushforward i')
            (ComplexShape.up ℤ) (-1)).app (tilde L')).inv) ≫
        β[i'].app ((K[Y, -1]).obj (tilde L')) :
          (D[X, -1]).obj (F.obj B') ⟶ R[i'].obj ((D[Y, -1]).obj (tilde L'))))
    (let B := A ⧸ I
      let X := Spec (CommRingCat.of A)
      let Y := Spec (CommRingCat.of B)
      let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
      let i' := Spec.map q
      let L' := ModuleCat.of B (ULift.{u} B)
      let B' := ModuleCat.of A (ULift.{u} B)
      let F := tilde.functor (CommRingCat.of A)
      ((D[X, -1]).map (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward q L').hom ≫
        DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex (pushforward i')
            (ComplexShape.up ℤ) (-1)).app (tilde L')).inv) ≫
        β[i'].app ((K[Y, -1]).obj (tilde L')) :
          (D[X, -1]).obj (F.obj B') ⟶ R[i'].obj ((D[Y, -1]).obj (tilde L')))) := by
    rintro I₀ I rfl
    rfl
  exact key _ _ h

/-- The base-change map of the affine Koszul trace condition in terms of the ideal. -/
theorem isSchemeAffineBaseChangeMap_heq_ideal
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r : Fin c → A) (a : Spec (CommRingCat.of A) ⟶ P) (I : Ideal A)
    (h : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) = I)
    (k₀ : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C) (k : Spec (CommRingCat.of (A ⧸ I)) ⟶ C) (hk : HEq k₀ k)
    (sq₀ : IsPullback k₀ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) i a)
    (ℓ₀ : (pullback k₀).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of (A ⧸ I))
      (ModuleCat.of (A ⧸ I) (ULift.{u} (A ⧸ I)))) (hℓ : HEq ℓ₀ ℓ) :
    HEq (isSchemeAffineBaseChangeMap i L r a k₀ sq₀ ℓ₀)
      ((derivedPushforwardBaseChange i (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) a k
        ⟨sq.w⟩).app ((D[C, -1]).obj L) ≫
        R[Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))].map (isSchemeAffinePullSingle k (-1) ℓ)) := by
  subst h
  obtain rfl := eq_of_heq hk
  obtain rfl := eq_of_heq hℓ
  exact (heq_of_eq (isSchemeAffineBaseChangeMap_eq i L r a k₀ sq₀ ℓ₀)).trans
    (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)

/-- The base-change map depends on the regular sequence only through its ideal. -/
theorem isSchemeAffineBaseChangeMap_heq
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r₀ r : Fin c → A)
    (h : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))) = (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
    (a : Spec (CommRingCat.of A) ⟶ P)
    (k₀ : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))) ⟶ C)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C) (hk : HEq k₀ k)
    (sq₀ : IsPullback k₀ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))))) i a)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ₀ : (pullback k₀).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))))))
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) (hℓ : HEq ℓ₀ ℓ) :
    HEq (isSchemeAffineBaseChangeMap i L r₀ a k₀ sq₀ ℓ₀) (isSchemeAffineBaseChangeMap i L r a k sq ℓ) := by
  exact (isSchemeAffineBaseChangeMap_heq_ideal i L r₀ a _ h k₀ k hk sq₀ sq ℓ₀ ℓ hℓ).trans
    (isSchemeAffineBaseChangeMap_heq_ideal i L r a _ rfl k k HEq.rfl sq sq ℓ ℓ HEq.rfl).symm

/-- The model map depends on the regular sequence only through its ideal. -/
theorem isSchemeAffineKoszulModelMap_heq {A : Type u} [CommRing A] {c : ℕ} (r₀ r : Fin c → A)
    (h : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))) = (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A)) :
    HEq (isSchemeAffineKoszulModelMap A r₀ σ) (isSchemeAffineKoszulModelMap A r
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map (koszulQuotientMap h.ge) ≫ σ)) := by
  have hq : ∀ (I : Ideal A) (h : I ≤ I), koszulQuotientMap h = 𝟙 (ModuleCat.of A (ULift.{u} (A ⧸ I))) := by
    intro I h
    ext ⟨x⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  revert σ
  unfold isSchemeAffineKoszulModelMap
  revert h
  generalize (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))) = I₀
  generalize (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) = I
  rintro rfl σ
  rw [hq, CategoryTheory.Functor.map_id, Category.id_comp]

/-- A trace equation moves along equal pieces. -/
theorem traceEquation_heq {𝒟 : Type*} [Category 𝒟] {X₀ X₀' X₁ X₁' Z W : 𝒟} (hX₀ : X₀ = X₀')
    (hX₁ : X₁ = X₁') {η : X₀ ⟶ X₁} {η' : X₀' ⟶ X₁'} (hη : HEq η η') {m : Z ⟶ X₁} {m' : Z ⟶ X₁'}
    (hm : HEq m m') (g : Z ⟶ W) {N : X₀ ⟶ W} {N' : X₀' ⟶ W} (hN : HEq N N') (hi : IsIso m)
    (H : η ≫ inv m ≫ g = N) : ∃ _ : IsIso m', η' ≫ inv m' ≫ g = N' := by
  subst hX₀ hX₁
  obtain rfl := eq_of_heq hη
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hN
  exact ⟨hi, H⟩


/-- Two regular sequences with the same ideal: the affine Koszul trace equation for the first is the
equation for the second, with the model map transported along the equality of the quotients. -/
theorem koszulTraceEquation_transport
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r₀ r : Fin c → A)
    (h : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))) = (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
    (a : Spec (CommRingCat.of A) ⟶ P)
    (k₀ : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))) ⟶ C)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C) (hk : HEq k₀ k)
    (sq₀ : IsPullback k₀ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))))) i a)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ₀ : (pullback k₀).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))))))
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) (hℓ : HEq ℓ₀ ℓ)
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (τ : L[a].obj (R[i].obj ((D[C, -1]).obj L)) ⟶ L[a].obj ((D[P, -1 - c]).obj T))
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A))
    (hm : IsIso (isSchemeAffineBaseChangeMap i L r₀ a k₀ sq₀ ℓ₀))
    (H : isSchemeAffineKoszulEta r₀ ≫ inv (isSchemeAffineBaseChangeMap i L r₀ a k₀ sq₀ ℓ₀) ≫
      τ ≫ isSchemeAffinePullSingle a (-1 - c) t = isSchemeAffineKoszulModelMap A r₀ σ) :
    ∃ _ : IsIso (isSchemeAffineBaseChangeMap i L r a k sq ℓ),
      isSchemeAffineKoszulEta r ≫ inv (isSchemeAffineBaseChangeMap i L r a k sq ℓ) ≫
        τ ≫ isSchemeAffinePullSingle a (-1 - c) t = isSchemeAffineKoszulModelMap A r
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map (koszulQuotientMap h.ge) ≫ σ) := by
  obtain ⟨h0, h1⟩ := koszulTraceObjects_eq _ _ h
  exact traceEquation_heq h0 h1 (isSchemeAffineKoszulEta_heq r₀ r h)
    (isSchemeAffineBaseChangeMap_heq i L r₀ r h a k₀ k hk sq₀ sq ℓ₀ ℓ hℓ) _
    (isSchemeAffineKoszulModelMap_heq r₀ r h σ) hm H

/-- The one-term pullback map for a frame followed by an isomorphism. -/
theorem isSchemeAffinePullSingle_trans {V W : Scheme.{u}} (j : V ⟶ W) (n : ℤ)
    {M : W.Modules} {N N' : V.Modules} (e : (pullback j).obj M ≅ N) (θ : N ≅ N') :
    isSchemeAffinePullSingle j n (e ≪≫ θ) =
      isSchemeAffinePullSingle j n e ≫ (D[V, n]).map θ.hom := by
  have h : (D[V, n]).map θ.hom = DerivedCategory.Q.map ((K[V, n]).map θ.hom) := rfl
  rw [isSchemeAffinePullSingle_eq, isSchemeAffinePullSingle_eq, h, Category.assoc,
    ← Functor.map_comp, Category.assoc, ← Functor.map_comp, Iso.trans_hom]


/-- The base-change map for a frame followed by an isomorphism. -/
theorem isSchemeAffineBaseChangeMap_trans
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (θ : tilde (R := CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
        (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ≅
      tilde (R := CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
        (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) :
    isSchemeAffineBaseChangeMap i L r a k sq (ℓ ≪≫ θ) =
      isSchemeAffineBaseChangeMap i L r a k sq ℓ ≫
        R[Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))].map
          ((D[Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), -1]).map θ.hom) := by
  unfold isSchemeAffineBaseChangeMap
  rw [isSchemeAffinePullSingle_trans, Functor.map_comp, Category.assoc]

/-- The map of sheaves attached to a map between one-term complexes of modules is compatible with maps
of the source module. -/
theorem isSchemeAffineKoszulModelMap_map_comp (A : Type u) [CommRing A] {c : ℕ} (r : Fin c → A)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A))
    (f : ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) :
    (D[Spec (CommRingCat.of A), -1]).map ((tilde.functor (CommRingCat.of A)).map f) ≫
        isSchemeAffineKoszulModelMap A r σ =
      isSchemeAffineKoszulModelMap A r
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map f ≫ σ) := by
  unfold isSchemeAffineKoszulModelMap
  let F := tilde.functor (CommRingCat.of A)
  let _ : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  let _ : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  let _ : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  let _ : Limits.PreservesFiniteColimits F := inferInstance
  exact modelMap_chase_left F.mapDerivedCategory (F.mapDerivedCategorySingleFunctor (-1)).inv f σ
    ((F.mapDerivedCategorySingleFunctor (-1 - c)).hom.app (ModuleCat.of A A))

/-- The map of sheaves attached to a map between one-term complexes of modules is compatible with maps
of the target module. -/
theorem isSchemeAffineKoszulModelMap_comp_map (A : Type u) [CommRing A] {c : ℕ} (r : Fin c → A)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A))
    (f : ModuleCat.of A A ⟶ ModuleCat.of A A) :
    isSchemeAffineKoszulModelMap A r σ ≫
        (D[Spec (CommRingCat.of A), -1 - c]).map ((tilde.functor (CommRingCat.of A)).map f) =
      isSchemeAffineKoszulModelMap A r
        (σ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).map f) := by
  unfold isSchemeAffineKoszulModelMap
  let F := tilde.functor (CommRingCat.of A)
  let _ : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  let _ : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  let _ : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  let _ : Limits.PreservesFiniteColimits F := inferInstance
  exact modelMap_chase_right F.mapDerivedCategory (F.mapDerivedCategorySingleFunctor (-1 - c)).hom f σ
    ((F.mapDerivedCategorySingleFunctor (-1)).inv.app (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))

/-- The affine Koszul trace condition for a map on a chart does not depend on the regular sequence and
the frames: if `r = r₀ ∘ G` generates the same ideal, the frame of the target is multiplied by `y` and
the frame of the source by `y * det G`, then the condition for `r₀` gives the condition for `r`. -/
theorem IsSchemeAffineKoszulMap.frameChange
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r₀ r : Fin c → A)
    (h : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))) = (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
    (G : (Fin c → A) →ₗ[A] (Fin c → A))
    (hG : (dotProductEquiv A (Fin c) r₀) ∘ₗ G = dotProductEquiv A (Fin c) r)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (a : Spec (CommRingCat.of A) ⟶ P)
    (k₀ : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))) ⟶ C)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C) (hk : HEq k₀ k)
    (sq₀ : IsPullback k₀ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))))) i a)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ₀ : (pullback k₀).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))))))
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) (hℓ : HEq ℓ₀ ℓ)
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (y : A) (ψ : ModuleCat.of A A ≅ ModuleCat.of A A) (hψ : ψ.hom = y • 𝟙 _)
    (θ : ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ≅
      ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (hθ : θ.hom = Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (y * LinearMap.det G) • 𝟙 _)
    (τ : L[a].obj (R[i].obj ((D[C, -1]).obj L)) ⟶ L[a].obj ((D[P, -1 - c]).obj T))
    (H : IsSchemeAffineKoszulMap i L T r₀ a k₀ sq₀ ℓ₀ t τ) :
    IsSchemeAffineKoszulMap i L T r a k sq
      (ℓ ≪≫ (tilde.functor (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).mapIso θ)
      (t ≪≫ (tilde.functor (CommRingCat.of A)).mapIso ψ) τ := by
  obtain ⟨hm, σ₀, hσ₀, H⟩ := H
  obtain ⟨σ, hσ, -⟩ := IsKoszulTopEvaluation.existsUnique r hreg (ModuleCat.of A A)
    ((-1 : A) ^ (c * (c - 1) / 2))
  obtain ⟨hm', H'⟩ := koszulTraceEquation_transport i L T r₀ r h a k₀ k hk sq₀ sq ℓ₀ ℓ hℓ t τ σ₀ hm H
  let θ' : ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ≅ ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) :=
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).mapIso θ
  have hθ' : θ'.hom = (y * LinearMap.det G) • 𝟙 _ := by
    refine ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).congr_map hθ).trans ?_
    rfl
  have hs := hσ₀.frameChange r₀ r G hG hreg h.ge _ _ y σ₀ σ hσ
  have hρ : IsIso (R[Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))].map ((D[Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), -1]).map ((tilde.functor (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).map θ.hom))) :=
    (R[Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))].mapIso ((D[Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), -1]).mapIso ((tilde.functor (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).mapIso θ))).isIso_hom
  have hα : IsIso ((D[Spec (CommRingCat.of A), -1]).map ((tilde.functor (CommRingCat.of A)).map θ'.hom)) :=
    ((D[Spec (CommRingCat.of A), -1]).mapIso ((tilde.functor (CommRingCat.of A)).mapIso θ')).isIso_hom
  have hN : (D[Spec (CommRingCat.of A), -1]).map ((tilde.functor (CommRingCat.of A)).map θ'.hom) ≫
      isSchemeAffineKoszulModelMap A r σ =
    isSchemeAffineKoszulModelMap A r
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map (koszulQuotientMap h.ge) ≫ σ₀) ≫
      (D[Spec (CommRingCat.of A), -1 - c]).map ((tilde.functor (CommRingCat.of A)).map ψ.hom) := by
    refine (isSchemeAffineKoszulModelMap_map_comp A r σ θ'.hom).trans
      (Eq.trans ?_ (isSchemeAffineKoszulModelMap_comp_map A r _ ψ.hom).symm)
    rw [hθ', hψ]
    exact congrArg _ hs
  obtain ⟨hm'', H''⟩ := traceEquation_scale (isSchemeAffineKoszulEta r)
    (isSchemeAffineBaseChangeMap i L r a k sq ℓ)
    (isSchemeAffineBaseChangeMap i L r a k sq
      (ℓ ≪≫ (tilde.functor (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).mapIso θ))
    (R[Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))].map
      ((D[Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), -1]).map
        ((tilde.functor (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).map θ.hom)))
    ((D[Spec (CommRingCat.of A), -1]).map ((tilde.functor (CommRingCat.of A)).map θ'.hom)) τ
    (isSchemeAffinePullSingle a (-1 - c) t)
    (isSchemeAffinePullSingle a (-1 - c) (t ≪≫ (tilde.functor (CommRingCat.of A)).mapIso ψ))
    ((D[Spec (CommRingCat.of A), -1 - c]).map ((tilde.functor (CommRingCat.of A)).map ψ.hom))
    _ (isSchemeAffineKoszulModelMap A r σ) hρ hα
    (isSchemeAffineBaseChangeMap_trans i L r a k sq ℓ _)
    (isSchemeAffinePullSingle_trans a (-1 - c) t _)
    (isSchemeAffineKoszulEta_natural r θ.hom).symm
    hN H'
  exact ⟨hm'', σ, hσ, H''⟩

end HodgeAtoms
