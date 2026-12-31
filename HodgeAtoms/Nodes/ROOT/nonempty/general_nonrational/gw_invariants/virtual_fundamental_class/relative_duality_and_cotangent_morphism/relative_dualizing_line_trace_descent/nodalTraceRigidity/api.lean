module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Matrix.Dual
public import TauCeti.RingTheory.KoszulComplex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap
public import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.api
public import StacksFrontier.Homology.PseudoCoherentRelative.TildeExact
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import StacksFrontier.AlgebraicGeometry.Chow.VirtualNormalClass.ConeNaturality

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange derivedPullbackStructureSheafIso derivedPullbackSquareIso derivedStructureSheaf pullback pushforward)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance 2000] HasDerivedCategory.standard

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

/-- The second clause of the projective-space normalization: the trace map is bijective on
quasi-coherent test complexes. -/
theorem IsProjectiveSpaceNormalizedTrace.bijective
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    let S := Spec (CommRingCat.of R)
    let A := homogeneousSubmodule R M
    let P := Proj A
    let p := projToSpec R M
    let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
    ∀ (τ : (Stacks.Duality.derivedPushforward p).obj W ⟶ derivedStructureSheaf S),
      IsProjectiveSpaceNormalizedTrace n b τ →
      ∀ K : DerivedCategory P.Modules,
        (∀ j : ℤ, ((DerivedCategory.homologyFunctor P.Modules j).obj K).IsQuasicoherent) →
        Function.Bijective (fun a : K ⟶ W =>
          (Stacks.Duality.derivedPushforward p).map a ≫ τ) := by
  intro S A P p T W τ h K hK
  exact h.2.1 K hK

/-- Unpacking the Koszul top evaluation condition. -/
theorem IsKoszulTopEvaluation.elim
    (A : Type u) [CommRing A] {c : ℕ}
    (r : Fin c → A) (T : ModuleCat.{u} A) (t : T)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T)
    (h : IsKoszulTopEvaluation A r T t σ) :
    let φ := dotProductEquiv A (Fin c) r
    let B := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φ)))
    let e := ComplexShape.embeddingDownNat
    let K := TauCeti.koszulComplex φ
    let K' := K.extend e
    let α := e.extendFunctor (ModuleCat.{u} A) |>.map
      (koszulAugmentationChainMap A (Fin c → A) φ)
    let β := HomologicalComplex.extendSingleIso e B 0 0 rfl
    let k : ℤ := -(c : ℤ)
    let D := DerivedCategory (ModuleCat.{u} A)
    let s := DerivedCategory.singleFunctors (ModuleCat.{u} A)
    let shift := shiftFunctor D (1 : ℤ)
    let b := (s.shiftIso 1 (-1) 0 (by omega)).hom.app B
    let t' := (s.shiftIso 1 (-1 - c) k (by dsimp [k]; omega)).hom.app T
    let γ := K.extendXIso e (i := c) (i' := k) rfl
    let T' := (CochainComplex.singleFunctor (ModuleCat.{u} A) k).obj T
    ∃ q : K' ⟶ T',
      (γ.inv ≫ q.f k ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k T).hom)
          (exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1)) = t ∧
      IsIso (DerivedCategory.Q.map (α ≫ β.hom)) ∧
      shift.map (DerivedCategory.Q.map (α ≫ β.hom)) ≫ b ≫ σ =
        shift.map (DerivedCategory.Q.map q) ≫ t' := by
  exact h

section
set_option backward.isDefEq.respectTransparency false

/-- Naturality of the affine restriction-of-scalars / tilde pushforward comparison. -/
theorem tildeRestrictScalarsIsoPushforward_natural
    {R0 S0 : CommRingCat.{u}} (φ : R0 ⟶ S0)
    {M N : ModuleCat.{u} S0} (f : M ⟶ N) :
    (tilde.functor R0).map ((ModuleCat.restrictScalars φ.hom).map f) ≫
        (tildeRestrictScalarsIsoPushforward φ N).hom =
      (tildeRestrictScalarsIsoPushforward φ M).hom ≫
        (Scheme.Modules.pushforward (Spec.map φ)).map ((tilde.functor S0).map f) := by
  apply TauCeti.AlgebraicGeometry.tilde_hom_ext
  intro m
  simp only [tilde.functor_map]
  erw [Scheme.Modules.Hom.comp_val_app_apply, Scheme.Modules.Hom.comp_val_app_apply]
  erw [tilde_map_val_app_toOpen (R := R0)
    ((ModuleCat.restrictScalars φ.hom).map f) ⊤ m]
  erw [tildeRestrictScalarsIsoPushforward_hom_toOpen φ N
    (((ModuleCat.restrictScalars φ.hom).map f) m)]
  erw [Stacks.AlgebraicGeometry.Scheme.Modules.pushforward_map_val_app_apply
    (Spec.map φ) (tilde.map f) ⊤
    (((tildeRestrictScalarsIsoPushforward φ M).hom.val.app (.op ⊤))
      ((ConcreteCategory.hom (tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj M) ⊤)) m))]
  erw [tildeRestrictScalarsIsoPushforward_hom_toOpen φ M m]
  erw [tilde_map_val_app_toOpen (R := S0) f ⊤ m]
  rfl

end

/-- Unfolding of the affine pullback map on a one-term complex. -/
theorem isSchemeAffinePullSingle_eq
    {V W : Scheme.{u}} (j : V ⟶ W) (n : ℤ)
    {M : W.Modules} {N : V.Modules} (e : (Scheme.Modules.pullback j).obj M ≅ N) :
    isSchemeAffinePullSingle j n e =
      α[j].app ((K[W, n]).obj M) ≫
        DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback j)
            (ComplexShape.up ℤ) n).app M).hom ≫ (K[V, n]).map e.hom) := by
  rfl

/-- Unfolding of the affine structure-sheaf comparison. -/
theorem isSchemeAffineKoszulEta_eq {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let X := Spec (CommRingCat.of A)
    let Y := Spec (CommRingCat.of B)
    let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let i' := Spec.map q
    let L' := ModuleCat.of B (ULift.{u} B)
    let B' := ModuleCat.of A (ULift.{u} B)
    let F := tilde.functor (CommRingCat.of A)
    isSchemeAffineKoszulEta r =
      (D[X, -1]).map (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward q L').hom ≫
        DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex
            (Scheme.Modules.pushforward i') (ComplexShape.up ℤ) (-1)).app (tilde L')).inv) ≫
        β[i'].app ((K[Y, -1]).obj (tilde L')) := by
  intro I B X Y q i' L' B' F
  rfl

/-- Naturality of the affine pullback map on a one-term complex. -/
theorem isSchemeAffinePullSingle_natural
    {V W : Scheme.{u}} (j : V ⟶ W) (n : ℤ)
    {M : W.Modules} {N : V.Modules} (e : (Scheme.Modules.pullback j).obj M ≅ N)
    (w : M ⟶ M) (u : N ⟶ N)
    (hu : (Scheme.Modules.pullback j).map w ≫ e.hom = e.hom ≫ u) :
    isSchemeAffinePullSingle j n e ≫
        (D[V, n]).map u =
      L[j].map ((D[W, n]).map w) ≫
        isSchemeAffinePullSingle j n e := by
  let KW := (K[W, n]).obj M
  let KV := (K[V, n]).obj N
  let sIso := HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback j)
    (ComplexShape.up ℤ) n
  let smap := sIso.hom.app M
  let fm := ((Scheme.Modules.pullback j).mapHomologicalComplex (ComplexShape.up ℤ)).map ((K[W, n]).map w)
  let gu := (K[V, n]).map ((Scheme.Modules.pullback j).map w)
  let ev := (K[V, n]).map e.hom
  let uu := (K[V, n]).map u
  have hnat_s : fm ≫ smap = smap ≫ gu := by
    simpa [fm, gu, smap, sIso] using
      (sIso.hom.naturality w)
  have hnat_α : L[j].map (DerivedCategory.Q.map ((K[W, n]).map w)) ≫
      α[j].app KW = α[j].app KW ≫ DerivedCategory.Q.map fm := by
    simpa [fm, KW] using α[j].naturality ((K[W, n]).map w)
  have hcomp_chain : (smap ≫ ev) ≫ uu = fm ≫ (smap ≫ ev) := by
    have heu : e.hom ≫ u = (Scheme.Modules.pullback j).map w ≫ e.hom := hu.symm
    have h1 : ev ≫ uu = gu ≫ ev := by
      simpa [ev, uu, gu] using
        congrArg (K[V, n]).map heu
    calc
      (smap ≫ ev) ≫ uu = smap ≫ (ev ≫ uu) := Category.assoc _ _ _
      _ = smap ≫ (gu ≫ ev) := by rw [h1]
      _ = (smap ≫ gu) ≫ ev := (Category.assoc _ _ _).symm
      _ = (fm ≫ smap) ≫ ev := by rw [← hnat_s]
      _ = fm ≫ (smap ≫ ev) := Category.assoc _ _ _
  have huD : (D[V, n]).map u = DerivedCategory.Q.map uu :=
    (DerivedCategory.Q_map_single_map (C := Scheme.Modules V) n u).symm
  have hwD : (D[W, n]).map w = DerivedCategory.Q.map ((K[W, n]).map w) :=
    (DerivedCategory.Q_map_single_map (C := Scheme.Modules W) n w).symm
  rw [huD, hwD]
  rw [isSchemeAffinePullSingle_eq]
  calc
    (α[j].app ((K[W, n]).obj M) ≫ DerivedCategory.Q.map (smap ≫ ev)) ≫
        DerivedCategory.Q.map uu =
      α[j].app ((K[W, n]).obj M) ≫
        (DerivedCategory.Q.map (smap ≫ ev) ≫ DerivedCategory.Q.map uu) :=
      Category.assoc _ _ _
    _ = α[j].app ((K[W, n]).obj M) ≫
        DerivedCategory.Q.map ((smap ≫ ev) ≫ uu) := by
      rw [← Functor.map_comp]
    _ = α[j].app ((K[W, n]).obj M) ≫
        DerivedCategory.Q.map (fm ≫ (smap ≫ ev)) := by
      rw [hcomp_chain]
    _ = α[j].app ((K[W, n]).obj M) ≫
        (DerivedCategory.Q.map fm ≫ DerivedCategory.Q.map (smap ≫ ev)) := by
      rw [Functor.map_comp]
    _ = (α[j].app ((K[W, n]).obj M) ≫ DerivedCategory.Q.map fm) ≫
        DerivedCategory.Q.map (smap ≫ ev) :=
      (Category.assoc _ _ _).symm
    _ = (L[j].map (DerivedCategory.Q.map ((K[W, n]).map w)) ≫
        α[j].app ((K[W, n]).obj M)) ≫ DerivedCategory.Q.map (smap ≫ ev) := by
      rw [hnat_α]
    _ = L[j].map (DerivedCategory.Q.map ((K[W, n]).map w)) ≫
        (α[j].app ((K[W, n]).obj M) ≫ DerivedCategory.Q.map (smap ≫ ev)) :=
      Category.assoc _ _ _


/-- Naturality of the direct-image comparison: conjugating by the pulled-back
maps on the source and target. The direct-image comparison is kept inline
(`derivedPushforwardBaseChange` applied to the base-change square, followed by the
direct image of the pulled-back one-term map). -/
theorem isSchemeAffineKoszulM_natural
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a] :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let X := Spec (CommRingCat.of A)
    let Y := Spec (CommRingCat.of B)
    let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let i' := Spec.map q
    let L' := ModuleCat.of B (ULift.{u} B)
    let Lt : Y.Modules := tilde (R := CommRingCat.of B) L'
    ∀ (k : Y ⟶ C) (sq : IsPullback k i' i a)
      (ℓ : (Scheme.Modules.pullback k).obj L ≅ tilde (R := CommRingCat.of B) L')
      (w : L ⟶ L) (u : Lt ⟶ Lt),
      (Scheme.Modules.pullback k).map w ≫ ℓ.hom = ℓ.hom ≫ u →
      ((derivedPushforwardBaseChange i i' a k ⟨sq.w⟩).app ((D[C, -1]).obj L) ≫
          R[i'].map (isSchemeAffinePullSingle k (-1) ℓ)) ≫
          (R[i']).map ((D[Y, -1]).map u) =
        L[a].map ((R[i]).map ((D[C, -1]).map w)) ≫
          ((derivedPushforwardBaseChange i i' a k ⟨sq.w⟩).app ((D[C, -1]).obj L) ≫
            R[i'].map (isSchemeAffinePullSingle k (-1) ℓ)) := by
  intro I B X Y q i' L' Lt k sq ℓ w u hu
  let η := derivedPushforwardBaseChange i i' a k ⟨sq.w⟩
  have hη : L[a].map ((R[i]).map ((D[C, -1]).map w)) ≫
      η.app ((D[C, -1]).obj L) =
      η.app ((D[C, -1]).obj L) ≫ R[i'].map (L[k].map ((D[C, -1]).map w)) := by
    simpa only [Functor.comp_map] using η.naturality ((D[C, -1]).map w)
  calc (η.app ((D[C, -1]).obj L) ≫ (R[i']).map
          (isSchemeAffinePullSingle k (-1) ℓ)) ≫ (R[i']).map ((D[Y, -1]).map u)
      = η.app ((D[C, -1]).obj L) ≫ ((R[i']).map
          (isSchemeAffinePullSingle k (-1) ℓ) ≫ (R[i']).map ((D[Y, -1]).map u)) :=
        Category.assoc _ _ _
    _ = η.app ((D[C, -1]).obj L) ≫ (R[i']).map
          (isSchemeAffinePullSingle k (-1) ℓ ≫ (D[Y, -1]).map u) := by
        rw [← Functor.map_comp]
    _ = η.app ((D[C, -1]).obj L) ≫ (R[i']).map
          (L[k].map ((D[C, -1]).map w) ≫ isSchemeAffinePullSingle k (-1) ℓ) := by
        rw [isSchemeAffinePullSingle_natural k (-1) ℓ w u hu]
    _ = η.app ((D[C, -1]).obj L) ≫ (R[i']).map (L[k].map ((D[C, -1]).map w)) ≫
          (R[i']).map (isSchemeAffinePullSingle k (-1) ℓ) := by
        rw [Functor.map_comp]
    _ = (L[a].map ((R[i]).map ((D[C, -1]).map w)) ≫
          η.app ((D[C, -1]).obj L)) ≫
            (R[i']).map (isSchemeAffinePullSingle k (-1) ℓ) := by
        rw [hη]
        exact (Category.assoc _ _ _).symm
    _ = L[a].map ((R[i]).map ((D[C, -1]).map w)) ≫
          (η.app ((D[C, -1]).obj L) ≫ (R[i']).map
            (isSchemeAffinePullSingle k (-1) ℓ)) :=
        Category.assoc _ _ _




theorem isSchemeAffineKoszulEta_natural
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let X := Spec (CommRingCat.of A)
    let Y := Spec (CommRingCat.of B)
    let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let i' := Spec.map q
    let L' := ModuleCat.of B (ULift.{u} B)
    let B' := ModuleCat.of A (ULift.{u} B)
    let F := tilde.functor (CommRingCat.of A)
    let Lt : Y.Modules := tilde (R := CommRingCat.of B) L'
    ∀ (f : L' ⟶ L'),
      isSchemeAffineKoszulEta r ≫
        (R[i']).map ((D[Y, -1]).map ((tilde.functor (CommRingCat.of B)).map f)) =
      (D[X, -1]).map (F.map ((ModuleCat.restrictScalars q.hom).map f)) ≫
        isSchemeAffineKoszulEta r := by
  intro I B X Y q i' L' B' F Lt f
  rw [isSchemeAffineKoszulEta_eq]
  let P := Scheme.Modules.pushforward i'
  let e := tildeRestrictScalarsIsoPushforward q L'
  let fA := (ModuleCat.restrictScalars q.hom).map f
  let fB := tilde.map (R := CommRingCat.of B) f
  let fAt := tilde.map (R := CommRingCat.of A) fA
  let fBt := P.map fB
  let smapIso := HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) (-1)
  let smap := smapIso.hom.app Lt
  let smapInv := smapIso.inv.app Lt
  let KY := (K[Y, -1]).obj Lt
  let fK := (K[Y, -1]).map fB
  let βi := β[i']
  have he : fAt ≫ e.hom = e.hom ≫ fBt := by
    have hnat := tildeRestrictScalarsIsoPushforward_natural q f
    simp only [AlgebraicGeometry.tilde.functor_map] at hnat
    change tilde.map (R := CommRingCat.of A)
        ((ModuleCat.restrictScalars q.hom).map f) ≫
        (tildeRestrictScalarsIsoPushforward q L').hom =
      (tildeRestrictScalarsIsoPushforward q L').hom ≫
        (Scheme.Modules.pushforward (Spec.map q)).map
          (tilde.map (R := CommRingCat.of B) f)
    exact hnat
  have hβ : (DerivedCategory.Q (C := X.Modules)).map
        (((Scheme.Modules.pushforward i').mapHomologicalComplex (ComplexShape.up ℤ)).map fK) ≫
        βi.app KY = βi.app KY ≫ (R[i']).map ((DerivedCategory.Q (C := Y.Modules)).map fK) := by
    exact βi.naturality fK
  have hsm_hom_inv : smap ≫ smapInv = 𝟙 _ := by
    change smapIso.hom.app Lt ≫ smapIso.inv.app Lt = 𝟙 _
    simpa using congrArg (fun τ => τ.app Lt) smapIso.hom_inv_id
  have hsm_inv_hom : smapInv ≫ smap = 𝟙 _ := by
    change smapIso.inv.app Lt ≫ smapIso.hom.app Lt = 𝟙 _
    simpa using congrArg (fun τ => τ.app Lt) smapIso.inv_hom_id
  have hsm : smapInv ≫
        (((Scheme.Modules.pushforward i').mapHomologicalComplex (ComplexShape.up ℤ)).map fK) =
      ((K[X, -1]).map fBt) ≫ smapInv := by
    let F1 := ((Scheme.Modules.pushforward i').mapHomologicalComplex (ComplexShape.up ℤ)).map fK
    let F2 := (K[X, -1]).map fBt
    have h : F1 ≫ smap = smap ≫ F2 := smapIso.hom.naturality fB
    calc
      smapInv ≫ F1 = (smapInv ≫ F1) ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = (smapInv ≫ F1) ≫ (smap ≫ smapInv) := by rw [hsm_hom_inv]; rfl
      _ = ((smapInv ≫ F1) ≫ smap) ≫ smapInv :=
        (Category.assoc (smapInv ≫ F1) smap smapInv).symm
      _ = (smapInv ≫ (F1 ≫ smap)) ≫ smapInv := by
        rw [Category.assoc smapInv F1 smap]
      _ = (smapInv ≫ (smap ≫ F2)) ≫ smapInv := by rw [h]
      _ = ((smapInv ≫ smap) ≫ F2) ≫ smapInv := by
        rw [Category.assoc smapInv smap F2]
      _ = F2 ≫ smapInv := by rw [hsm_inv_hom, Category.id_comp]
  change ((D[X, -1]).map e.hom ≫
      DerivedCategory.Q.map smapInv ≫ βi.app KY) ≫
      (R[i']).map ((DerivedCategory.Q (C := Y.Modules)).map fK) =
    (DerivedCategory.Q (C := X.Modules)).map ((K[X, -1]).map fAt) ≫
      ((D[X, -1]).map e.hom ≫
        DerivedCategory.Q.map smapInv ≫ βi.app KY)
  calc
    ((D[X, -1]).map e.hom ≫
        (DerivedCategory.Q (C := X.Modules)).map smapInv ≫ βi.app KY) ≫
        (R[i']).map ((DerivedCategory.Q (C := Y.Modules)).map fK) =
      (D[X, -1]).map e.hom ≫
        (DerivedCategory.Q (C := X.Modules)).map smapInv ≫
        (βi.app KY ≫ (R[i']).map ((DerivedCategory.Q (C := Y.Modules)).map fK)) := by
      simp only [Category.assoc]
    _ = (D[X, -1]).map e.hom ≫
        (DerivedCategory.Q (C := X.Modules)).map smapInv ≫
        ((DerivedCategory.Q (C := X.Modules)).map
          (((Scheme.Modules.pushforward i').mapHomologicalComplex (ComplexShape.up ℤ)).map fK) ≫
          βi.app KY) := by
      rw [hβ]
    _ = (D[X, -1]).map e.hom ≫
        ((DerivedCategory.Q (C := X.Modules)).map smapInv ≫
          (DerivedCategory.Q (C := X.Modules)).map
            (((Scheme.Modules.pushforward i').mapHomologicalComplex (ComplexShape.up ℤ)).map fK)) ≫
        βi.app KY := by
      simp only [Category.assoc]
    _ = (D[X, -1]).map e.hom ≫
        (DerivedCategory.Q (C := X.Modules)).map
          (((K[X, -1]).map fBt) ≫ smapInv) ≫ βi.app KY := by
      rw [← Functor.map_comp, hsm]
    _ = (D[X, -1]).map e.hom ≫
        ((DerivedCategory.Q (C := X.Modules)).map ((K[X, -1]).map fBt) ≫
          (DerivedCategory.Q (C := X.Modules)).map smapInv) ≫ βi.app KY := by
      rw [Functor.map_comp]
    _ = ((D[X, -1]).map e.hom ≫
          (DerivedCategory.Q (C := X.Modules)).map ((K[X, -1]).map fBt)) ≫
        (DerivedCategory.Q (C := X.Modules)).map smapInv ≫ βi.app KY := by
      simp only [Category.assoc]
    _ = ((DerivedCategory.Q (C := X.Modules)).map ((K[X, -1]).map e.hom) ≫
          (DerivedCategory.Q (C := X.Modules)).map ((K[X, -1]).map fBt)) ≫
        (DerivedCategory.Q (C := X.Modules)).map smapInv ≫ βi.app KY := rfl
    _ = (DerivedCategory.Q (C := X.Modules)).map ((K[X, -1]).map (e.hom ≫ fBt)) ≫
        (DerivedCategory.Q (C := X.Modules)).map smapInv ≫ βi.app KY := by
      rw [← Functor.map_comp, ← Functor.map_comp]
    _ = (DerivedCategory.Q (C := X.Modules)).map ((K[X, -1]).map (fAt ≫ e.hom)) ≫
        (DerivedCategory.Q (C := X.Modules)).map smapInv ≫ βi.app KY := by
      rw [he]
    _ = ((DerivedCategory.Q (C := X.Modules)).map ((K[X, -1]).map fAt) ≫
          (DerivedCategory.Q (C := X.Modules)).map ((K[X, -1]).map e.hom)) ≫
        (DerivedCategory.Q (C := X.Modules)).map smapInv ≫ βi.app KY := by
      rw [← Functor.map_comp, ← Functor.map_comp]
    _ = (DerivedCategory.Q (C := X.Modules)).map ((K[X, -1]).map fAt) ≫
        ((D[X, -1]).map e.hom ≫
          (DerivedCategory.Q (C := X.Modules)).map smapInv ≫ βi.app KY) := by
      simp only [Category.assoc]
      rfl


end HodgeAtoms
