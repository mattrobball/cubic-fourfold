module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.koszulDual.invertibleFactor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback)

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

/-- Naturality of the pullback map of a one-term complex for a map between two modules. -/
theorem isSchemeAffinePullSingle_naturality {V W : Scheme.{u}} (j : V ⟶ W) (n : ℤ)
    {M M' : W.Modules} {N N' : V.Modules} (e : (pullback j).obj M ≅ N)
    (e' : (pullback j).obj M' ≅ N') (w : M ⟶ M') (u : N ⟶ N')
    (hu : (pullback j).map w ≫ e'.hom = e.hom ≫ u) :
    isSchemeAffinePullSingle j n e ≫ (D[V, n]).map u =
      L[j].map ((D[W, n]).map w) ≫ isSchemeAffinePullSingle j n e' := by
  have h1 := α[j].naturality ((K[W, n]).map w)
  have h2 := (HomologicalComplex.singleMapHomologicalComplex (pullback j)
    (ComplexShape.up ℤ) n).hom.naturality w
  have h3 : (K[V, n]).map ((pullback j).map w) ≫ (K[V, n]).map e'.hom =
      (K[V, n]).map e.hom ≫ (K[V, n]).map u := by
    rw [← Functor.map_comp, hu, Functor.map_comp]
  have huD : (D[V, n]).map u = DerivedCategory.Q.map ((K[V, n]).map u) :=
    (DerivedCategory.Q_map_single_map (C := Scheme.Modules V) n u).symm
  have hwD : (D[W, n]).map w = DerivedCategory.Q.map ((K[W, n]).map w) :=
    (DerivedCategory.Q_map_single_map (C := Scheme.Modules W) n w).symm
  rw [huD, hwD, isSchemeAffinePullSingle_eq, isSchemeAffinePullSingle_eq]
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) h1).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (α[j].app ((K[W, n]).obj M) ≫ ·) ?_
  refine (DerivedCategory.Q.map_comp _ _).symm.trans ?_
  refine Eq.trans ?_ (DerivedCategory.Q.map_comp _ _)
  refine congrArg DerivedCategory.Q.map ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) h3).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h2).symm.trans ?_
  exact Category.assoc _ _ _

/-- The formal part of the comparison on a chart: a base-change isomorphism turns an equation between
maps on the whole scheme into one on the chart. -/
theorem koszulDual_chase {E : Type*} [Category E] {U U' V V' T T' Z : E} (η : Z ⟶ V) (m : U ⟶ V)
    (m' : U' ⟶ V') (hm : IsIso m) (hm' : IsIso m') (x : U ⟶ U') (y : V ⟶ V') (h : m ≫ y = x ≫ m')
    (κ : U ⟶ T) (κ' : U' ⟶ T) (hκ : x ≫ κ' = κ) (p : T ⟶ T') (z : Z ⟶ T')
    (hz : η ≫ inv m ≫ κ ≫ p = z) : η ≫ y ≫ inv m' ≫ κ' ≫ p = z := by
  subst hκ
  rw [← hz]
  have h1 : y ≫ inv m' = inv m ≫ x := by
    rw [IsIso.eq_inv_comp, reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% h1, Category.assoc]

/-- Two commutative squares side by side. -/
theorem koszulDual_square {E : Type*} [Category E] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : E} (f : X₁ ⟶ X₂)
    (g : X₂ ⟶ X₃) (f' : Y₁ ⟶ Y₂) (g' : Y₂ ⟶ Y₃) (x : X₁ ⟶ Y₁) (y : X₂ ⟶ Y₂) (z : X₃ ⟶ Y₃)
    (h : x ≫ f' = f ≫ y) (h' : g ≫ z = y ≫ g') : (f ≫ g) ≫ z = x ≫ f' ≫ g' := by
  rw [Category.assoc, h', reassoc_of% h]

/-- The base-change map of a derived direct image, followed by the pullback of a one-term complex, is
natural in the module. -/
theorem derivedPushforwardBaseChange_pullSingle_naturality {C P X Y : Scheme.{u}} (i : C ⟶ P)
    (i' : Y ⟶ X) (a : X ⟶ P) (k : Y ⟶ C) (h : CommSq k i' i a) {L M : C.Modules} {N N' : Y.Modules}
    (e : (pullback k).obj L ≅ N) (e' : (pullback k).obj M ≅ N') (w : L ⟶ M) (u : N ⟶ N')
    (hu : (pullback k).map w ≫ e'.hom = e.hom ≫ u)
    (m : L[a].obj (R[i].obj ((D[C, -1]).obj L)) ⟶ R[i'].obj ((D[Y, -1]).obj N))
    (hm : m = (derivedPushforwardBaseChange i i' a k h).app ((D[C, -1]).obj L) ≫
      R[i'].map (isSchemeAffinePullSingle k (-1) e)) :
    m ≫ R[i'].map ((D[Y, -1]).map u) =
      L[a].map (R[i].map ((D[C, -1]).map w)) ≫
        (derivedPushforwardBaseChange i i' a k h).app ((D[C, -1]).obj M) ≫
        R[i'].map (isSchemeAffinePullSingle k (-1) e') := by
  have hn := isSchemeAffinePullSingle_naturality k (-1) e e' w u hu
  have h1 : L[a].map (R[i].map ((D[C, -1]).map w)) ≫
      (derivedPushforwardBaseChange i i' a k h).app ((D[C, -1]).obj M) =
      (derivedPushforwardBaseChange i i' a k h).app ((D[C, -1]).obj L) ≫
        R[i'].map (L[k].map ((D[C, -1]).map w)) := by
    simpa only [Functor.comp_map] using
      (derivedPushforwardBaseChange i i' a k h).naturality ((D[C, -1]).map w)
  have h2 : R[i'].map (isSchemeAffinePullSingle k (-1) e) ≫ R[i'].map ((D[Y, -1]).map u) =
      R[i'].map (L[k].map ((D[C, -1]).map w)) ≫ R[i'].map (isSchemeAffinePullSingle k (-1) e') := by
    rw [← Functor.map_comp, hn, Functor.map_comp]
  subst hm
  exact koszulDual_square _ _ _ _ _ _ _ h1 h2

/-- The base-change map of a derived direct image, followed by the pullback of a one-term complex
with the trivial frame, is an isomorphism on a flat chart. -/
theorem isIso_derivedPushforwardBaseChange_comp_refl {C P X Y : Scheme.{u}} (i : C ⟶ P)
    (i' : Y ⟶ X) (a : X ⟶ P) (k : Y ⟶ C) [IsOpenImmersion a] [Flat k] (sq : IsPullback k i' i a)
    (M : C.Modules) :
    IsIso ((derivedPushforwardBaseChange i i' a k ⟨sq.w⟩).app ((D[C, -1]).obj M) ≫
      R[i'].map (isSchemeAffinePullSingle k (-1) (Iso.refl ((pullback k).obj M)))) :=
  isIso_derivedPushforwardBaseChange_comp i i' a k sq _ _ (isIso_derivedPushforward_map i' _
    (isSchemeAffinePullSingle_isIso k (-1) (Iso.refl ((pullback k).obj M))))

/-- On a flat chart the base-change map of a line `L` with a frame, followed by a map to the pullback
of `M`, is the restriction of the map of direct images followed by an isomorphism. -/
theorem exists_isIso_comp_eq_of_baseChange {C P X Y : Scheme.{u}} (i : C ⟶ P)
    (i' : Y ⟶ X) (a : X ⟶ P) (k : Y ⟶ C) [IsOpenImmersion a] [Flat k] (sq : IsPullback k i' i a)
    {L M : C.Modules} {N : Y.Modules} (e : (pullback k).obj L ≅ N) (w : L ⟶ M)
    (m : L[a].obj (R[i].obj ((D[C, -1]).obj L)) ⟶ R[i'].obj ((D[Y, -1]).obj N))
    (hm : m = (derivedPushforwardBaseChange i i' a k ⟨sq.w⟩).app ((D[C, -1]).obj L) ≫
      R[i'].map (isSchemeAffinePullSingle k (-1) e)) :
    ∃ m' : L[a].obj (R[i].obj ((D[C, -1]).obj M)) ⟶
        R[i'].obj ((D[Y, -1]).obj ((pullback k).obj M)), IsIso m' ∧
      m ≫ R[i'].map ((D[Y, -1]).map (e.inv ≫ (pullback k).map w)) =
        L[a].map (R[i].map ((D[C, -1]).map w)) ≫ m' :=
  ⟨_, isIso_derivedPushforwardBaseChange_comp_refl i i' a k sq M,
    derivedPushforwardBaseChange_pullSingle_naturality i i' a k ⟨sq.w⟩ e
      (Iso.refl ((pullback k).obj M)) w (e.inv ≫ (pullback k).map w)
      (by rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]) m hm⟩

/-- A map from a line `L` to an invertible sheaf `M` that carries some map out of the direct image of
`M` to a map satisfying the affine Koszul trace condition on a chart is an isomorphism on that
chart. -/
theorem IsSchemeAffineKoszulTrace.isIso_pullback_map
    {C P : Scheme.{u}} (i : C ⟶ P) (L M : C.Modules) (T : P.Modules) {c : ℕ}
    (hM : SheafOfModules.isInvertible C M)
    (κ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, -1 - c]).obj T)
    (κ' : R[i].obj ((D[C, -1]).obj M) ⟶ (D[P, -1 - c]).obj T)
    (w : L ⟶ M) (hw : R[i].map ((D[C, -1]).map w) ≫ κ' = κ)
    {A : Type u} [CommRing A] (r : Fin c → A)
    (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    [Flat k]
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (h : IsSchemeAffineKoszulTrace i L T κ r a k sq ℓ t) :
    IsIso ((pullback k).map w) := by
  obtain ⟨hm, σ, hσ, hz⟩ := (isSchemeAffineKoszulTrace_iff i L T κ r a k sq ℓ t).mp h
  obtain ⟨m', hm', hsq⟩ := exists_isIso_comp_eq_of_baseChange i _ a k sq ℓ w
    (isSchemeAffineBaseChangeMap i L r a k sq ℓ)
    ((isSchemeAffineBaseChangeMap_eq i L r a k sq ℓ).trans
      (eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)))
  have hκ : L[a].map (R[i].map ((D[C, -1]).map w)) ≫ L[a].map κ' = L[a].map κ :=
    (L[a].map_comp _ _).symm.trans (congrArg L[a].map hw)
  have : SheafOfModules.isInvertible C M := hM
  have hMk : SheafOfModules.isInvertible _ ((pullback k).obj M) := inferInstance
  have hu : IsIso (ℓ.inv ≫ (pullback k).map w) :=
    isIso_of_map_comp_eq_koszulModel r hr σ hσ _ hMk _ _
      (koszulDual_chase _ _ _ hm hm' _ _ hsq _ _ hκ _ _ hz)
  exact (isIso_comp_left_iff ℓ.inv _).mp hu

end HodgeAtoms
