module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.commShiftGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.traceUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitNatural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.restrictShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pushforward_base_change_shift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import StacksFrontier.AlgebraicGeometry.DeRham.Gysin.CohomologyPullbackShift
import StacksFrontier.Homology.DerivedIndexing.SingleDegreeShift
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import Mathlib.Tactic.CategoryTheory.Slice

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pushforward derivedPushforwardBaseChange)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms
attribute [local instance 3000] Scheme.Modules.rightDerivedPushforward_commShift
attribute [local instance] schemeDerivedPullbackCommShift_gen
attribute [local instance] schemeDerivedAdjunction_commShift_gen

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

/-- Abstract categorical pasting for shifting a composite of a base-change map with a pullback map. -/
theorem directImageBaseChange_shift_aux {C : Type*} [Category* C]
    {x₀ x₁ x₁' x₂ x₃ x₄ y₁ y₂ y₃ z₃ : C}
    (f₁ : x₀ ⟶ x₁) (f₂a : x₁ ⟶ x₁') (f₂b : x₁' ⟶ x₂) (f₃ : x₂ ⟶ x₃) (f₄ : x₃ ⟶ x₄)
    (b₀ : x₀ ⟶ y₁) (b₁ : x₁ ⟶ y₂) (g₁ : y₁ ⟶ y₂) (g₂ : y₂ ⟶ y₃) (g₃ : y₃ ⟶ x₃)
    (r₁ : y₃ ⟶ z₃) (r₂ : z₃ ⟶ x₄)
    {w₂ : C} (p₁ : y₁ ⟶ w₂) (p₂ : w₂ ⟶ z₃)
    (h_nat : f₁ ≫ b₁ = b₀ ≫ g₁)
    (h_bc : (f₂a ≫ f₂b) ≫ f₃ = b₁ ≫ g₂ ≫ g₃)
    (hr' : g₃ ≫ f₄ = r₁ ≫ r₂)
    (hp' : g₁ ≫ g₂ ≫ r₁ = p₁ ≫ p₂) :
    (f₁ ≫ f₂a) ≫ f₂b ≫ f₃ ≫ f₄ = (b₀ ≫ p₁) ≫ p₂ ≫ r₂ := by
  calc
    (f₁ ≫ f₂a) ≫ f₂b ≫ f₃ ≫ f₄ = f₁ ≫ ((f₂a ≫ f₂b) ≫ f₃) ≫ f₄ := by simp only [Category.assoc]
    _ = f₁ ≫ (b₁ ≫ g₂ ≫ g₃) ≫ f₄ := by rw [h_bc]
    _ = (f₁ ≫ b₁) ≫ g₂ ≫ (g₃ ≫ f₄) := by simp only [Category.assoc]
    _ = (b₀ ≫ g₁) ≫ g₂ ≫ (r₁ ≫ r₂) := by rw [h_nat, hr']
    _ = b₀ ≫ (g₁ ≫ g₂ ≫ r₁) ≫ r₂ := by simp only [Category.assoc]
    _ = b₀ ≫ (p₁ ≫ p₂) ≫ r₂ := by rw [hp']
    _ = (b₀ ≫ p₁) ≫ p₂ ≫ r₂ := by simp only [Category.assoc]

/-- Shift compatibility of the derived base-change map for a commutative square in general universe. -/
theorem schemeDerivedPushforwardBaseChange_commShift_gen
    {S C S' C' : Scheme.{u}} (f : C ⟶ S) (f' : C' ⟶ S')
    (g : S' ⟶ S) (g' : C' ⟶ C) (h : CommSq g' f' f g) :
    NatTrans.CommShift (derivedPushforwardBaseChange f f' g g' h) ℤ := by
  rw [Scheme.Modules.derivedPushforwardBaseChange_eq_mate]
  have hEq_gen : ∀ {u v : C' ⟶ S} (e : u = v),
      NatTrans.CommShift (eqToIso (congrArg (fun j : C' ⟶ S => L[j]) e)).hom ℤ := by
    intro u v e
    subst e
    have hrefl : eqToIso (congrArg (fun j : C' ⟶ S => L[j]) (rfl : u = u)) =
        Iso.refl (L[u]) := rfl
    rw [hrefl]
    exact NatTrans.CommShift.isoRefl_hom (F₁ := L[u]) ℤ
  have hEq := hEq_gen h.w.symm
  have : NatTrans.CommShift (Scheme.Modules.derivedPullbackComp f' g).hom ℤ :=
    schemeDerivedPullbackComp_commShift_gen f' g
  have : NatTrans.CommShift (Scheme.Modules.derivedPullbackComp g' f).hom ℤ :=
    schemeDerivedPullbackComp_commShift_gen g' f
  have : NatTrans.CommShift (Scheme.Modules.derivedPullbackComp g' f).inv ℤ :=
    NatTrans.CommShift.of_iso_inv (e := Scheme.Modules.derivedPullbackComp g' f) (A := ℤ)
  have hsq : NatTrans.CommShift (Scheme.Modules.derivedPullbackSquareIso f f' g g' h).hom ℤ := by
    change NatTrans.CommShift
      ((Scheme.Modules.derivedPullbackComp f' g).hom ≫
        (eqToIso (congrArg (fun j => L[j]) h.w.symm)).hom ≫
        (Scheme.Modules.derivedPullbackComp g' f).inv) ℤ
    infer_instance
  exact Stacks.CategoryTheory.NatTrans.commShift_mateEquiv
    (adj₁ := Scheme.Modules.derivedAdjunction f)
    (adj₂ := Scheme.Modules.derivedAdjunction f')
    (α := (Scheme.Modules.derivedPullbackSquareIso f f' g g' h).hom)
    (A := ℤ)

/-- Shift compatibility of `isSchemeAffinePullSingle`. -/
theorem isSchemeAffinePullSingle_shift {V W : Scheme.{u}} (j : V ⟶ W) {a a' : ℤ}
    (ha : 1 + a' = a) {M : W.Modules} {N : V.Modules} (e : (pullback j).obj M ≅ N) :
    L[j].map (((DerivedCategory.singleFunctors W.Modules).shiftIso 1 a' a ha).hom.app M) ≫
        isSchemeAffinePullSingle j a' e =
      ((L[j]).commShiftIso (1 : ℤ)).hom.app ((D[W, a]).obj M) ≫
        (isSchemeAffinePullSingle j a e)⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctors V.Modules).shiftIso 1 a' a ha).hom.app N := by
  have hα : ∀ K : CochainComplex W.Modules ℤ,
      ((L[j]).commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Q.obj K) ≫ (α[j].app K)⟦(1 : ℤ)⟧' =
        L[j].map ((DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app K) ≫ α[j].app (K⟦(1 : ℤ)⟧) ≫
          (((pullback j).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q).commShiftIso (1 : ℤ)).hom.app K := by
    intro K
    rw [schemeDerivedPullbackCommShiftIso_eq_gen j 1]
    exact totalLeftDerivedShiftIso_hom_app_L _ _ _ 1 K
  have h1 := derivedSingleCochainComparison_shift (pullback j) (L[j]) (α[j]) 1
    ((L[j]).commShiftIso 1).hom hα a' a ha M
  rw [derivedSingleCochainComparison_eq_public, derivedSingleCochainComparison_eq_public] at h1
  have hnat := ((DerivedCategory.singleFunctors V.Modules).shiftIso 1 a' a ha).hom.naturality e.hom
  dsimp only [Functor.comp_map] at hnat
  have hQeq : ∀ (n : ℤ), isSchemeAffinePullSingle j n e =
      (α[j].app ((K[W, n]).obj M) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex (pullback j)
          (ComplexShape.up ℤ) n).hom.app M)) ≫
      (D[V, n]).map e.hom := by
    intro n
    rw [isSchemeAffinePullSingle_eq, Functor.map_comp, Category.assoc]
    rfl
  rw [hQeq a', hQeq a, ← Category.assoc, h1]
  simp only [Functor.map_comp, Category.assoc]
  exact congrArg (fun x => _ ≫ _ ≫ _ ≫ x) hnat.symm

private theorem natTrans_naturality_comp {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Category* C₄] {F₁ : C₁ ⥤ C₂} {G₁ : C₂ ⥤ C₄} {F₂ : C₁ ⥤ C₃} {G₂ : C₃ ⥤ C₄}
    (α : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂) {X Y : C₁} (f : X ⟶ Y) :
    G₁.map (F₁.map f) ≫ α.app Y = α.app X ≫ G₂.map (F₂.map f) :=
  α.naturality f

private theorem directImageBaseChange_shift_hbc {C P Y X : Scheme.{u}} (i : C ⟶ P) (i' : Y ⟶ X)
    (a : X ⟶ P) (k : Y ⟶ C) (h : CommSq k i' i a) (m : ℤ) (L : C.Modules) :
    (L[a].map ((R[i].commShiftIso (1 : ℤ)).hom.app ((D[C, m]).obj L)) ≫
        ((L[a]).commShiftIso (1 : ℤ)).hom.app (R[i].obj ((D[C, m]).obj L))) ≫
      ((derivedPushforwardBaseChange i i' a k h).app ((D[C, m]).obj L))⟦(1 : ℤ)⟧' =
    (derivedPushforwardBaseChange i i' a k h).app (((D[C, m]).obj L)⟦(1 : ℤ)⟧) ≫
      R[i'].map (((L[k]).commShiftIso (1 : ℤ)).hom.app ((D[C, m]).obj L)) ≫
      (R[i'].commShiftIso (1 : ℤ)).hom.app (L[k].obj ((D[C, m]).obj L)) := by
  have : NatTrans.CommShift (derivedPushforwardBaseChange i i' a k h) ℤ :=
    schemeDerivedPushforwardBaseChange_commShift_gen i i' a k h
  have h0 := NatTrans.shift_app_comm (derivedPushforwardBaseChange i i' a k h) (1 : ℤ)
    ((D[C, m]).obj L)
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h0
  exact h0

private theorem directImageBaseChange_shift_hps' {C Y : Scheme.{u}} (k : Y ⟶ C) {m m' : ℤ}
    (hm : 1 + m' = m) {L : C.Modules} {N : Y.Modules} (e : (pullback k).obj L ≅ N) :
    L[k].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).inv.app L) ≫
        ((L[k]).commShiftIso (1 : ℤ)).hom.app ((D[C, m]).obj L) ≫
        (isSchemeAffinePullSingle k m e)⟦(1 : ℤ)⟧' =
      isSchemeAffinePullSingle k m' e ≫
        ((DerivedCategory.singleFunctors Y.Modules).shiftIso 1 m' m hm).inv.app N := by
  have hps := isSchemeAffinePullSingle_shift k hm e
  have h1 := congrArg
    (fun u => L[k].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).inv.app L) ≫
      u ≫ ((DerivedCategory.singleFunctors Y.Modules).shiftIso 1 m' m hm).inv.app N) hps
  have hL : L[k].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).inv.app L) ≫
      (L[k].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).hom.app L) ≫
        isSchemeAffinePullSingle k m' e) ≫
      ((DerivedCategory.singleFunctors Y.Modules).shiftIso 1 m' m hm).inv.app N =
      isSchemeAffinePullSingle k m' e ≫
        ((DerivedCategory.singleFunctors Y.Modules).shiftIso 1 m' m hm).inv.app N := by
    rw [← Category.assoc, ← Category.assoc, ← L[k].map_comp, Iso.inv_hom_id_app]
    erw [L[k].map_id, Category.id_comp]
  have hR : L[k].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).inv.app L) ≫
      (((L[k]).commShiftIso (1 : ℤ)).hom.app ((D[C, m]).obj L) ≫
        (isSchemeAffinePullSingle k m e)⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctors Y.Modules).shiftIso 1 m' m hm).hom.app N) ≫
      ((DerivedCategory.singleFunctors Y.Modules).shiftIso 1 m' m hm).inv.app N =
      L[k].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).inv.app L) ≫
        ((L[k]).commShiftIso (1 : ℤ)).hom.app ((D[C, m]).obj L) ≫
        (isSchemeAffinePullSingle k m e)⟦(1 : ℤ)⟧' := by
    simp only [Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  exact hR.symm.trans (h1.symm.trans hL)

/-- Shift compatibility of `directImageBaseChange`. -/
theorem directImageBaseChange_shift {C P Y X : Scheme.{u}} (i : C ⟶ P) (i' : Y ⟶ X) (a : X ⟶ P)
    (k : Y ⟶ C) (h : CommSq k i' i a) {m m' : ℤ} (hm : 1 + m' = m) {L : C.Modules} {N : Y.Modules}
    (e : (pullback k).obj L ≅ N) :
    L[a].map (R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).inv.app L) ≫
        (R[i].commShiftIso (1 : ℤ)).hom.app ((D[C, m]).obj L)) ≫
      ((L[a]).commShiftIso (1 : ℤ)).hom.app (R[i].obj ((D[C, m]).obj L)) ≫
      (directImageBaseChange i i' a k h m e)⟦(1 : ℤ)⟧' =
    directImageBaseChange i i' a k h m' e ≫
      R[i'].map (((DerivedCategory.singleFunctors Y.Modules).shiftIso 1 m' m hm).inv.app N) ≫
      (R[i'].commShiftIso (1 : ℤ)).hom.app ((D[Y, m]).obj N) := by
  have hnat_bc := natTrans_naturality_comp (derivedPushforwardBaseChange i i' a k h)
    (X := (D[C, m']).obj L) (Y := ((D[C, m]).obj L)⟦(1 : ℤ)⟧)
    (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).inv.app L)
  have hpsR : R[i'].map (L[k].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).inv.app L)) ≫
        R[i'].map (((L[k]).commShiftIso (1 : ℤ)).hom.app ((D[C, m]).obj L)) ≫
        R[i'].map ((isSchemeAffinePullSingle k m e)⟦(1 : ℤ)⟧') =
      R[i'].map (isSchemeAffinePullSingle k m' e) ≫
        R[i'].map (((DerivedCategory.singleFunctors Y.Modules).shiftIso 1 m' m hm).inv.app N) := by
    rw [← R[i'].map_comp, ← R[i'].map_comp, ← R[i'].map_comp, directImageBaseChange_shift_hps' k hm e]
  have hnat_R' :
      (R[i'].commShiftIso (1 : ℤ)).hom.app (L[k].obj ((D[C, m]).obj L)) ≫
        (R[i'].map (isSchemeAffinePullSingle k m e))⟦(1 : ℤ)⟧' =
      R[i'].map ((isSchemeAffinePullSingle k m e)⟦(1 : ℤ)⟧') ≫
        (R[i'].commShiftIso (1 : ℤ)).hom.app ((D[Y, m]).obj N) :=
    ((R[i'].commShiftIso (1 : ℤ)).hom.naturality (isSchemeAffinePullSingle k m e)).symm
  rw [directImageBaseChange_eq, directImageBaseChange_eq, L[a].map_comp,
    (shiftFunctor (DerivedCategory X.Modules) (1 : ℤ)).map_comp]
  exact directImageBaseChange_shift_aux
    (f₁ := L[a].map (R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).inv.app L)))
    (f₂a := L[a].map ((R[i].commShiftIso (1 : ℤ)).hom.app ((D[C, m]).obj L)))
    (f₂b := ((L[a]).commShiftIso (1 : ℤ)).hom.app (R[i].obj ((D[C, m]).obj L)))
    (f₃ := ((derivedPushforwardBaseChange i i' a k h).app ((D[C, m]).obj L))⟦(1 : ℤ)⟧')
    (f₄ := (R[i'].map (isSchemeAffinePullSingle k m e))⟦(1 : ℤ)⟧')
    (b₀ := (derivedPushforwardBaseChange i i' a k h).app ((D[C, m']).obj L))
    (b₁ := (derivedPushforwardBaseChange i i' a k h).app (((D[C, m]).obj L)⟦(1 : ℤ)⟧))
    (g₁ := R[i'].map (L[k].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 m' m hm).inv.app L)))
    (g₂ := R[i'].map (((L[k]).commShiftIso (1 : ℤ)).hom.app ((D[C, m]).obj L)))
    (g₃ := (R[i'].commShiftIso (1 : ℤ)).hom.app (L[k].obj ((D[C, m]).obj L)))
    (r₁ := R[i'].map ((isSchemeAffinePullSingle k m e)⟦(1 : ℤ)⟧'))
    (r₂ := (R[i'].commShiftIso (1 : ℤ)).hom.app ((D[Y, m]).obj N))
    (p₁ := R[i'].map (isSchemeAffinePullSingle k m' e))
    (p₂ := R[i'].map (((DerivedCategory.singleFunctors Y.Modules).shiftIso 1 m' m hm).inv.app N))
    hnat_bc (directImageBaseChange_shift_hbc i i' a k h m L) hnat_R' hpsR

/-- Shift compatibility of `affineDirectImageUnit`. -/
theorem affineDirectImageUnit_shift_eq {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {m m' : ℤ} (hm : 1 + m' = m) (M : ModuleCat.{u} B) :
    ((DerivedCategory.singleFunctors (Spec (CommRingCat.of A)).Modules).shiftIso 1 m' m hm).hom.app
        ((tilde.functor (CommRingCat.of A)).obj ((ModuleCat.restrictScalars φ).obj M)) ≫
      affineDirectImageUnit φ m' M =
    (affineDirectImageUnit φ m M)⟦(1 : ℤ)⟧' ≫
      (R[Spec.map (CommRingCat.ofHom φ)].commShiftIso (1 : ℤ)).inv.app _ ≫
      R[Spec.map (CommRingCat.ofHom φ)].map
        (((DerivedCategory.singleFunctors (Spec (CommRingCat.of B)).Modules).shiftIso 1 m' m hm).hom.app
          ((tilde.functor (CommRingCat.of B)).obj M)) := by
  let X := Spec (CommRingCat.of A)
  let Y := Spec (CommRingCat.of B)
  let f := Spec.map (CommRingCat.ofHom φ)
  have := Scheme.Modules.rightDerivedPushforward_isRightDerivedFunctor f
  let e := tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M
  have hnat_e := ((DerivedCategory.singleFunctors X.Modules).shiftIso 1 m' m hm).hom.naturality e.hom
  dsimp only [Functor.comp_map] at hnat_e
  have hDX := Stacks.DeRham.GysinCohomologyBaseChange.derivedCategory_singleFunctors_shiftIso_hom_app
    (C := X.Modules) 1 m' m hm ((pushforward f).obj (tilde M))
  have hDY := Stacks.DeRham.GysinCohomologyBaseChange.derivedCategory_singleFunctors_shiftIso_hom_app
    (C := Y.Modules) 1 m' m hm ((tilde.functor (CommRingCat.of B)).obj M)
  have hs := Stacks.DerivedIndexing.singleMapHomologicalComplex_shiftIso (pushforward f) 1 m' m hm (tilde M)
  have hsQ := congrArg (DerivedCategory.Q (C := X.Modules)).map hs
  simp only [Functor.map_comp] at hsQ
  have hQnat := ((DerivedCategory.Q (C := X.Modules)).commShiftIso (1 : ℤ)).inv.naturality
    ((HomologicalComplex.singleMapHomologicalComplex (pushforward f) (ComplexShape.up ℤ) m).inv.app
      (tilde M))
  dsimp only [Functor.comp_map, Functor.comp_obj] at hQnat
  have hβ := Functor.IsRightDerivedFunctor.comp_map_commShiftIso_hom_app R[f] β[f]
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) ℤ 1 ((K[Y, m]).obj (tilde M))
  have hβ_nat := β[f].naturality
    (((CochainComplex.singleFunctors Y.Modules).shiftIso 1 m' m hm).hom.app (tilde M))
  dsimp only [Functor.comp_map, Functor.comp_obj] at hβ_nat
  have hβ' : ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).commShiftIso (1 : ℤ)).inv.app ((K[Y, m]).obj (tilde M))) ≫
        β[f].app (((K[Y, m]).obj (tilde M))⟦(1 : ℤ)⟧) =
      (β[f].app ((K[Y, m]).obj (tilde M)))⟦(1 : ℤ)⟧' ≫
        (R[f].commShiftIso (1 : ℤ)).inv.app ((D[Y, m]).obj (tilde M)) ≫
        R[f].map ((DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app ((K[Y, m]).obj (tilde M))) := by
    rw [← cancel_epi ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).commShiftIso (1 : ℤ)).hom.app ((K[Y, m]).obj (tilde M))),
      Iso.hom_inv_id_app_assoc,
      ← cancel_mono (R[f].map ((DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app ((K[Y, m]).obj (tilde M))) ≫
        (R[f].commShiftIso (1 : ℤ)).hom.app ((D[Y, m]).obj (tilde M)))]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [R[f].map_id]
    rw [Category.id_comp, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact hβ
  have hPQ : ((DerivedCategory.Q (C := X.Modules)).commShiftIso (1 : ℤ)).inv.app
        (((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj ((K[Y, m]).obj (tilde M))) ≫
      DerivedCategory.Q.map
        ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).inv.app
          ((K[Y, m]).obj (tilde M))) =
      (((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).commShiftIso (1 : ℤ)).inv.app ((K[Y, m]).obj (tilde M)) := by
    simp [Functor.commShiftIso_comp_inv_app]
  rw [affineDirectImageUnit_eq, affineDirectImageUnit_eq]
  change ((DerivedCategory.singleFunctors X.Modules).shiftIso 1 m' m hm).hom.app _ ≫
      ((D[X, m']).map e.hom ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex (pushforward f)
            (ComplexShape.up ℤ) m').inv.app (tilde M)) ≫
        β[f].app ((K[Y, m']).obj (tilde M))) = _
  slice_lhs 1 2 => rw [← hnat_e]
  slice_lhs 2 3 => rw [hDX]
  slice_lhs 3 4 => rw [hsQ]
  slice_lhs 2 3 => rw [← hQnat]
  slice_lhs 3 4 => rw [hPQ]
  slice_lhs 4 5 => rw [hβ_nat]
  slice_lhs 3 4 => rw [hβ']
  rw [hDY]
  have hS :
      ((D[X, m]).map e.hom ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex (pushforward f)
            (ComplexShape.up ℤ) m).inv.app (tilde M)) ≫
        β[f].app ((K[Y, m]).obj (tilde M)))⟦(1 : ℤ)⟧' =
      ((D[X, m]).map e.hom)⟦(1 : ℤ)⟧' ≫
        (DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex (pushforward f)
            (ComplexShape.up ℤ) m).inv.app (tilde M)))⟦(1 : ℤ)⟧' ≫
        (β[f].app ((K[Y, m]).obj (tilde M)))⟦(1 : ℤ)⟧' := by
    erw [(shiftFunctor (DerivedCategory X.Modules) (1 : ℤ)).map_comp,
      (shiftFunctor (DerivedCategory X.Modules) (1 : ℤ)).map_comp]
  change _ = ((D[X, m]).map e.hom ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex (pushforward f)
            (ComplexShape.up ℤ) m).inv.app (tilde M)) ≫
        β[f].app ((K[Y, m]).obj (tilde M)))⟦(1 : ℤ)⟧' ≫
      (R[f].commShiftIso (1 : ℤ)).inv.app _ ≫
      R[f].map _
  rw [hS]
  simp only [Category.assoc]
  exact congrArg (fun u => _ ≫ _ ≫ _ ≫ _ ≫ u) (R[f].map_comp _ _).symm

/-- Shift compatibility of `tildeDerivedMap`. -/
theorem tildeDerivedMap_shift {A : Type u} [CommRing A] {M N : ModuleCat.{u} A}
    {a a' b b' : ℤ} (ha : 1 + a' = a) (hb : 1 + b' = b)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N) :
    tildeDerivedMap (shiftedSingleMap ha hb σ) =
      ((DerivedCategory.singleFunctors (Spec (CommRingCat.of A)).Modules).shiftIso 1 a' a ha).inv.app
          ((tilde.functor (CommRingCat.of A)).obj M) ≫
        (tildeDerivedMap σ)⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctors (Spec (CommRingCat.of A)).Modules).shiftIso 1 b' b hb).hom.app
          ((tilde.functor (CommRingCat.of A)).obj N) := by
  let F := tilde.functor (CommRingCat.of A)
  have : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  have : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  have : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  have : Limits.PreservesFiniteColimits F := inferInstance
  let p := fun {x x' : ℤ} (hx : 1 + x' = x) (K : ModuleCat.{u} A) =>
    ((F.mapDerivedCategory.commShiftIso (1 : ℤ)).app ((DerivedCategory.singleFunctor _ x).obj K)).symm ≪≫
      F.mapDerivedCategory.mapIso (((DerivedCategory.singleFunctors _).shiftIso 1 x' x hx).app K)
  have hp : ∀ {x x' : ℤ} (hx : 1 + x' = x) (K : ModuleCat.{u} A),
      (p hx K).hom ≫ ((F.mapDerivedCategorySingleFunctor x').app K).hom =
        ((shiftFunctor _ (1 : ℤ)).mapIso ((F.mapDerivedCategorySingleFunctor x).app K)).hom ≫
          (((DerivedCategory.singleFunctors _).shiftIso 1 x' x hx).app (F.obj K)).hom :=
    fun hx K => (Category.assoc _ _ _).trans (mapDerivedCategorySingleFunctor_shift F hx K)
  have h := iso_square_transport _ _ _ _ (hp ha M) _ _ _ _ (hp hb N)
    ((F.mapDerivedCategory.map σ)⟦(1 : ℤ)⟧')
  have h1 : F.mapDerivedCategory.map (shiftedSingleMap ha hb σ) =
      (p ha M).inv ≫ (F.mapDerivedCategory.map σ)⟦(1 : ℤ)⟧' ≫ (p hb N).hom := by
    have n := (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.naturality σ
    simp only [Functor.comp_map] at n
    simp only [p, shiftedSingleMap_eq, CategoryTheory.Functor.map_comp, Iso.trans_inv, Iso.trans_hom,
      Iso.symm_inv, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
      Category.assoc]
    rw [← reassoc_of% n, Iso.hom_inv_id_app_assoc]
  rw [tildeDerivedMap_eq (shiftedSingleMap ha hb σ), tildeDerivedMap_eq σ]
  dsimp only
  rw [h1]
  refine h.trans ?_
  simp only [CategoryTheory.Functor.map_comp, Functor.mapIso_inv,
    Functor.mapIso_hom, Iso.app_inv, Iso.app_hom, Category.assoc]
  rfl

/-- Unshifting `IsKoszulTraceDegreeZero` back to degree `0` to `-c`. -/
theorem isKoszulTraceDegreeZero_unshifted {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules)
    (T : P.Modules) {c : ℕ} {d : ℤ} (hd : 1 + (-1 - (c : ℤ)) = d)
    (ρ : R[i].obj ((D[C, 0]).obj L) ⟶ (D[P, d]).obj T)
    {A : Type u} [CommRing A] (r : Fin c → A) (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (hρ : IsKoszulTraceDegreeZero i L T hd ρ r a k sq ℓ t) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let q := Ideal.Quotient.mk I
    let i' := Spec.map (CommRingCat.ofHom q)
    let L' := ModuleCat.of B (ULift.{u} B)
    let B' := (ModuleCat.restrictScalars q).obj L'
    let A' := ModuleCat.of A A
    ∃ (σ₀ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj B' ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj A')
      (q_mod : koszulCochain r ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj A')
      (κ' : R[i'].obj ((D[Spec (CommRingCat.of B), 0]).obj ((tilde.functor (CommRingCat.of B)).obj L')) ⟶
        (D[Spec (CommRingCat.of A), -(c : ℤ)]).obj ((tilde.functor (CommRingCat.of A)).obj A')),
      koszulTopValue r q_mod = (-1 : A) ^ (c * (c - 1) / 2) ∧
      DerivedCategory.Q.map (koszulCochainAug r) ≫ σ₀ = DerivedCategory.Q.map q_mod ∧
      directImageBaseChange i i' a k ⟨sq.w⟩ 0 (N := (tilde.functor (CommRingCat.of B)).obj L') ℓ ≫ κ' =
        L[a].map (ρ ≫ (eqToIso (congrArg (fun z => (D[P, z]).obj T) (show d = -(c : ℤ) by omega))).hom) ≫
          isSchemeAffinePullSingle a (-(c : ℤ)) (N := (tilde.functor (CommRingCat.of A)).obj A') t ∧
      affineDirectImageUnit q 0 L' ≫ κ' = tildeDerivedMap σ₀ := by
  intro I B q i' L' B' A'
  obtain rfl : d = -(c : ℤ) := by omega
  have h1 := (isKoszulTraceDegreeZero_iff i L T hd ρ r a k sq ℓ t).mp hρ
  obtain ⟨hm_neg1, σ_mod, τ', hσ_mod, hbc_neg1, hunit_neg1⟩ :=
    (isSchemeAffineKoszulTrace_iff_unit i L T _ r a k sq ℓ t).mp h1
  obtain ⟨σ₀, q_mod, hq_top, _, hq_eq, hσ_shift⟩ :=
    (isKoszulTopEvaluation_iff_unshifted r A' ((-1 : A) ^ (c * (c - 1) / 2)) σ_mod).mp hσ_mod
  let ℓ' : (pullback k).obj L ≅ (tilde.functor (CommRingCat.of B)).obj L' := ℓ
  let t' : (pullback a).obj T ≅ (tilde.functor (CommRingCat.of A)).obj A' := t
  have hm_neg1' : IsIso (directImageBaseChange i i' a k ⟨sq.w⟩ (-1) ℓ') := hm_neg1
  have hshift_bc := directImageBaseChange_shift i i' a k ⟨sq.w⟩ (show 1 + (-1) = (0 : ℤ) by omega) ℓ'
  have hm0 : IsIso (directImageBaseChange i i' a k ⟨sq.w⟩ 0 ℓ') := by
    have hshift_iso : IsIso ((directImageBaseChange i i' a k ⟨sq.w⟩ 0 ℓ')⟦(1 : ℤ)⟧') := by
      have hLHS_iso : IsIso (L[a].map (R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 (-1) 0 (by omega)).inv.app L) ≫
            (R[i].commShiftIso (1 : ℤ)).hom.app ((D[C, 0]).obj L)) ≫
          ((L[a]).commShiftIso (1 : ℤ)).hom.app (R[i].obj ((D[C, 0]).obj L))) := inferInstance
      have hRHS_iso : IsIso (directImageBaseChange i i' a k ⟨sq.w⟩ (-1) ℓ' ≫
          R[i'].map (((DerivedCategory.singleFunctors (Spec (CommRingCat.of B)).Modules).shiftIso 1 (-1) 0 (by omega)).inv.app _) ≫
          (R[i'].commShiftIso (1 : ℤ)).hom.app _) := inferInstance
      have hshift_bc' : (L[a].map (R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 (-1) 0 (by omega)).inv.app L) ≫
            (R[i].commShiftIso (1 : ℤ)).hom.app ((D[C, 0]).obj L)) ≫
          ((L[a]).commShiftIso (1 : ℤ)).hom.app (R[i].obj ((D[C, 0]).obj L))) ≫
          (directImageBaseChange i i' a k ⟨sq.w⟩ 0 ℓ')⟦(1 : ℤ)⟧' =
        directImageBaseChange i i' a k ⟨sq.w⟩ (-1) ℓ' ≫
          R[i'].map (((DerivedCategory.singleFunctors (Spec (CommRingCat.of B)).Modules).shiftIso 1 (-1) 0 (by omega)).inv.app _) ≫
          (R[i'].commShiftIso (1 : ℤ)).hom.app _ := by
        rw [Category.assoc]
        exact hshift_bc
      rw [← hshift_bc'] at hRHS_iso
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hLHS_iso hRHS_iso
    exact isIso_of_reflects_iso _ (shiftFunctor (DerivedCategory (Spec (CommRingCat.of A)).Modules) (1 : ℤ))
  let κ' : R[i'].obj ((D[Spec (CommRingCat.of B), 0]).obj ((tilde.functor (CommRingCat.of B)).obj L')) ⟶
      (D[Spec (CommRingCat.of A), -(c : ℤ)]).obj ((tilde.functor (CommRingCat.of A)).obj A') :=
    inv (directImageBaseChange i i' a k ⟨sq.w⟩ 0 ℓ') ≫
      L[a].map ρ ≫ isSchemeAffinePullSingle a (-(c : ℤ)) t'
  have hκ_bc : directImageBaseChange i i' a k ⟨sq.w⟩ 0 ℓ' ≫ κ' =
      L[a].map ρ ≫ isSchemeAffinePullSingle a (-(c : ℤ)) t' := by
    dsimp only [κ']
    rw [IsIso.hom_inv_id_assoc]
  have hκ_shift_eq : shiftedPushforwardMap i' (show 1 + (-1) = (0 : ℤ) by omega) hd κ' = τ' := by
    rw [← cancel_epi (directImageBaseChange i i' a k ⟨sq.w⟩ (-1) ℓ')]
    rw [hbc_neg1, shiftedPushforwardMap_eq, shiftedPushforwardMap_eq,
      ← rightDerivedPushforward_commShiftIso_eq_stacks i 1,
      ← rightDerivedPushforward_commShiftIso_eq_stacks i' 1]
    have hps_t := isSchemeAffinePullSingle_shift a hd t'
    calc
      directImageBaseChange i i' a k ⟨sq.w⟩ (-1) ℓ' ≫
          R[i'].map (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by omega)).inv.app _) ≫
          (R[i'].commShiftIso (1 : ℤ)).hom.app _ ≫ (κ')⟦(1 : ℤ)⟧' ≫
          ((DerivedCategory.singleFunctors _).shiftIso 1 (-1 - c) (-(c : ℤ)) hd).hom.app _
        = (directImageBaseChange i i' a k ⟨sq.w⟩ (-1) ℓ' ≫
            R[i'].map (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by omega)).inv.app _) ≫
            (R[i'].commShiftIso (1 : ℤ)).hom.app _) ≫ (κ')⟦(1 : ℤ)⟧' ≫
            ((DerivedCategory.singleFunctors _).shiftIso 1 (-1 - c) (-(c : ℤ)) hd).hom.app _ := by
          simp only [Category.assoc]
      _ = (L[a].map (R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 (-1) 0 (by omega)).inv.app L) ≫
              (R[i].commShiftIso (1 : ℤ)).hom.app ((D[C, 0]).obj L)) ≫
            ((L[a]).commShiftIso (1 : ℤ)).hom.app (R[i].obj ((D[C, 0]).obj L)) ≫
            (directImageBaseChange i i' a k ⟨sq.w⟩ 0 ℓ')⟦(1 : ℤ)⟧') ≫ (κ')⟦(1 : ℤ)⟧' ≫
            ((DerivedCategory.singleFunctors _).shiftIso 1 (-1 - c) (-(c : ℤ)) hd).hom.app _ := by
          rw [← hshift_bc]
      _ = L[a].map (R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 (-1) 0 (by omega)).inv.app L) ≫
              (R[i].commShiftIso (1 : ℤ)).hom.app ((D[C, 0]).obj L)) ≫
            ((L[a]).commShiftIso (1 : ℤ)).hom.app (R[i].obj ((D[C, 0]).obj L)) ≫
            (directImageBaseChange i i' a k ⟨sq.w⟩ 0 ℓ' ≫ κ')⟦(1 : ℤ)⟧' ≫
            ((DerivedCategory.singleFunctors _).shiftIso 1 (-1 - c) (-(c : ℤ)) hd).hom.app _ := by
          simp only [Functor.map_comp, Category.assoc]
      _ = L[a].map (R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 (-1) 0 (by omega)).inv.app L) ≫
              (R[i].commShiftIso (1 : ℤ)).hom.app ((D[C, 0]).obj L)) ≫
            (((L[a]).commShiftIso (1 : ℤ)).hom.app (R[i].obj ((D[C, 0]).obj L)) ≫
              (L[a].map ρ)⟦(1 : ℤ)⟧') ≫
            (isSchemeAffinePullSingle a (-(c : ℤ)) t')⟦(1 : ℤ)⟧' ≫
            ((DerivedCategory.singleFunctors _).shiftIso 1 (-1 - c) (-(c : ℤ)) hd).hom.app _ := by
          rw [hκ_bc]
          simp only [Functor.map_comp, Category.assoc]
      _ = L[a].map (R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 (-1) 0 (by omega)).inv.app L) ≫
              (R[i].commShiftIso (1 : ℤ)).hom.app ((D[C, 0]).obj L)) ≫
            (L[a].map (ρ⟦(1 : ℤ)⟧') ≫
              ((L[a]).commShiftIso (1 : ℤ)).hom.app ((D[P, -(c : ℤ)]).obj T)) ≫
            (isSchemeAffinePullSingle a (-(c : ℤ)) t')⟦(1 : ℤ)⟧' ≫
            ((DerivedCategory.singleFunctors _).shiftIso 1 (-1 - c) (-(c : ℤ)) hd).hom.app _ := by
          have hnat := ((L[a]).commShiftIso (1 : ℤ)).hom.naturality ρ
          dsimp only [Functor.comp_map] at hnat
          rw [hnat]
      _ = L[a].map (R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 (-1) 0 (by omega)).inv.app L) ≫
              (R[i].commShiftIso (1 : ℤ)).hom.app ((D[C, 0]).obj L) ≫ ρ⟦(1 : ℤ)⟧' ≫
              ((DerivedCategory.singleFunctors P.Modules).shiftIso 1 (-1 - c) (-(c : ℤ)) hd).hom.app T) ≫
            isSchemeAffinePullSingle a (-1 - (c : ℤ)) t' := by
          simp only [Functor.map_comp, Category.assoc]
          rw [← hps_t]
  let σ₀' : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj B' ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj A' := σ₀
  have hunit_shift : affineDirectImageUnit q 0 L' ≫ κ' = tildeDerivedMap σ₀' := by
    apply (shiftFunctor (DerivedCategory (Spec (CommRingCat.of A)).Modules) (1 : ℤ)).map_injective
    rw [← cancel_epi (((DerivedCategory.singleFunctors (Spec (CommRingCat.of A)).Modules).shiftIso 1 (-1) 0 (by omega)).inv.app _),
      ← cancel_mono (((DerivedCategory.singleFunctors (Spec (CommRingCat.of A)).Modules).shiftIso 1 (-1 - c) (-(c : ℤ)) hd).hom.app _)]
    have hRHS : ((DerivedCategory.singleFunctors (Spec (CommRingCat.of A)).Modules).shiftIso 1 (-1) 0 (by omega)).inv.app _ ≫
          (tildeDerivedMap σ₀')⟦(1 : ℤ)⟧' ≫
          ((DerivedCategory.singleFunctors (Spec (CommRingCat.of A)).Modules).shiftIso 1 (-1 - c) (-(c : ℤ)) hd).hom.app _ =
        tildeDerivedMap σ_mod := by
      have hsh : shiftedSingleMap (show 1 + (-1) = (0 : ℤ) by omega) hd σ₀' = σ_mod := hσ_shift
      rw [← hsh]
      exact (tildeDerivedMap_shift (show 1 + (-1) = (0 : ℤ) by omega) hd σ₀').symm
    have hLHS_unit := affineDirectImageUnit_shift_eq q (show 1 + (-1) = (0 : ℤ) by omega) L'
    have hLHS : ((DerivedCategory.singleFunctors (Spec (CommRingCat.of A)).Modules).shiftIso 1 (-1) 0 (by omega)).inv.app _ ≫
          (affineDirectImageUnit q 0 L' ≫ κ')⟦(1 : ℤ)⟧' ≫
          ((DerivedCategory.singleFunctors (Spec (CommRingCat.of A)).Modules).shiftIso 1 (-1 - c) (-(c : ℤ)) hd).hom.app _ =
        affineDirectImageUnit q (-1) L' ≫ shiftedPushforwardMap i' (show 1 + (-1) = (0 : ℤ) by omega) hd κ' := by
      rw [← cancel_epi (((DerivedCategory.singleFunctors (Spec (CommRingCat.of A)).Modules).shiftIso 1 (-1) 0 (by omega)).hom.app _),
        Iso.hom_inv_id_app_assoc, reassoc_of% hLHS_unit, shiftedPushforwardMap_eq,
        ← rightDerivedPushforward_commShiftIso_eq_stacks i' 1]
      rw [← Functor.map_comp_assoc (F := R[i']), Iso.hom_inv_id_app]
      erw [R[i'].map_id]
      rw [Category.id_comp, Iso.inv_hom_id_app_assoc, Functor.map_comp, Category.assoc]
    simp only [Category.assoc]
    rw [hLHS, hRHS, hκ_shift_eq, hunit_neg1]
  refine ⟨σ₀', q_mod, κ', hq_top, hq_eq, ?_, hunit_shift⟩
  simpa using hκ_bc

end HodgeAtoms
