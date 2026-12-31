module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_ext_vanishing
import StacksFrontier.AlgebraicGeometry.Perfect.PerfectApproximation.KoszulLiftSheaf
import StacksFrontier.AlgebraicGeometry.Modules.TildeExactness
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange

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

/-- A set of maps with at most one element is transported along isomorphisms. -/
theorem subsingleton_hom_of_iso {E : Type*} [Category E] {X X' Y Y' : E} (p : X ≅ X') (q : Y ≅ Y')
    (h : Subsingleton (X' ⟶ Y')) : Subsingleton (X ⟶ Y) :=
  (Iso.homCongr p q).subsingleton

/-- For a weakly regular sequence of length `c` the maps in the derived category from the quotient in
degree `0` to the ring in degree `0`, of a degree smaller than `c`, vanish. -/
theorem subsingleton_shiftedHom_quotient_of_isWeaklyRegular {A : Type u} [CommRing A] {c : ℕ}
    (r : Fin c → A) (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r)) (J : Ideal A)
    (hJ : J = Ideal.ofList (List.ofFn r)) (m : ℤ) (hm : m < c) :
    Subsingleton (ShiftedHom
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (ULift.{u} (A ⧸ J))))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) m) := by
  subst hJ
  have : Module.Invertible (A ⧸ Ideal.ofList (List.ofFn r)) (ULift.{u} (A ⧸ Ideal.ofList (List.ofFn r))) :=
    Module.Invertible.congr ULift.moduleEquiv.symm
  obtain ⟨h1, h2⟩ := weaklyRegularExtVanishing r hreg A (ULift.{u} (A ⧸ Ideal.ofList (List.ofFn r))) m
    hm.ne
  by_cases h0 : 0 ≤ m
  · have h3 := h1 h0
    lift m to ℕ using h0
    rw [Int.toNat_natCast] at h3
    exact ⟨fun x y => Abelian.Ext.homEquiv.symm.injective ((h3 _).trans (h3 _).symm)⟩
  · have h3 := h2 (not_le.mp h0)
    exact (Localization.SmallShiftedHom.equiv
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) DerivedCategory.Q).symm.subsingleton

/-- Maps between one-term complexes in degrees `-1` and `-1 - c`, in terms of degree `0`. -/
theorem subsingleton_shiftedHom_single {E : Type*} [Category E] [Abelian E] [HasDerivedCategory E]
    (X Y : E) (c n : ℤ)
    (h : Subsingleton (ShiftedHom ((DerivedCategory.singleFunctor E 0).obj X)
      ((DerivedCategory.singleFunctor E 0).obj Y) (c + n))) :
    Subsingleton (ShiftedHom ((DerivedCategory.singleFunctor E (-1)).obj X)
      ((DerivedCategory.singleFunctor E (-1 - c)).obj Y) n) := by
  let s := DerivedCategory.singleFunctors E
  let p : (s.functor (-1)).obj X ≅ ((s.functor 0).obj X)⟦(1 : ℤ)⟧ :=
    ((s.shiftIso 1 (-1) 0 (by omega)).app X).symm
  let q : ((s.functor (-1 - c)).obj Y)⟦n⟧ ≅ (((s.functor 0).obj Y)⟦c + n⟧)⟦(1 : ℤ)⟧ :=
    (s.shiftIso n (-1 - c - n) (-1 - c) (by omega)).app Y ≪≫
      ((s.shiftIso 1 (-1 - c - n) (-(c + n)) (by omega)).app Y).symm ≪≫
      (shiftFunctor (DerivedCategory E) (1 : ℤ)).mapIso
        ((s.shiftIso (c + n) (-(c + n)) 0 (by omega)).app Y).symm
  exact subsingleton_hom_of_iso p q
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (DerivedCategory E) (1 : ℤ))).homEquiv.symm.subsingleton)

/-- A fully faithful functor that commutes with shifts preserves the vanishing of maps of a degree. -/
theorem subsingleton_shiftedHom_map {E E' : Type*} [Category E] [Category E'] [HasShift E ℤ]
    [HasShift E' ℤ] (F : E ⥤ E') [F.CommShift ℤ] (hF : F.FullyFaithful) {X Y : E} {X' Y' : E'}
    (p : F.obj X ≅ X') (q : F.obj Y ≅ Y') (n : ℤ) (h : Subsingleton (ShiftedHom X Y n)) :
    Subsingleton (ShiftedHom X' Y' n) :=
  subsingleton_hom_of_iso p.symm ((shiftFunctor E' n).mapIso q.symm ≪≫ ((F.commShiftIso n).app Y).symm)
    hF.homEquiv.symm.subsingleton

/-- On an affine scheme there are no maps of negative degree from the sheaf of the quotient by a weakly
regular sequence of length `c`, in degree `-1`, to the structure sheaf in degree `-1 - c`. -/
theorem subsingleton_shiftedHom_tilde_of_isWeaklyRegular {A : Type u} [CommRing A] {c : ℕ}
    (r : Fin c → A) (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r)) (n : ℤ) (hn : n < 0) :
    Subsingleton (ShiftedHom
      ((D[Spec (CommRingCat.of A), -1]).obj ((tilde.functor (CommRingCat.of A)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))))
      ((D[Spec (CommRingCat.of A), -1 - c]).obj (tilde (ModuleCat.of A A))) n) := by
  have : (tilde.functor (CommRingCat.of A)).Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  have : Limits.PreservesFiniteLimits (tilde.functor (CommRingCat.of A)) :=
    Stacks.AlgebraicGeometry.tilde.preservesFiniteLimits _
  have : (tilde.functor (CommRingCat.of A)).IsLeftAdjoint :=
    (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  have : Limits.PreservesFiniteColimits (tilde.functor (CommRingCat.of A)) := inferInstance
  exact subsingleton_shiftedHom_map (tilde.functor (CommRingCat.of A)).mapDerivedCategory
    (Stacks.AffineTilde.mapDerivedCategoryTildeFullyFaithful (CommRingCat.of A))
    (((tilde.functor (CommRingCat.of A)).mapDerivedCategorySingleFunctor (-1)).app _)
    (((tilde.functor (CommRingCat.of A)).mapDerivedCategorySingleFunctor (-1 - c)).app _) n
    (subsingleton_shiftedHom_single _ _ c n
      (subsingleton_shiftedHom_quotient_of_isWeaklyRegular r hreg _
        (koszulSequenceIdeal_eq_functionalRange _ r) (c + n) (by omega)))

end HodgeAtoms
