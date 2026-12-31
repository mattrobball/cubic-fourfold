module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.LocalFiniteFreeModels
import StacksFrontier.Topology.Sheaves.Cohomology.KFlatAndDerivedPullback.RestrictionIsPullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HodgeAtoms.Nodes.Concepts

universe u d

/-- An object of the derived category of `𝒪_X`-modules is perfect when it is represented by
a complex which, Zariski locally around every point, is quasi-isomorphic to a bounded complex
of finite locally free modules (Stacks, Tag 08CM). -/
@[blueprint "change.4012f7866591466102c6d7e3"]
def schemeDerivedIsPerfect {X : Scheme.{u}} [hD : HasDerivedCategory.{d} X.Modules] :
    ObjectProperty (DerivedCategory X.Modules) :=
  @Stacks.AlgebraicGeometry.RingedSpace.IsPerfect X.toRingedSpace hD

/-- Perfectness on a scheme is equivalent to the existence of bounded finite locally free
models on open neighborhoods, measured by derived isomorphisms after open pullback. -/
theorem schemeDerivedIsPerfect_iff {X : Scheme.{u}} [hD : HasDerivedCategory.{d} X.Modules]
    (K : DerivedCategory X.Modules) :
    schemeDerivedIsPerfect K ↔
      ∃ L : CochainComplex X.Modules ℤ, Nonempty ((DerivedCategory.Q).obj L ≅ K) ∧
        ∀ x : X, ∃ (U : X.Opens) (_hx : x ∈ U) (a b : ℤ) (E : CochainComplex U.toScheme.Modules ℤ),
          (∀ n : ℤ, n < a ∨ b < n → IsZero (E.X n)) ∧
          (∀ n : ℤ, Scheme.Modules.isFiniteLocallyFree U.toScheme (E.X n)) ∧
          Nonempty ((@DerivedCategory.Q U.toScheme.Modules _ _
                (HasDerivedCategory.standard _)).obj
                (((Scheme.Modules.pullback U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) ≅
              (@DerivedCategory.Q U.toScheme.Modules _ _ (HasDerivedCategory.standard _)).obj E) := by
  have termFiniteLocallyFree_iff (X : Scheme.{u}) (M : X.Modules) :
      Scheme.Modules.isFiniteLocallyFree X M ↔
        Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree
          (R := Stacks.StrictlyPerfect.structureSheafOfRings X.toRingedSpace) M := by
    refine (_root_.SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      (R := X.sheaf) M).trans ?_
    constructor
    · intro h
      exact Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.mk.{u, u, u} h
    · intro h
      exact h.exists_isFiniteLocallyFreeData
  let hstalk (x : X.toRingedSpace.carrier) :
    IsLocalRing (CategoryTheory.ToType (X.toRingedSpace.presheaf.stalk x)) :=
    show IsLocalRing (CategoryTheory.ToType (X.toLocallyRingedSpace.presheaf.stalk x)) from
      inferInstance
  let hlocal (U : Opens X.toRingedSpace.carrier) :
    HasDerivedCategory (Stacks.StrictlyPerfect.OXMod (X.toRingedSpace.restrict U.isOpenEmbedding)) :=
    HasDerivedCategory.standard _
  have h := (@Stacks.AlgebraicGeometry.RingedSpace.isPerfect_tfae X.toRingedSpace hstalk hD hlocal K).out 1 2
  let restrictIso (U : X.Opens) (L : CochainComplex X.Modules ℤ) :=
    let F : X.Modules ⥤ U.toScheme.Modules := Stacks.AlgebraicGeometry.RingedSpace.restrictModules X.toRingedSpace U
    haveI : F.PreservesZeroMorphisms :=
      show (Stacks.AlgebraicGeometry.RingedSpace.restrictModules X.toRingedSpace U).PreservesZeroMorphisms from inferInstance
    let e : F ≅ Scheme.Modules.pullback U.ι :=
      Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.restrictModulesIsoPullback X.toRingedSpace U
    let Q : CochainComplex U.toScheme.Modules ℤ ⥤ _ :=
      @DerivedCategory.Q U.toScheme.Modules _ _ (HasDerivedCategory.standard _)
    let eL := (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app L
    let R : CochainComplex U.toScheme.Modules ℤ := Stacks.AlgebraicGeometry.RingedSpace.restrictComplex L U
    let P : CochainComplex U.toScheme.Modules ℤ :=
      ((Scheme.Modules.pullback U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj L
    Q.mapIso (X := R) (Y := P) eL
  refine h.trans ?_
  constructor
  · rintro ⟨L, hL, I, U, hU, hloc⟩
    refine ⟨L, hL, fun x => ?_⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU ▸ (show x ∈ (⊤ : X.Opens) from trivial))
    obtain ⟨E, hfin, hterms, ⟨e⟩⟩ := hloc i
    obtain ⟨a, ha⟩ := hfin.bddBelow
    obtain ⟨b, hb⟩ := hfin.bddAbove
    refine ⟨U i, hi, a, b, E, ?_, ?_, ?_⟩
    · intro n hn
      by_contra hzero
      have hn' : n ∈ {j : ℤ | ¬ IsZero (E.X j)} := hzero
      exact hn.elim (fun h => (not_lt_of_ge (ha hn')) h)
        (fun h => (not_lt_of_ge (hb hn')) h)
    · intro n
      exact (termFiniteLocallyFree_iff (Scheme.Opens.toScheme (U i : X.Opens)) (E.X n)).mpr
        (hterms n)
    · exact ⟨(restrictIso (U i) L).symm.trans e.symm⟩
  · rintro ⟨L, hL, hloc⟩
    classical
    choose U hx a b E hbound hterms hiso using hloc
    refine ⟨L, hL, X, U, top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩, fun x => ?_⟩
    refine ⟨E x, (Set.finite_Icc (a x) (b x)).subset ?_, ?_, ?_⟩
    · intro n hn
      exact ⟨le_of_not_gt fun h => hn (hbound x n (.inl h)),
        le_of_not_gt fun h => hn (hbound x n (.inr h))⟩
    · exact fun n => (termFiniteLocallyFree_iff (U x).toScheme ((E x).X n)).mp (hterms x n)
    · exact (hiso x).map fun e => e.symm.trans (restrictIso (U x) L).symm

end HodgeAtoms.Nodes.Concepts

end
