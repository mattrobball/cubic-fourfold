module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.WeilData
public import Mathlib.Analysis.Complex.Basic
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.RealizationChowBridge
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CycleClassExteriorProduct
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.EquidimensionalCorrespondence
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.RegularImmersionFactorSelfIntersection
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.DimensionDecompositionBasePoint
import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_pullback_tauCeti

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

universe u

local notation "S" => Spec (CommRingCat.of ℂ)

/-- **Surjectivity of the reading in codimension** for a smooth scheme of constant relative
dimension `n`: every class in codimension `c` is the reading of a class of dimension `n - c`. -/
theorem Chow.exists_chowGroupToCodimension_eq_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ (Stacks.Chow.fieldChowSituation k).S) [LocallyOfFiniteType sX] [Smooth sX] {n : ℕ}
    (hX : Stacks.AlgebraicGeometry.RelativeDimension sX n) (m c : ℤ)
    (hm : m = (n : ℤ) - c) (β : Stacks.Chow.codimensionChowGroup k sX c) :
    ∃ α : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation k) sX m,
      Stacks.WeilCohomology.chowGroupToCodimension sX m c α = β := by
  subst hm
  have := (Stacks.WeilCohomology.isClopenDecomposition_dimPart sX).isProper_ι n
  refine ⟨Stacks.Chow.properChowPushforward (Stacks.Chow.fieldChowSituation k)
    (Stacks.WeilCohomology.partBase sX n) sX
    (Stacks.WeilCohomology.dimPart sX n).ι rfl _
    (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
    (β n), ?_⟩
  funext e
  by_cases h : e = n
  · subst h
    rw [Stacks.WeilCohomology.chowGroupToCodimension_apply_of_eq _ _ _ _ _ rfl,
      Stacks.Chow.chowGroupRestrict_properChowPushforward_opens_self]
    rfl
  · have := Stacks.WeilCohomology.isEmpty_dimPart_of_ne sX hX h
    exact @Subsingleton.elim _ (Stacks.Chow.subsingleton_chowGroup_of_isEmpty _ _ _) _ _

/-- Reading in codimension is unchanged when the dimension index is transported along an
equality. -/
theorem Chow.chowGroupToCodimension_chowGroupCast {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ (Stacks.Chow.fieldChowSituation k).S) [LocallyOfFiniteType sX] [Smooth sX]
    {a b : ℤ} (h : a = b) (c : ℤ)
    (x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation k) sX a) :
    Stacks.WeilCohomology.chowGroupToCodimension sX b c
        (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation k) sX h x) =
      Stacks.WeilCohomology.chowGroupToCodimension sX a c x := by
  subst h
  rfl

/-- The comparison of Chow groups over a field commutes with a change of dimension index. -/
theorem Chow.tauCeti_chowEquiv_cast {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX] [IsLocallyNoetherian X]
    {a b : ℤ} (h : a = b) (z : TauCeti.AlgebraicGeometry.Chow.ChowGroup X a) :
    tauCeti_chowEquiv sX b (h ▸ z) =
      Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation k) sX h
        (tauCeti_chowEquiv sX a z) := by
  subst h
  rfl

/-- Let `p : R ⟶ X` and `p' : R ⟶ X'` be smooth and `σ` a section of `p`, over the complex numbers.
There is a retraction `s` of the flat pullback `p^*` on Chow groups such that `s ∘ p'^*` is the Gysin
pullback along `σ ≫ p'`. -/
theorem Chow.exists_section_retraction_gysin (X X' R : Over S)
    (m m' e e' : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension m' X'.hom]
    [Smooth X.hom] [Smooth X'.hom] [IsSeparated X.hom] [IsSeparated X'.hom] [QuasiCompact X.hom] [QuasiCompact X'.hom]
    [IsSeparated R.hom] [QuasiCompact R.hom]
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian X'.left] [IsLocallyNoetherian R.left]
    [LocallyOfFiniteType (X.left ↘ S)] [LocallyOfFiniteType (X'.left ↘ S)] [LocallyOfFiniteType (R.left ↘ S)]
    (p : R ⟶ X) (p' : R ⟶ X') [SmoothOfRelativeDimension e p.left] [SmoothOfRelativeDimension e' p'.left]
    [p.left.IsOver S] [p'.left.IsOver S] [Flat p.left] [Flat p'.left]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension e p.left]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension e' p'.left]
    (σ : X ⟶ R) (hσ : σ ≫ p = 𝟙 X) [LocallyOfFiniteType (σ ≫ p').left] (c k k' : ℕ) (h : c + k = m) (h' : c + k' = m')
    (hk : (k' : ℤ) + e' = k + e) :
    ∃ s : TauCeti.AlgebraicGeometry.Chow.ChowGroup R.left ((k : ℤ) + e) →+
        TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ),
      (∀ x, s (Chow.ChowGroup.flatPullback ℂ p.left e (n := k) x) = x) ∧
      ∀ x', chowGroupToCodimension X.hom k c (tauCeti_chowEquiv X.hom k
          (s (hk ▸ Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k') x'))) =
        Stacks.Chow.codimensionGysin X.hom X'.hom (Over.w (σ ≫ p')) c
          (chowGroupToCodimension X'.hom k' c (tauCeti_chowEquiv X'.hom k' x')) := by
  classical
  have hdimX : Stacks.AlgebraicGeometry.RelativeDimension X.hom m :=
    Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension m X.hom
  have hdimX' : Stacks.AlgebraicGeometry.RelativeDimension X'.hom m' :=
    Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension m' X'.hom
  have : Smooth p.left := SmoothOfRelativeDimension.smooth e p.left
  have : Smooth p'.left := SmoothOfRelativeDimension.smooth e' p'.left
  have hdimp : Stacks.AlgebraicGeometry.RelativeDimension p.left e :=
    Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension e p.left
  have hdimp' : Stacks.AlgebraicGeometry.RelativeDimension p'.left e' :=
    Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension e' p'.left
  have : Smooth R.hom := by
    rw [← Over.w p]
    infer_instance
  have hdimR : Stacks.AlgebraicGeometry.RelativeDimension R.hom (m + e) := by
    have hcomp : Stacks.AlgebraicGeometry.RelativeDimension (p.left ≫ X.hom) (e + m) :=
      Stacks.AlgebraicGeometry.RelativeDimension.comp_of_flat p.left X.hom hdimp hdimX
    have hcomp' : Stacks.AlgebraicGeometry.RelativeDimension (p.left ≫ X.hom) (m + e) := by
      rw [← Nat.add_comm e m]
      exact hcomp
    exact Stacks.AlgebraicGeometry.RelativeDimension.congr (Over.w p) hcomp'
  have hdimR' : Stacks.AlgebraicGeometry.RelativeDimension R.hom (m' + e') := by
    have hcomp : Stacks.AlgebraicGeometry.RelativeDimension (p'.left ≫ X'.hom) (e' + m') :=
      Stacks.AlgebraicGeometry.RelativeDimension.comp_of_flat p'.left X'.hom hdimp' hdimX'
    have hcomp' : Stacks.AlgebraicGeometry.RelativeDimension (p'.left ≫ X'.hom) (m' + e') := by
      rw [← Nat.add_comm e' m']
      exact hcomp
    exact Stacks.AlgebraicGeometry.RelativeDimension.congr (Over.w p') hcomp'
  have : LocallyOfFiniteType σ.left :=
    AlgebraicGeometry.locallyOfFiniteType_of_comp σ.left p'.left
  let eX : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) X.hom (k : ℤ) ≃+
      Stacks.Chow.codimensionChowGroup ℂ X.hom c :=
    AddEquiv.ofBijective (Stacks.WeilCohomology.chowGroupToCodimension X.hom (k : ℤ) c) (by
      constructor
      · exact Stacks.Chow.chowGroupToCodimension_injective_of_relativeDimension X.hom hdimX
          (e := m) (m := (k : ℤ)) (c := c) (by omega)
      · intro β
        obtain ⟨α, hα⟩ := Chow.exists_chowGroupToCodimension_eq_of_smooth X.hom hdimX (k : ℤ) c
          (by omega) β
        exact ⟨α, hα⟩)
  let readR : TauCeti.AlgebraicGeometry.Chow.ChowGroup R.left ((k : ℤ) + e) →+
      Stacks.Chow.codimensionChowGroup ℂ R.hom c :=
    (Stacks.WeilCohomology.chowGroupToCodimension R.hom ((k : ℤ) + e) c).comp
      (tauCeti_chowEquiv R.hom ((k : ℤ) + e)).toAddMonoidHom
  let s : TauCeti.AlgebraicGeometry.Chow.ChowGroup R.left ((k : ℤ) + e) →+
      TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ) :=
    ((tauCeti_chowEquiv X.hom (k : ℤ)).symm.toAddMonoidHom).comp
      ((eX.symm.toAddMonoidHom).comp
        ((Stacks.Chow.codimensionGysin X.hom R.hom (Over.w σ) c).comp readR))
  have hread_s : ∀ z : TauCeti.AlgebraicGeometry.Chow.ChowGroup R.left ((k : ℤ) + e),
      Stacks.WeilCohomology.chowGroupToCodimension X.hom (k : ℤ) c
          (tauCeti_chowEquiv X.hom (k : ℤ) (s z)) =
        Stacks.Chow.codimensionGysin X.hom R.hom (Over.w σ) c (readR z) := by
    intro z
    have htau : tauCeti_chowEquiv X.hom (k : ℤ) (s z) =
        eX.symm (Stacks.Chow.codimensionGysin X.hom R.hom (Over.w σ) c (readR z)) := by
      dsimp only [s]
      exact (tauCeti_chowEquiv X.hom (k : ℤ)).apply_symm_apply _
    rw [htau]
    exact eX.apply_symm_apply _
  refine ⟨s, ?_, ?_⟩
  · intro x
    apply (tauCeti_chowEquiv X.hom (k : ℤ)).injective
    apply Stacks.Chow.chowGroupToCodimension_injective_of_relativeDimension X.hom hdimX
      (e := m) (m := (k : ℤ)) (c := c) (by omega)
    rw [hread_s]
    have hread_p : readR (Chow.ChowGroup.flatPullback ℂ p.left e (n := k) x) =
        Stacks.WeilCohomology.chowGroupToCodimension R.hom ((k : ℤ) + e) c
          (Stacks.Chow.flatPullbackChowOfRelativeDimension (Stacks.Chow.fieldChowSituation ℂ)
            R.hom X.hom p.left (Over.w p) e
            (HodgeAtoms.Stack.stacksRelativeDimension_of_pureRelativeDimension p.left e) (k : ℤ)
            (tauCeti_chowEquiv X.hom (k : ℤ) x)) := by
      change Stacks.WeilCohomology.chowGroupToCodimension R.hom ((k : ℤ) + e) c
        (tauCeti_chowEquiv R.hom ((k : ℤ) + e)
          (Chow.ChowGroup.flatPullback ℂ p.left e (n := k) x)) = _
      have hflat := HodgeAtoms.Stack.tauCeti_chowEquiv_flatPullback (k := ℂ)
        (X := R.left) (Y := X.left) (f := p.left) (r := e) (n := (k : ℤ)) (a := x)
      exact congrArg (Stacks.WeilCohomology.chowGroupToCodimension R.hom ((k : ℤ) + e) c)
        hflat
    have hread_flat : Stacks.WeilCohomology.chowGroupToCodimension R.hom ((k : ℤ) + e) c
        (Stacks.Chow.flatPullbackChowOfRelativeDimension (Stacks.Chow.fieldChowSituation ℂ)
          R.hom X.hom p.left (Over.w p) e
          (HodgeAtoms.Stack.stacksRelativeDimension_of_pureRelativeDimension p.left e) (k : ℤ)
          (tauCeti_chowEquiv X.hom (k : ℤ) x)) =
        Stacks.Chow.codimensionGysin R.hom X.hom (Over.w p) c
          (Stacks.WeilCohomology.chowGroupToCodimension X.hom (k : ℤ) c
            (tauCeti_chowEquiv X.hom (k : ℤ) x)) := by
      have hkey := Stacks.WeilCohomology.codimensionGysin_chowGroupToCodimension_of_flat'
        (k := ℂ) (sX := R.hom) (sY := X.hom) (f := p.left) (hf := Over.w p)
        (d := m + e) (e := m) (t := e) hdimR hdimX hdimp (by omega)
        (k : ℤ) c (by omega : (k : ℤ) = (m : ℤ) - c)
        (tauCeti_chowEquiv X.hom (k : ℤ) x)
      exact hkey.symm
    rw [hread_p, hread_flat]
    have hleft : σ.left ≫ p.left = 𝟙 X.left := congrArg Over.Hom.left hσ
    have hcomp := Stacks.Chow.codimensionGysin_comp (k := ℂ)
      (X := X.left) (Y := R.left) (Z := X.left)
      (sX := X.hom) (sY := R.hom) (sZ := X.hom)
      (f := σ.left) (hf := Over.w σ) (g := p.left) (hg := Over.w p) c
      (Stacks.WeilCohomology.chowGroupToCodimension X.hom (k : ℤ) c
        (tauCeti_chowEquiv X.hom (k : ℤ) x))
    have hgidin : Stacks.Chow.codimensionGysin X.hom X.hom
        (f := σ.left ≫ p.left) (hf := by rw [Category.assoc, Over.w p, Over.w σ]) c
        (Stacks.WeilCohomology.chowGroupToCodimension X.hom (k : ℤ) c
          (tauCeti_chowEquiv X.hom (k : ℤ) x)) =
        Stacks.WeilCohomology.chowGroupToCodimension X.hom (k : ℤ) c
          (tauCeti_chowEquiv X.hom (k : ℤ) x) := by
      have : LocallyOfFiniteType (σ.left ≫ p.left) := by
        rw [hleft]; infer_instance
      rw [Stacks.Chow.codimensionGysin_congr X.hom X.hom hleft
          (by rw [Category.assoc, Over.w p, Over.w σ]) (Category.id_comp X.hom) c
          (Stacks.WeilCohomology.chowGroupToCodimension X.hom (k : ℤ) c
            (tauCeti_chowEquiv X.hom (k : ℤ) x)),
        Stacks.Chow.codimensionGysin_id X.hom c
          (Stacks.WeilCohomology.chowGroupToCodimension X.hom (k : ℤ) c
            (tauCeti_chowEquiv X.hom (k : ℤ) x))]
    rw [hgidin] at hcomp
    exact hcomp.symm
  · intro x'
    rw [hread_s]
    have hcast_tau : tauCeti_chowEquiv R.hom ((k : ℤ) + e)
        (hk ▸ Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k') x') =
        Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation ℂ) R.hom hk
          (tauCeti_chowEquiv R.hom ((k' : ℤ) + e')
            (Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k') x')) := by
      exact Chow.tauCeti_chowEquiv_cast R.hom hk
        (Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k') x')
    have hread_cast : readR (hk ▸ Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k') x') =
        Stacks.WeilCohomology.chowGroupToCodimension R.hom ((k' : ℤ) + e') c
          (tauCeti_chowEquiv R.hom ((k' : ℤ) + e')
            (Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k') x')) := by
      change Stacks.WeilCohomology.chowGroupToCodimension R.hom ((k : ℤ) + e) c
        (tauCeti_chowEquiv R.hom ((k : ℤ) + e)
          (hk ▸ Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k') x')) = _
      rw [hcast_tau, Chow.chowGroupToCodimension_chowGroupCast R.hom hk c
        (tauCeti_chowEquiv R.hom ((k' : ℤ) + e')
          (Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k') x'))]
    have hflat' : tauCeti_chowEquiv R.hom ((k' : ℤ) + e')
        (Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k') x') =
        Stacks.Chow.flatPullbackChowOfRelativeDimension (Stacks.Chow.fieldChowSituation ℂ)
          R.hom X'.hom p'.left (Over.w p') e'
          (HodgeAtoms.Stack.stacksRelativeDimension_of_pureRelativeDimension p'.left e') (k' : ℤ)
          (tauCeti_chowEquiv X'.hom (k' : ℤ) x') := by
      exact HodgeAtoms.Stack.tauCeti_chowEquiv_flatPullback (k := ℂ)
        (X := R.left) (Y := X'.left) (f := p'.left) (r := e') (n := (k' : ℤ)) (a := x')
    have hread'_flat : Stacks.WeilCohomology.chowGroupToCodimension R.hom ((k' : ℤ) + e') c
        (Stacks.Chow.flatPullbackChowOfRelativeDimension (Stacks.Chow.fieldChowSituation ℂ)
          R.hom X'.hom p'.left (Over.w p') e'
          (HodgeAtoms.Stack.stacksRelativeDimension_of_pureRelativeDimension p'.left e') (k' : ℤ)
          (tauCeti_chowEquiv X'.hom (k' : ℤ) x')) =
        Stacks.Chow.codimensionGysin R.hom X'.hom (Over.w p') c
          (Stacks.WeilCohomology.chowGroupToCodimension X'.hom (k' : ℤ) c
            (tauCeti_chowEquiv X'.hom (k' : ℤ) x')) := by
      have hkey := Stacks.WeilCohomology.codimensionGysin_chowGroupToCodimension_of_flat'
        (k := ℂ) (sX := R.hom) (sY := X'.hom) (f := p'.left) (hf := Over.w p')
        (d := m' + e') (e := m') (t := e') hdimR' hdimX' hdimp' (by omega)
        (k' : ℤ) c (by omega : (k' : ℤ) = (m' : ℤ) - c)
        (tauCeti_chowEquiv X'.hom (k' : ℤ) x')
      exact hkey.symm
    rw [hread_cast, hflat', hread'_flat]
    have hcomp := Stacks.Chow.codimensionGysin_comp (k := ℂ)
      (X := X.left) (Y := R.left) (Z := X'.left)
      (sX := X.hom) (sY := R.hom) (sZ := X'.hom)
      (f := σ.left) (hf := Over.w σ) (g := p'.left) (hg := Over.w p') c
      (Stacks.WeilCohomology.chowGroupToCodimension X'.hom (k' : ℤ) c
        (tauCeti_chowEquiv X'.hom (k' : ℤ) x'))
    have hcongr : Stacks.Chow.codimensionGysin X.hom X'.hom
        (f := σ.left ≫ p'.left) (hf := by rw [Category.assoc, Over.w p', Over.w σ]) c
        (Stacks.WeilCohomology.chowGroupToCodimension X'.hom (k' : ℤ) c
          (tauCeti_chowEquiv X'.hom (k' : ℤ) x')) =
        Stacks.Chow.codimensionGysin X.hom X'.hom (Over.w (σ ≫ p')) c
          (Stacks.WeilCohomology.chowGroupToCodimension X'.hom (k' : ℤ) c
            (tauCeti_chowEquiv X'.hom (k' : ℤ) x')) :=
      Stacks.Chow.codimensionGysin_congr X.hom X'.hom
        (f := σ.left ≫ p'.left) (f' := (σ ≫ p').left) rfl
        (by rw [Category.assoc, Over.w p', Over.w σ]) (Over.w (σ ≫ p')) c
        (Stacks.WeilCohomology.chowGroupToCodimension X'.hom (k' : ℤ) c
          (tauCeti_chowEquiv X'.hom (k' : ℤ) x'))
    exact hcomp.symm.trans hcongr


end HodgeAtoms
