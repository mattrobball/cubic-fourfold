module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Differentials.Stalk
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RamificationAlgebraicClosure
import StacksFrontier.RingTheory.Kaehler.UniformizerSpan
import Mathlib.RingTheory.Unramified.Field

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms.Stack

theorem newMarkingLine_db_nonvanishing {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [IsIntegral X] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℂ))]
    (p : X) (hp : IsClosed ({p} : Set X)) [IsDiscreteValuationRing (X.presheaf.stalk p)]
    (V : X.Opens) (hpV : p ∈ V) (b : Γ(X, V))
    (hb : Irreducible (X.presheaf.germ V p hpV b)) :
    letI := isInvertible_relativeDifferentials (X := X) ℂ
    p ∈ (X.relativeDifferentials ℂ).nonvanishingLocus ((X.universalDerivation ℂ).d b) := by
  let O := X.presheaf.stalk p
  have : SheafOfModules.isInvertible X (X.relativeDifferentials ℂ) :=
    isInvertible_relativeDifferentials ℂ
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible (X.relativeDifferentials ℂ) p
  let E := X.relativeDifferentialsStalkEquiv ℂ p
  have : Module.Finite O (KaehlerDifferential ℂ O) := Module.Finite.equiv (e.trans E)
  have : Smooth (X ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth 1 _
  have hfin : Module.Finite ℂ (X.residueField p) := by
    rw [Scheme.residueFieldBaseAlgebra_eq_compHom]
    exact Stacks.AlgebraicGeometry.residueField_finite_of_closed_point ℂ
      (X ↘ Spec (.of ℂ)) p hp
  let : Algebra ℂ (IsLocalRing.ResidueField O) := Scheme.residueFieldBaseAlgebra ℂ X p
  have : IsScalarTower ℂ O (IsLocalRing.ResidueField O) :=
    Scheme.baseStalkResidueFieldIsScalarTower ℂ X p
  have unram (L : Type) [Field L] [Algebra ℂ L] (hf : Module.Finite ℂ L) :
      Algebra.FormallyUnramified ℂ L := by
    have : Algebra.IsAlgebraic ℂ L := (Algebra.IsIntegral.of_finite ℂ L).isAlgebraic
    exact Algebra.FormallyUnramified.of_isSeparable _ _
  have : Algebra.FormallyUnramified ℂ (IsLocalRing.ResidueField O) :=
    unram (IsLocalRing.ResidueField O) hfin
  have hspan := Stacks.KaehlerDifferential.span_D_eq_top_of_maximalIdeal_eq_span ℂ O _
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hb)
  refine (mem_nonvanishingLocus_iff_of_mem hpV).mpr
    ((Submodule.span_singleton_eq_top_iff _ _).mpr fun x => ?_)
  obtain ⟨a, ha⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hspan (E x)
  exact ⟨a, E.injective (by
    rw [E.map_smul, X.relativeDifferentialsStalkEquiv_germ_d ℂ p V hpV b, ha])⟩

end HodgeAtoms.Stack
