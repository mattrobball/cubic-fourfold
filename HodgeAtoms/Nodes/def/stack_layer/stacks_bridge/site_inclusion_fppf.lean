module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.StandardCoverings
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Continuous
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Precoverage

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Every big fppf site inclusion is cocontinuous for the fppf topology on all schemes:
every fppf covering sieve of a contained scheme contains a covering family, which refines
to a chosen covering family inside the site by Stacks 03WX. -/
theorem bigFppfSite_isCocontinuous_fppf (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) :
    B.inclusion.IsCocontinuous B.topology Scheme.fppfTopology.{u} where
  cover_lift {T} {R} hR := by
    rw [Scheme.fppfTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
    obtain ⟨P, hP, hPR⟩ := hR
    rw [Precoverage.mem_iff_exists_zeroHypercover] at hP
    obtain ⟨E, rfl⟩ := hP
    have hE : E.presieve₀ ∈ Scheme.fppfPrecoverage (B.inclusion.obj T) := E.mem₀
    obtain ⟨V, hV, ⟨φ⟩⟩ := Stacks.AlgebraicGeometry.exists_isCovering_refining_fppfCovering B T E.toPreZeroHypercover hE
    refine B.topology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck
        (show V.presieve₀ ∈ B.precoverage T from ⟨V, rfl, hV⟩))
    rw [Sieve.generate_le_iff]
    rintro W g ⟨j⟩
    change R (B.inclusion.map (V.f j))
    have hfac : B.inclusion.map (V.f j) = φ.h₀ j ≫ E.f (φ.s₀ j) := (φ.w₀ j).symm
    rw [hfac]
    exact R.downward_closed (hPR _ _ (Presieve.ofArrows.mk (φ.s₀ j))) (φ.h₀ j)

/-- The functor from the big fppf site over `S` to all schemes is cocontinuous for the fppf
topologies. -/
theorem bigFppfOver_toScheme_isCocontinuous_fppf (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).IsCocontinuous (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
      Scheme.fppfTopology.{u} := by
  have : B.inclusion.IsCocontinuous B.topology Scheme.fppfTopology.{u} :=
    bigFppfSite_isCocontinuous_fppf B
  exact CategoryTheory.isCocontinuous_comp (Stacks.AlgebraicGeometry.BigFppfOver.forget B S hS) B.inclusion
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) B.topology

/-- The functor from the big fppf site over `S` to all schemes is continuous for the fppf
topologies. -/
theorem bigFppfOver_toScheme_isContinuous_fppf (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).IsContinuous (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
      Scheme.fppfTopology.{u} :=
  Functor.isContinuous_comp (Stacks.AlgebraicGeometry.BigFppfOver.forget B S hS) B.inclusion
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) B.topology Scheme.fppfTopology.{u}

end HodgeAtoms.Stack.StacksBridge
