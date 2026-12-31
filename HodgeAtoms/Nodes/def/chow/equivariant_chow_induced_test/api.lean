module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.source
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.product_point
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.eg_mixed_comparison_geometry

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))

/-- Induction for actions with a separated finite-type DM quotient suffices
to construct all induced good-pair tests, including the geometric-point condition. -/
theorem equivariantChowInducedTest_of_induction (ρ : Torus s ⟶ Torus r)
    (induce : ∀ (E : AffineEquivariantDMStack k s)
        (M : StackOver (Spec (CommRingCat.of k)))
        (q : StackOver.Hom (stackActionQuotient (Torus s) E.stack E.action) M),
      IsSeparatedDMFiniteType M →
      (∀ x : Scheme.{u}ᵒᵖ, (q.left.app ⟨x⟩).toFunctor.IsEquivalence) →
      ∃ (W : AffineEquivariantDMStack k r)
        (i : E.action.action ⟶ (W.restrictGroup ρ).action.action)
        (e : StackOver.Hom (stackActionQuotient (Torus r) W.stack W.action) M),
        IsTorusInductionUnit ρ E W i ∧
        (∀ x : Scheme.{u}ᵒᵖ, (e.left.app ⟨x⟩).toFunctor.IsEquivalence) ∧
        ∃ c : Pseudofunctor.StrongTrans.Modification
          ((stackActionQuotientAtlasMap (Torus s) E.stack E.action).left.vcomp q.left)
          ((coherentActionUnderlyingMap (Torus s) E.stack E.action
            (W.restrictGroup ρ).stack (W.restrictGroup ρ).action i).left.vcomp
              ((stackActionQuotientAtlasMap (Torus r) W.stack W.action).left.vcomp e.left)),
          ∀ x, IsIso (c.app x))
    (X : AffineEquivariantDMStack k r)
    (g : EquivariantChowTest (X.restrictGroup ρ)) (j : ℤ)
    (a : EdidinGrahamStablePair (K := k) s j g.source.toStackOver.chowDimension) :
    letI := a.pair.action
    ∃ (w : EquivariantChowTest X)
      (e : StackOver.Hom (stackActionQuotient (Torus r) w.source.stack w.source.action)
        (a.mixed (stackActionQuotientForget (Torus s) g.source.stack g.source.action))),
      IsEquivariantChowInducedTest ρ g a w e ∧
      (Nonempty (GeometricPoint g.source.toStackOver.X) →
        Nonempty a.pair.openTorsor.E.left → Nonempty (GeometricPoint w.source.toStackOver.X)) := by
  letI := a.pair.action
  letI := a.pair.openTorsor.act
  obtain ⟨U, E, hU, hA, f, q, hf, hq, hc⟩ := equivariantProductPresentation g.source a
  let M := a.mixed (stackActionQuotientForget (Torus s) g.source.stack g.source.action)
  have hM : IsSeparatedDMFiniteType M :=
    (egMixedComparisonGeometry s g.source.stack g.source.action g.source.isDM j).mixedDM a
  obtain ⟨W, i, e, hi, he, hd⟩ := induce E M q hM hq
  let p := coherentActionFibreProjection (yonedaGrp.obj (Torus s))
    (equivariantChowToPoint g.source) (equivariantChowToPoint U) f
  obtain ⟨w, hw, -⟩ := hi X (p ≫ g.hom)
  refine ⟨⟨W, w⟩, e, ⟨U, E, hU, hA, f, i, q, hf, hi, hw, hq, he, hc, hd⟩, ?_⟩
  intro hz hv
  exact nonempty_geometricPoint_of_hom
    (coherentActionUnderlyingMap (Torus s) E.stack E.action
      (W.restrictGroup ρ).stack (W.restrictGroup ρ).action i).left
    (equivariantProduct_geometricPoint g.source U E a.pair.openTorsor.E hU f hf hz hv)

end HodgeAtoms.Stack
