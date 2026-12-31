module

public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fixed_recurrences
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api

open scoped TensorProduct

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "denominators" =>
  Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}

/-- Restriction preserves a common denominator prime to λ. On the special and
infinity components the respective signed recurrences bound the pole sets. -/
theorem masterBorelRestrictionHom_regular_and_pole_support
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    ∀ (v : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ)
      (a : ℤ → BorelCohomologyRing (ComplexPoint W[X,I]) ℂ)
      (s : ↥denominators) (p : BorelLoopCohomologyRing (ComplexPoint W[X,I]) ℂ),
      v = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p →
      ¬ MvPolynomial.X true ∣ s.val →
      BorelLoopExpansionAtInfinity (ComplexPoint W[X,I]) ℂ v a →
      (∃ q : BorelLoopCohomologyRing (ComplexPoint X) ℂ,
        (masterBorelRestrictionHom X I g v).1 =
          Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] q ∧ ¬ MvPolynomial.X true ∣ s.val) ∧
      (∃ q : BorelLoopCohomologyRing (ComplexPoint Z[X,I]) ℂ,
        (masterBorelRestrictionHom X I g v).2.1 =
          Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] q ∧ ¬ MvPolynomial.X true ∣ s.val) ∧
      (∃ q : BorelLoopCohomologyRing (ComplexPoint Bl[X,I]) ℂ,
        (masterBorelRestrictionHom X I g v).2.2 =
          Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] q ∧ ¬ MvPolynomial.X true ∣ s.val) ∧
      (∀ (K : Finset ℕ) (_ : 0 ∉ K) (e : ℕ) (N : ℕ → ℕ),
        (∀ i : ℤ, i < 0 →
          (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing (ComplexPoint Bl[X,I]) ℂ)
            (MvPolynomial.X false ^ e * ∏ j ∈ K,
              (MvPolynomial.X true + (j : ℂ) • MvPolynomial.X false) ^ N j)).sum
            (fun j c => c * (masterBorelRestriction (R := ℂ) X I g (a (i - (j : ℤ)))).2.2) = 0) →
        ∀ k : ℕ, 0 < k → HasPoleAlongHomogeneousParameter (ComplexPoint Bl[X,I])
          (MvPolynomial.X true + (k : ℂ) • MvPolynomial.X false)
          (masterBorelRestrictionHom X I g v).2.2 → k ∈ K) ∧
      (∀ (K : Finset ℕ) (_ : 0 ∉ K) (e : ℕ) (N : ℕ → ℕ),
        (∀ i : ℤ, i < 0 →
          (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing (ComplexPoint X) ℂ)
            (MvPolynomial.X false ^ e * ∏ j ∈ K,
              (MvPolynomial.X true - (j : ℂ) • MvPolynomial.X false) ^ N j)).sum
            (fun j c => c * (masterBorelRestriction (R := ℂ) X I g (a (i - (j : ℤ)))).1) = 0) →
        ∀ k : ℕ, 0 < k → HasPoleAlongHomogeneousParameter (ComplexPoint X)
          (MvPolynomial.X true - (k : ℂ) • MvPolynomial.X false)
          (masterBorelRestrictionHom X I g v).1 → k ∈ K) := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  intro v a s p hv hs hexp
  have regular {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (f : C(F, ComplexPoint W[X,I])) (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x) :
      ∃ q : BorelLoopCohomologyRing F ℂ,
        localizedBorelPullback f hf v = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] q ∧
        ¬ MvPolynomial.X true ∣ s.val := by
    refine ⟨borelLoopPullback f hf p, ?_, hs⟩
    rw [hv]
    exact congrFun (localizedBorelPullback_eq_lTensor (R := ℂ) f hf) (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p)
  rw [masterBorelRestrictionHom_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact regular (Point.continuousMap g.infinityComponent)
      (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
        (iF := g.infinityComponent) (by simp))
  · exact regular (Point.continuousMap g.centerComponent)
      (masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp))
  · exact regular (Point.continuousMap g.special)
      (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
        (iF := g.special) (by simp))
  · intro K hK e N hr
    simp only [masterBorelRestriction_apply] at hr
    exact pole_support_of_fixed_recurrences (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
      (Point.continuousMap g.special)
      (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
        (iF := g.special) (by simp)) v a hexp true K hK e N hr
  · intro K hK e N hr
    simp only [masterBorelRestriction_apply] at hr
    exact pole_support_of_fixed_recurrences (ComplexPoint X) (fun _ _ => rfl)
      (Point.continuousMap g.infinityComponent)
      (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
        (iF := g.infinityComponent) (by simp)) v a hexp false K hK e N hr

end HodgeAtoms
