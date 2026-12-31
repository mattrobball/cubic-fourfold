module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.polynomial
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EulerPolynomialProper
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorFirstDifference
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs
import Mathlib.Topology.KrullDimension
public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Stacks.AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- **The fibre criterion.** For a flat proper family `g : Z ⟶ H` of closed subschemes, and a
geometric fibre `Z_K ⟶ X` over a field, the bihomogeneous Hilbert polynomial of the fibre is
the polynomial whose values are the fibre Euler characteristics of the line bundles
`L₁^{⊗a} ⊗ L₂^{⊗b}` at the image point. -/
theorem exists_fibrePolynomial {W H Z : Scheme.{u}} (g : Z ⟶ H) [IsProper g] [Flat g]
    [LocallyOfFinitePresentation g] (q : Z ⟶ W) (L₁ L₂ : InvertibleSheaf W)
    (K : Type u) [Field K] (t : Spec (.of K) ⟶ H) {ZK X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsGrothendieckProjective (X ↘ Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] (e : ZK ⟶ X) [IsClosedImmersion e] (pW : X ⟶ W)
    (g' : ZK ⟶ Z) (h : IsPullback g' (e ≫ (X ↘ Spec (.of K))) g t) (hq : e ≫ pW = g' ≫ q)
    (N : ℕ) (hdim : topologicalKrullDim X ≤ N) (pt : Spec (.of K)) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ N ∧
      (∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q =
        (fibreCoherentEulerCharacteristic g (InvertibleSheaf.tensorProduct
          (TauCeti.tensorPow ((InvertibleSheaf.pullback q).obj L₁) a)
          (TauCeti.tensorPow ((InvertibleSheaf.pullback q).obj L₂) b)).obj (t pt) : ℚ)) ∧
      ∀ poly : MvPolynomial (Fin 2) ℚ,
        HodgeAtoms.HasBihomogeneousHilbertPolynomial K X
          ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit ZK.ringCatSheaf))
          ((InvertibleSheaf.pullback pW).obj L₁) ((InvertibleSheaf.pullback pW).obj L₂) poly ↔
        Q = poly := by
  set p := X ↘ Spec (.of K) with hp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsLocallyNoetherian ZK := LocallyOfFiniteType.isLocallyNoetherian e
  have : IsProper (e ≫ p) := inferInstance
  have : Stacks.Root.SheafOfModules.IsCoherent (SheafOfModules.unit ZK.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit ZK
  have : Stacks.Root.SheafOfModules.IsCoherent
      ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit ZK.ringCatSheaf)) :=
    Stacks.AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion e _
  set F := (Scheme.Modules.pushforward e).obj (SheafOfModules.unit ZK.ringCatSheaf) with hF
  set A := (InvertibleSheaf.pullback pW).obj L₁ with hA
  set B := (InvertibleSheaf.pullback pW).obj L₂ with hB
  obtain ⟨Q, hQdeg, hQ⟩ :=
    exists_eulerPolynomial_twistedSheaf_of_isProper K p ![A.obj, B.obj] F inferInstance
  have hvalues : ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q =
      (fibreCoherentEulerCharacteristic g (InvertibleSheaf.tensorProduct
        (TauCeti.tensorPow ((InvertibleSheaf.pullback q).obj L₁) a)
        (TauCeti.tensorPow ((InvertibleSheaf.pullback q).obj L₂) b)).obj (t pt) : ℚ) := by
    intro a b
    have h1 := hQ ![(a : ℤ), (b : ℤ)]
    have hfun : (fun j => ((![(a : ℤ), (b : ℤ)] j : ℤ) : ℚ)) = ![(a : ℚ), (b : ℚ)] := by
      funext j
      fin_cases j <;> simp
    rw [hfun] at h1
    rw [h1]
    norm_cast
    set M := (InvertibleSheaf.tensorProduct
      (TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj A) a)
      (TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj B) b)) with hM
    have : Stacks.Root.SheafOfModules.IsCoherent M.obj := by
      have := stacksIsInvertibleInvertibleSheafObj ZK M
      exact SheafOfModules.isCoherent_of_isInvertible K (e ≫ p) M.obj
    rw [eulerCharacteristic_twistedSheaf_pushforward_unit K e p A B a b]
    have iso : ∀ L : InvertibleSheaf W,
        Nonempty ((InvertibleSheaf.pullback g').obj ((InvertibleSheaf.pullback q).obj L) ≅
          (InvertibleSheaf.pullback e).obj ((InvertibleSheaf.pullback pW).obj L)) := fun L =>
      ⟨(InvertibleSheaf.pullbackComp g' q).app L ≪≫
        eqToIso (by rw [hq]) ≪≫ ((InvertibleSheaf.pullbackComp e pW).app L).symm⟩
    obtain ⟨c⟩ := nonempty_pullback_biPow_iso g' _ _ _ _ (iso L₁).some (iso L₂).some a b
    exact eulerCharacteristic_geometricFibre g _ K t g' (e ≫ p) h M.obj c pt
  refine ⟨Q, ?_, hvalues, fun poly => ?_⟩
  · rcases hQdeg with h0 | h0
    · rw [h0, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    · have h2 : topologicalKrullDim (Stacks.SheafOfModules.supp F) ≤ topologicalKrullDim X :=
        topologicalKrullDim_subspace_le X (Stacks.SheafOfModules.supp F)
      have h3 : (Q.totalDegree : WithBot ℕ∞) ≤ (N : WithBot ℕ∞) := h0.trans (h2.trans hdim)
      have h4 : (Q.totalDegree : ℕ∞) ≤ (N : ℕ∞) := WithBot.coe_le_coe.mp h3
      exact ENat.natCast_le_natCast.mp h4
  · rw [hasBihomogeneousHilbertPolynomial_iff_forall_twistedEuler]
    constructor
    · intro hP
      refine mvPolynomial_eq_of_nat Q poly fun a b => ?_
      have h1 := hP ![(a : ℤ), (b : ℤ)]
      have h2 := hQ ![(a : ℤ), (b : ℤ)]
      have hfun : (fun j => ((![(a : ℤ), (b : ℤ)] j : ℤ) : ℚ)) = ![(a : ℚ), (b : ℚ)] := by
        funext j
        fin_cases j <;> simp
      rw [hfun] at h1 h2
      rw [h1, h2]
    · rintro rfl n
      exact hQ n

end HodgeAtoms.BihomogeneousHilbert
