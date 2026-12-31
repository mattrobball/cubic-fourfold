module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Hironaka.Scheme.ProjectiveBundle.Proper
import Oka.AlgebraicGeometry.Modules.CoherentPushforward
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open Scheme.Modules
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms

/-- The projection formula for one tensor factor, with the tensor product used in the
bihomogeneous twist. -/
private theorem nonempty_pushforward_tensorProduct_iso {Z X : Scheme.{u}} (i : Z ⟶ X)
    {F : Z.Modules} {G : X.Modules} (t : G ≅ (pushforward i).obj F)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    {M : TauCeti.AlgebraicGeometry.InvertibleSheaf Z}
    (e : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L ≅ M) :
    Nonempty (TauCeti.SheafOfModules.tensorProduct X.sheaf G L.obj ≅
      (pushforward i).obj (TauCeti.SheafOfModules.tensorProduct Z.sheaf F M.obj)) := by
  let L' := (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree X).obj L
  let e' : (Scheme.Modules.pullback i).obj L.obj ≅ M.obj :=
    (eqToIso (InvertibleSheaf.pullback_obj_obj i L)).symm ≪≫ (ObjectProperty.ι _).mapIso e
  let a : TauCeti.SheafOfModules.tensorProduct X.sheaf G L.obj ≅ G ⊗ L.obj :=
    TauCeti.SheafOfModules.tensorProductIso X.sheaf G L.obj ≪≫ (G.tensorUnderlyingIso L.obj).symm
  let b : TauCeti.SheafOfModules.tensorProduct Z.sheaf F M.obj ≅ F ⊗ M.obj :=
    TauCeti.SheafOfModules.tensorProductIso Z.sheaf F M.obj ≪≫ (F.tensorUnderlyingIso M.obj).symm
  let c : (pushforward i).obj F ⊗ L.obj ≅
      (pushforward i).obj (F ⊗ (Scheme.Modules.pullback i).obj L.obj) :=
    i.pushforwardTensorPullbackIso F L'
  exact ⟨a ≪≫ whiskerRightIso t L.obj ≪≫ c ≪≫
    (pushforward i).mapIso (whiskerLeftIso F e' ≪≫ b.symm)⟩

/-- The direct image along a closed immersion over a field has the bihomogeneous Hilbert
polynomial, for two line bundles, of the original sheaf for the restricted line bundles. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_polynomial_pushforward"]
theorem hasBihomogeneousHilbertPolynomial_pushforward (K : Type u) [Field K] {Z X : Scheme.{u}}
    [Z.Over (Spec (.of K))] [X.Over (Spec (.of K))]
    [IsGrothendieckProjective (Z ↘ Spec (.of K))] [IsGrothendieckProjective (X ↘ Spec (.of K))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of K))]
    {F : Z.Modules} {G : X.Modules} (t : G ≅ (pushforward i).obj F)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    {M₁ M₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z}
    (e₁ : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L₁ ≅ M₁)
    (e₂ : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L₂ ≅ M₂)
    (P : MvPolynomial (Fin 2) ℚ) (h : HasBihomogeneousHilbertPolynomial K Z F M₁ M₂ P) :
    HasBihomogeneousHilbertPolynomial K X G L₁ L₂ P := by
  have twist : ∀ m₁ m₂ : ℕ, Nonempty (bihomogeneousTwist X G L₁ L₂ m₁ m₂ ≅
      (pushforward i).obj (bihomogeneousTwist Z F M₁ M₂ m₁ m₂)) := fun m₁ m₂ => by
    obtain ⟨t₁⟩ := nonempty_pushforward_tensorProduct_iso i t (TauCeti.tensorPow L₁ m₁)
      ((InvertibleSheaf.pullback i).mapTensorPowIso L₁ m₁ ≪≫ TauCeti.tensorPowMapIso e₁ m₁)
    exact nonempty_pushforward_tensorProduct_iso i t₁ (TauCeti.tensorPow L₂ m₂)
      ((InvertibleSheaf.pullback i).mapTensorPowIso L₂ m₂ ≪≫ TauCeti.tensorPowMapIso e₂ m₂)
  have euler : ∀ (A : Z.Modules) (n : ℕ),
      Scheme.Modules.eulerCharBelow K X ((pushforward i).obj A) n =
        Scheme.Modules.eulerCharBelow K Z A n := by
    intro A n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_succ, ih,
        (i.cohomologyPushforwardBaseLinearEquiv K A n).finrank_eq]
  obtain ⟨hc, N, hN⟩ := h
  have : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have hG : SheafOfModules.IsCoherent G := by
    have hp : SheafOfModules.IsCoherent ((pushforward i).obj F) :=
      isCoherent_pushforward_of_isClosedImmersion (hF := hc) i F
    exact SheafOfModules.IsCoherent.of_iso (M := (pushforward i).obj F) (N := G) t.symm
  refine ⟨hG, N, fun m₁ m₂ h₁ h₂ => ?_⟩
  obtain ⟨n, hfin, hvan, heval⟩ := hN m₁ m₂ h₁ h₂
  obtain ⟨τ⟩ := twist m₁ m₂
  have lin := fun q : ℕ => (Scheme.Modules.cohomologyBaseLinearEquivOfIso K τ q).trans
    (i.cohomologyPushforwardBaseLinearEquiv K (bihomogeneousTwist Z F M₁ M₂ m₁ m₂) q)
  refine ⟨n, fun q => ?_, fun q hq => ?_, ?_⟩
  · have := hfin q
    exact (lin q).symm.finiteDimensional
  · have := hvan q hq
    exact (lin q).injective.subsingleton
  · rw [heval, Scheme.Modules.eulerCharBelow_congr K τ n, euler]

end HodgeAtoms
