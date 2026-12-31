module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Functoriality
import StacksFrontier.AlgebraicGeometry.DeRham.DeRhamFormsToRelative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Scheme.Modules Stacks.AlgebraicGeometry.Scheme.Hom

namespace HodgeAtoms
variable {R : Type} [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))]
local notation "S" => Spec (CommRingCat.of R)

/-- The two models of the sheaf of differentials over an affine base
identify their universal derivations. -/
theorem seidelCotangentComparisonOverSpec :
    ∃ e : relativeDifferentials (X ↘ S) ≅ X.relativeDifferentials R,
    ∀ (U : X.Opens) (a : Γ(X, U)), (e.hom.val.app (op U)).hom
      ((universalRelativeDerivation (X ↘ S)).d a) =
        (X.universalDerivation R).d (X := op U) a := by
  obtain ⟨i, hi⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials X (X ↘ S) rfl
  let j := Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
    (Stacks.AlgebraicGeometry.inverseImageStructureMap (X ↘ S))
  refine ⟨j ≪≫ i, fun U a => ?_⟩
  refine Eq.trans ?_ (hi (op U) a)
  apply congrArg (fun v => i.hom.val.app (op U) v)
  exact Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_hom_app_d
    (Stacks.AlgebraicGeometry.inverseImageStructureMap (X ↘ S)) (op U) a

/-- The differential comparisons given by the universal derivations
commute with every morphism over the affine base. -/
theorem seidelCotangentComparisonMap (Y : Scheme.{0}) [Y.Over S]
    (f : X ⟶ Y) [f.IsOver S] (hf : f ≫ (Y ↘ S) = (X ↘ S) ≫ 𝟙 S) :
    let e := (seidelCotangentComparisonOverSpec (R := R) X).choose
    let i := (seidelCotangentComparisonOverSpec (R := R) Y).choose
    relativeDifferentialsMap f (Y ↘ S) (X ↘ S) (𝟙 S) hf ≫ e.hom =
      (pullback f).map i.hom ≫ cotangentMap R f := by
  intro e i
  have he := (seidelCotangentComparisonOverSpec (R := R) X).choose_spec
  have hi := (seidelCotangentComparisonOverSpec (R := R) Y).choose_spec
  symm
  apply (Iso.comp_inv_eq _).mp
  apply (isRelativeDifferentialsMap_iff_eq _ _ _ _ hf _).mp
  intro U a
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    pullbackPushforwardAdjunction_homEquiv_cotangentMap]
  let D := pushforwardDerivation R f (X.universalDerivation R)
  let d := (Y.relativeDifferentialsHomEquiv R _).symm D
  let V := f ⁻¹ᵁ U
  change (e.inv.val.app (op V)).hom ((d.val.app (op U)).hom
    ((i.hom.val.app (op U)).hom ((universalRelativeDerivation (Y ↘ S)).d a))) = _
  have hd : (d.val.app (op U)).hom ((Y.universalDerivation R).d (X := op U) a) =
      (X.universalDerivation R).d (X := op V) (f.app U a) := by
    have hd' := Y.relativeDifferentialsHomEquiv_symm_fac R D
    exact (congrArg (fun δ => δ.d (X := op U) a) hd').trans
      (pushforwardDerivation_d R f _ U a)
  have hi' : (i.hom.val.app (op U)).hom ((universalRelativeDerivation (Y ↘ S)).d a) =
      (Y.universalDerivation R).d (X := op U) a := hi U a
  have he' : (e.hom.val.app (op V)).hom ((universalRelativeDerivation (X ↘ S)).d (f.app U a)) =
      (X.universalDerivation R).d (X := op V) (f.app U a) := he V _
  rw [hi', hd, ← he']
  exact DFunLike.congr_fun (congrArg (fun m => (m.val.app (op V)).hom) e.hom_inv_id) _

/-- The comparison intertwines pullback of differentials under every endomorphism. -/
theorem seidelCotangentComparison_naturality :
    ∃ e : relativeDifferentials (X ↘ S) ≅ X.relativeDifferentials R,
    ∀ (f : X ⟶ X) [f.IsOver S] (hf : f ≫ (X ↘ S) = (X ↘ S) ≫ 𝟙 S),
    relativeDifferentialsMap f (X ↘ S) (X ↘ S) (𝟙 S) hf ≫ e.hom =
      (pullback f).map e.hom ≫ cotangentMap R f := by
  exact ⟨(seidelCotangentComparisonOverSpec (R := R) X).choose,
    fun f _ hf => seidelCotangentComparisonMap X X f hf⟩

end HodgeAtoms
