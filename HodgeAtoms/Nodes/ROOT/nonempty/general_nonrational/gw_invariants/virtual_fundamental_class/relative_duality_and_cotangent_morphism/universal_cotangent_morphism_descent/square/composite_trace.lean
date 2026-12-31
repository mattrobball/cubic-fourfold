module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.base_change_eq

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

variable {U M V T : StackInGroupoids.{0}}
  (π : StackInGroupoids.Hom U M) (g : StackInGroupoids.Hom T M)
  (k : StackInGroupoids.Hom V U) (π' : StackInGroupoids.Hom V T)
  (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
  (hV : IsDeligneMumford V) (hT : IsDeligneMumford T)

local notation "Lf" => dmStackDerivedPullback π hM hU
local notation "Lg" => dmStackDerivedPullback g hM hT
local notation "Lp" => dmStackDerivedPullback k hU hV
local notation "Lq" => dmStackDerivedPullback π' hT hV
local notation "φf" => inducedEtaleRingedToposMorphism π hM hU
local notation "φq" => inducedEtaleRingedToposMorphism π' hT hV
local notation "Rf" => unboundedTotalDirectImage φf
local notation "Rq" => unboundedTotalDirectImage φq

/-- Trace and unit compatibility imply base change for the universal cotangent
composite along a monoidal comparison of derived pullbacks. -/
theorem cotangentComposite_baseChange_of_trace
    (θ : Lg ⋙ Lq ≅ Lf ⋙ Lp) :
    letI : (Lf).Braided := pullback_symmetric_monoidal _ _ φf
    letI : (Lg).Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hT)
    letI : (Lp).Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism k hU hV)
    letI : (Lq).Braided := pullback_symmetric_monoidal _ _ φq
    ∀ [NatTrans.IsMonoidal θ.hom]
      (A H Lᵤ : D[U]) (H' : D[V]) (K : D[M]) (ℓ : (Lp).obj H ⟶ H')
      (d : A ⟶ Lᵤ) (c : (Lf).obj K ⟶ Lᵤ) [IsIso c]
      (trace : (Rf).obj H ⟶ 𝟙_ D[M]) (trace' : (Rq).obj H' ⟶ 𝟙_ D[T])
      (u : (Lg).obj (𝟙_ D[M]) ⟶ 𝟙_ D[T])
      (_ : (mateEquiv (derivedPullbackDirectImageAdjunction _ _ φf).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ φq).derivedAdj θ.hom).app H ≫ (Rq).map ℓ ≫ trace' = (Lg).map trace ≫ u)
      (_ : (Functor.Monoidal.μIso Lg (𝟙_ D[M]) K).hom ≫ (Lg).map (λ_ K).hom =
        (u ▷ (Lg).obj K) ≫ (λ_ ((Lg).obj K)).hom)
      [IsIso ((canonicalProjectionMorphism _ _ φf).1 H K)]
      [IsIso ((canonicalProjectionMorphism _ _ φq).1 H' ((Lg).obj K))],
      let b := mateEquiv (derivedPullbackDirectImageAdjunction _ _ φf).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ φq).derivedAdj θ.hom
      let c' := θ.hom.app K ≫ (Lp).map c
      haveI : IsIso c' := by unfold c'; infer_instance
      (Lg).map (universalCotangentMorphismComposite π hU hM A H Lᵤ K d c trace) =
        b.app (A ⊗ H) ≫ (Rq).map (Functor.OplaxMonoidal.δ Lp A H ≫ ((Lp).obj A ◁ ℓ)) ≫
          universalCotangentMorphismComposite π' hV hT ((Lp).obj A) H' ((Lp).obj Lᵤ)
            ((Lg).obj K) ((Lp).map d) c' trace' := by
  let : (Lf).Braided := pullback_symmetric_monoidal _ _ φf
  let : (Lg).Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hT)
  let : (Lp).Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism k hU hV)
  let : (Lq).Braided := pullback_symmetric_monoidal _ _ φq
  intro hθ A H Lᵤ H' K ℓ d c hc trace trace' u htrace hu hf hq
  let γ := (derivedPullbackDirectImageAdjunction _ _ φf).derivedAdj.homEquiv ((Rf).obj H ⊗ K) (H ⊗ (Lf).obj K)
    ((Functor.Monoidal.μIso Lf ((Rf).obj H) K).inv ≫
      tensorHom ((derivedPullbackDirectImageAdjunction _ _ φf).derivedAdj.counit.app H) (𝟙 ((Lf).obj K)))
  let γ' := (derivedPullbackDirectImageAdjunction _ _ φq).derivedAdj.homEquiv ((Rq).obj H' ⊗ (Lg).obj K) (H' ⊗ (Lq).obj ((Lg).obj K))
    ((Functor.Monoidal.μIso Lq ((Rq).obj H') ((Lg).obj K)).inv ≫
      tensorHom ((derivedPullbackDirectImageAdjunction _ _ φq).derivedAdj.counit.app H') (𝟙 ((Lq).obj ((Lg).obj K))))
  have ef : (canonicalProjectionMorphism _ _ φf).1 H K = γ :=
    congrFun (congrFun (canonicalProjectionMorphism _ _ φf).2.1 H) K
  have eq' : (canonicalProjectionMorphism _ _ φq).1 H' ((Lg).obj K) = γ' :=
    congrFun (congrFun (canonicalProjectionMorphism _ _ φq).2.1 H') ((Lg).obj K)
  have ig : IsIso γ := ef ▸ hf
  have ig' : IsIso γ' := eq' ▸ hq
  have key := @compositeBaseChangeEq D[M] D[U] D[T] D[V]
    _ _ _ _ _ _ _ _ _ _ _ _ Lf Rf Lg Lp Lq Rq _ _ _ _
    (derivedPullbackDirectImageAdjunction _ _ φf).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ φq).derivedAdj θ hθ
    A H Lᵤ H' K ℓ d c hc trace trace' u htrace hu ig ig'
  dsimp only
  rw [universalCotangentMorphismComposite_def, universalCotangentMorphismComposite_def]
  erw [
    (@IsIso.inv_eq_inv _ _ _ _ _ γ hf ig).mpr ef,
    (@IsIso.inv_eq_inv _ _ _ _ _ γ' hq ig').mpr eq']
  exact key

end HodgeAtoms.Stack
