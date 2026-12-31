module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- On a space with trivial action, translation by `a` moves `λ` by `-a z` and fixes `z` and the
ordinary classes. -/
private theorem translate_generators (F : Type) [TopologicalSpace F] (a : ℤ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    localizedBorelTranslate F (fun _ _ => rfl) a (localizedLambda F) =
        localizedLambda F - (a : ℂ) • localizedZ F ∧
      localizedBorelTranslate F (fun _ _ => rfl) a (localizedZ F) = localizedZ F ∧
      ∀ h : OrdinaryCohomologyRing F ℂ, localizedBorelTranslate F (fun _ _ => rfl) a
        (embedOrdinaryToLocalized F h) = embedOrdinaryToLocalized F h := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [localizedLambda_def F, localizedZ_def F]
    have h1 := (trivialActionLocalizedHom_spec F (fun _ _ => rfl)).2.2.2.2.2.1 a
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X true))
    rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ)] at h1
    rw [h1, (homogeneousParameterTranslationAlgEquiv_apply ℂ a).2.1,
      ← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ),
      map_sub, map_mul, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ), ← Algebra.smul_def]
  · rw [localizedZ_def F]
    have h1 := (trivialActionLocalizedHom_spec F (fun _ _ => rfl)).2.2.2.2.2.1 a
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X false))
    rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ)] at h1
    rw [h1, (homogeneousParameterTranslationAlgEquiv_apply ℂ a).2.2.1,
      ← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)]
  · rw [embedOrdinaryToLocalized_spec.1 F,
      ← (trivialActionLocalizedHom_spec F (fun _ _ => rfl)).2.1 (1 ⊗ₜ[ℂ] h),
      (trivialActionLocalizedHom_spec F (fun _ _ => rfl)).2.2.1 a 1 h, map_one]

/-- Translation by `a` moves the index of the normal Chern factors: by `+a` for the two factors of
weight `-1` (on `X`, and the normal bundle of `Z` in `X`), by `-a` for the two factors of weight
`+1` (on `Z`, and on the blowup). -/
@[blueprint "master_normal_factors_translate"]
theorem masterNormalFactors_translate (X : Over S) (I : X.left.IdealSheafData)
    {model : Σ G : Grp (Over S), ModObj G.X Pline} (g : degenerationGeometry X I model) (a c : ℤ) :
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
    localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) a (masterNormalFactorX X c) =
        masterNormalFactorX X (c + a) ∧
      localizedBorelTranslate (ComplexPoint Z[X,I]) (fun _ _ => rfl) a
        (masterNormalFactorZPos X I c) = masterNormalFactorZPos X I (c - a) ∧
      (∀ (r : ℕ) (ch : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ),
        localizedBorelTranslate (ComplexPoint Z[X,I]) (fun _ _ => rfl) a
          (masterNormalFactorZNeg (ComplexPoint Z[X,I]) r ch c) =
            masterNormalFactorZNeg (ComplexPoint Z[X,I]) r ch (c + a)) ∧
      localizedBorelTranslate (ComplexPoint Bl[X,I]) (fun _ _ => rfl) a
        (masterNormalFactorXt X I g c) = masterNormalFactorXt X I g (c - a) := by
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
  have neg {B : Type} [AddCommGroup B] [Module ℂ B] (l z : B) :
      -(l - (a : ℂ) • z) + (c : ℂ) • z = -l + ((c + a : ℤ) : ℂ) • z := by
    rw [Int.cast_add, add_smul]
    abel
  have pos {B : Type} [AddCommGroup B] [Module ℂ B] (l z : B) :
      l - (a : ℂ) • z + (c : ℂ) • z = l + ((c - a : ℤ) : ℂ) • z := by
    rw [Int.cast_sub, sub_smul]
    abel
  refine ⟨?_, ?_, fun r ch => ?_, ?_⟩
  · obtain ⟨hl, hz, -⟩ := translate_generators (ComplexPoint X) a
    rw [masterNormalFactorX_def, masterNormalFactorX_def, map_add, map_sub, map_zero, map_smul, hl,
      hz, zero_sub, zero_sub]
    exact neg _ _
  · obtain ⟨hl, hz, -⟩ := translate_generators (ComplexPoint Z[X,I]) a
    rw [masterNormalFactorZPos_def, masterNormalFactorZPos_def, map_add, map_smul, hl, hz]
    exact pos _ _
  · obtain ⟨hl, hz, ho⟩ := translate_generators (ComplexPoint Z[X,I]) a
    rw [embedOrdinaryToLocalized_spec.2.1, embedOrdinaryToLocalized_spec.2.1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_add, map_neg, map_smul, hl, hz, ho]
    exact congrArg (fun t => embedOrdinaryToLocalized (ComplexPoint Z[X,I]) (ch i) *
      t ^ (r - i.1)) (neg _ _)
  · obtain ⟨hl, hz, ho⟩ := translate_generators (ComplexPoint Bl[X,I]) a
    rw [embedOrdinaryToLocalized_spec.2.2 X I g c, embedOrdinaryToLocalized_spec.2.2 X I g (c - a),
      map_add, map_add, map_neg, map_smul, hl, hz, ho, add_assoc, add_assoc]
    exact congrArg _ (pos _ _)

end HodgeAtoms
