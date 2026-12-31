module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import Mathlib.CategoryTheory.Monoidal.Ring
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_class_nilpotent
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The exceptional normal line contributes a central unit. -/
@[blueprint "master_exceptional_line_unit"]
theorem masterExceptionalLineUnit
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model)
    (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    (∃ h : masterNormalFactorXt X I g c ∈
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ),
      IsUnit (⟨masterNormalFactorXt X I g c, h⟩ :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ))) := by
  let : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  let F : Type := ComplexPoint Bl[X,I]
  let dClass : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    masterExceptionalDivisorClass X I g
  let D : OrdinaryCohomologyRing F ℂ :=
    DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 dClass
  have hXt : masterNormalFactorXt X I g c =
      -(embedOrdinaryToLocalized F D) +
        (localizedLambda F + (c : ℂ) • localizedZ F) := by
    rw [embedOrdinaryToLocalized_spec.2.2 X I g c, add_assoc]
  -- Step 1: The scalar linear factor `λ + c z` is a central unit.
  let p : MvPolynomial Bool ℂ :=
    MvPolynomial.X true + MvPolynomial.C (c : ℂ) * MvPolynomial.X false
  have hp_hom : p.IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X ℂ true).add
      ((MvPolynomial.isHomogeneous_X ℂ false).C_mul (c : ℂ))
  have hp_ne : p ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (fun b : Bool => if b then (1 : ℂ) else 0)) h0
    simp [p] at heval
  have hp_mem :
      p ∈ Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
    Submonoid.subset_closure ⟨hp_ne, 1, hp_hom⟩
  have hp_unit :
      IsUnit (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) :=
    IsLocalization.map_units (HomogeneousParameterLocalization ℂ) ⟨p, hp_mem⟩
  let toCenter :
      HomogeneousParameterLocalization ℂ →+*
        Subring.center (LocalizedBorelLoopCohomology F ℂ) :=
    (algebraMap (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology F ℂ)).codRestrict
      (Subring.center (LocalizedBorelLoopCohomology F ℂ))
      (fun s => Subring.mem_center_iff.mpr fun x => (Algebra.commutes s x).symm)
  let uCenter : Subring.center (LocalizedBorelLoopCohomology F ℂ) :=
    toCenter (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p)
  have huCenter_unit : IsUnit uCenter := hp_unit.map toCenter
  have huCenter_val :
      (uCenter : LocalizedBorelLoopCohomology F ℂ) =
        localizedLambda F + (c : ℂ) • localizedZ F := by
    change algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) = _
    rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)]
    simp only [p, map_add, map_mul, ← localizedLambda_def, ← localizedZ_def,
      ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)]
    rw [← Algebra.smul_def]
  -- Step 2: `D` is central and nilpotent in `OrdinaryCohomologyRing F ℂ`.
  obtain ⟨hD_center, hD_nil⟩ :
      (∀ y : OrdinaryCohomologyRing F ℂ, y * D = D * y) ∧ IsNilpotent D :=
    masterExceptionalClass_central_nilpotent X I g
  -- Step 3: `-(embedOrdinaryToLocalized F D)` lies in the center of `LocalizedBorelLoopCohomology F ℂ`.
  have hEmbed_mem : embedOrdinaryToLocalized F D ∈
      Subring.center (LocalizedBorelLoopCohomology F ℂ) := by
    rw [Subring.mem_center_iff]
    intro w
    obtain ⟨z, rfl⟩ := (trivialActionLocalizedHom_bijective F (fun _ _ => rfl)).2 w
    rw [embedOrdinaryToLocalized_spec.1 F D, ← map_mul, ← map_mul]
    congr 1
    induction z using TensorProduct.inductionOn with
    | tmul s y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hD_center y]
    | add z₁ z₂ ih₁ ih₂ =>
      rw [add_mul, mul_add, ih₁, ih₂]
  let dCenter : Subring.center (LocalizedBorelLoopCohomology F ℂ) :=
    ⟨-(embedOrdinaryToLocalized F D), Subring.neg_mem _ hEmbed_mem⟩
  have hdCenter_nil : IsNilpotent dCenter := by
    obtain ⟨N, hN⟩ := (hD_nil.map (embedOrdinaryToLocalized F)).neg
    refine ⟨N, Subtype.ext ?_⟩
    simpa [dCenter] using hN
  -- Step 5: Perturb the central unit by the nilpotent central element.
  have hsum_val :
      ((dCenter + uCenter : Subring.center (LocalizedBorelLoopCohomology F ℂ)) :
        LocalizedBorelLoopCohomology F ℂ) =
      masterNormalFactorXt X I g c := by
    rw [Subring.coe_add, huCenter_val, hXt]
  have hsum_unit : IsUnit (dCenter + uCenter) :=
    hdCenter_nil.isUnit_add_right_of_commute huCenter_unit (Commute.all dCenter uCenter)
  refine ⟨hsum_val ▸ (dCenter + uCenter).2, ?_⟩
  have hEq :
      (⟨masterNormalFactorXt X I g c, hsum_val ▸ (dCenter + uCenter).2⟩ :
        Subring.center (LocalizedBorelLoopCohomology F ℂ)) =
      dCenter + uCenter :=
    Subtype.ext hsum_val.symm
  rw [hEq]
  exact hsum_unit

end HodgeAtoms
