module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.base_kirwan_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.infinity_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.api

public noncomputable section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- A linear map and a second one which agree with a third on a family of lifts of a basis: every
element of the graded sum has a lift. -/
private theorem exists_lift_of_basis_lifts {A : ℕ → Type} [∀ q, AddCommGroup (A q)]
    [∀ q, Module ℂ (A q)] {idx : ℕ → Type} (b : ∀ q, Module.Basis (idx q) ℂ (A q))
    {V B : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup B] [Module ℂ B]
    (K : V →ₗ[ℂ] DirectSum ℕ A) (ρ : V →ₗ[ℂ] B) (j : DirectSum ℕ A →ₗ[ℂ] B)
    (hb : ∀ q i, ∃ v, K v = DirectSum.of A q (b q i) ∧ ρ v = j (DirectSum.of A q (b q i)))
    (φ : DirectSum ℕ A) : ∃ v, K v = φ ∧ ρ v = j φ := by
  classical
  induction φ using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _, by rw [map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨v, h1, h2⟩ := hx
    obtain ⟨w, h3, h4⟩ := hy
    exact ⟨v + w, by rw [map_add, h1, h3], by rw [map_add, map_add, h2, h4]⟩
  | of q x =>
    refine Submodule.span_induction (p := fun x _ => ∃ v, K v = DirectSum.of A q x ∧
      ρ v = j (DirectSum.of A q x)) ?_ ?_ ?_ ?_ ((b q).mem_span x)
    · rintro _ ⟨i, rfl⟩
      exact hb q i
    · exact ⟨0, by rw [map_zero, map_zero], by rw [map_zero, map_zero, map_zero]⟩
    · rintro x y _ _ ⟨v, h1, h2⟩ ⟨w, h3, h4⟩
      exact ⟨v + w, by rw [map_add, map_add, h1, h3], by rw [map_add, map_add, map_add, h2, h4]⟩
    · rintro c x _ ⟨v, h1, h2⟩
      have hs : DirectSum.of A q (c • x) = c • DirectSum.of A q x :=
        (DirectSum.lof ℂ ℕ A q).map_smul c x
      exact ⟨c • v, by rw [map_smul, h1, hs], by rw [map_smul, h2, hs, map_smul]⟩

/-- The total base Kirwan map is evaluation at `λ = 0` of the restriction to the component at
infinity, written as a polynomial in `λ` with ordinary coefficients. -/
@[blueprint "master_borel_kirwan_evaluation_source"]
theorem masterBorelKirwanEvaluation_source
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (hUnitZ : ∃ i, bZ 0 i =
      (TopCat.of (ComplexPoint Z[X.over,I])).singularCohomologyZeroOne (k := ℂ)) :
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    ∀ (e : Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) ≃+*
        BorelCohomologyRing (ComplexPoint X.over) ℂ),
      e Polynomial.X = borelLambda (ComplexPoint X.over) ℂ →
      (∀ a, e (Polynomial.C a) =
        ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl) a) →
      ∀ v : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ,
        (e.symm (masterBorelRestriction (R := ℂ) X.over I g v).1).coeff 0 =
          (DirectSum.toModule ℂ ℕ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom) v := by
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  let : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : Smooth X.over.hom := X.smooth
  have : ConnectedSpace I.subscheme := inferInstance
  intro e heX heC v
  let K : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
    DirectSum.toModule ℂ ℕ _ fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom
  let ρ : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ →ₗ[ℂ]
      BorelCohomologyRing (ComplexPoint X.over) ℂ :=
    (LinearMap.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g).toLinearMap
  let j : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ →ₗ[ℂ]
      BorelCohomologyRing (ComplexPoint X.over) ℂ :=
    (ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl)).toLinearMap
  let P := e.symm (ρ v)
  obtain ⟨v₀, hK, hρ⟩ := exists_lift_of_basis_lifts bX K ρ j (fun q i => by
    refine ⟨DirectSum.of _ q ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr
      codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))).1 q i), ?_, ?_⟩
    · refine (DirectSum.toModule_lof ℂ q _).trans ?_
      exact congrArg (DirectSum.lof ℂ ℕ _ q) ((baseKirwanImages X.over
        ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ _ _).1 q i)
    · exact actualSliceFamily_fst_infinityRestriction X.over ⟨X.isIntegral, X.projective⟩ I r hr
        codimension g h bX bZ _ _ q i) (P.coeff 0)
  have hP : ρ v = j (P.coeff 0) + borelLambda (ComplexPoint X.over) ℂ * e P.divX := by
    have h1 := congrArg e (Polynomial.divX_mul_X_add P)
    rw [map_add, ← Polynomial.X_mul, map_mul, heX, heC, e.apply_symm_apply] at h1
    rw [← h1, add_comm]
    rfl
  have hz : K (v - v₀) = 0 := by
    refine kirwanMapX_eq_zero_of_restriction_eq_lambda_mul X.over I g (v - v₀) (e P.divX) ?_
    change ρ (v - v₀) = _
    rw [map_sub, hP, hρ, add_sub_cancel_left]
  rw [map_sub, hK, sub_eq_zero] at hz
  exact hz.symm

end HodgeAtoms
