module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.ZPow
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

/-!
# The Kirwan map `κ_X`

Iritani's degeneration space `W` carries an action of `T = ℂˣ`, and `X = X × {∞}` is one of its
fixed components. The Kirwan map `κ_X : H_T^*(W; ℂ) → H^*(X; ℂ)` restricts an equivariant class to
`X` and then sets the equivariant parameter `λ = c₁(weight-one representation)` to `0`.

`T`-equivariant Borel cohomology `H_T^k(Y; ℂ)` of a space `Y` with continuous `ℂˣ`-action is
`H^k(ET ×_T Y; ℂ)`. In degree `k` we compute it on the `k`-th finite model
`E_k ×_T Y = ((ℂ^(k+1) ∖ {0}) × Y) / ℂˣ` of the Borel construction: `ℂ^(k+1) ∖ {0}` is
`2k`-connected with free scalar action, so the inclusion into `ET = ℂ^∞ ∖ {0}` is an isomorphism on
cohomology in degrees `≤ 2k`, in particular in degree `k`.

For a fixed component `X`, the action on `X` is trivial and `H_T^*(X; ℂ) = H^*(X; ℂ)[λ]`, so
setting `λ = 0` is restriction to the fibre `{[e₀]} × X` of `E_k ×_T X → E_k / T` over the base
point `[e₀] ∈ ℙ^k`.

The degeneration geometry supplies the deformation blowup `W`, its `T`-action, and the
infinity-component inclusion `X → W`; the definition uses their complex points.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option maxHeartbeats 1200000

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I





/-- Setting the equivariant parameter `λ = 0` on `H_T^k(X; ℂ) = H^k(X; ℂ)[λ]` for a space `X` with
trivial `ℂˣ`-action: pullback of singular cohomology along the inclusion `x ↦ [e₀, x]` of the fibre
over the base point `[e₀] ∈ ℙ^k` into `E_k ×_T X`, where `e₀ = (1, 0, …, 0)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x.set_lambda_zero"]
def setLambdaZero (X : Type) [TopologicalSpace X] [MulAction ℂˣ X] [ContinuousSMul ℂˣ X]
    (_htriv : ∀ (t : ℂˣ) (x : X), t • x = x) (k : ℕ) :
    borelCohomology (ModuleCat.of ℂ ℂ) X k ⟶
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).obj
        (Opposite.op (TopCat.of X)) :=
  (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).map
    (Quiver.Hom.op (TopCat.ofHom
      { toFun := fun x => TauCeti.BalancedProduct.mk ℂˣ
          (E := ((Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)))) ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ x
        continuous_toFun := continuous_quotient_mk'.comp
          (continuous_const.prodMk continuous_id) }))



/-- The Kirwan map `κ_X : H_T^*(W; ℂ) → H^*(X; ℂ)` for the deformation blowup of a complex
degeneration geometry, in every degree `k`: restrict along its infinity component and then set
`λ = 0`. The action on the complex points of the blowup is induced by the group-scheme action in
the degeneration geometry, whose fixed locus contains the infinity component. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x"]
def kirwanMapX {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (k : ℕ) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k ⟶
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).obj
        (Opposite.op (TopCat.of (ComplexPoint X))) :=
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  have hfix (t : ℂˣ) (x : ComplexPoint X) :
      t • Point.map g.infinityComponent x = Point.map g.infinityComponent x := by
    let Z := Over.mk (I.subschemeι ≫ X.hom)
    let incl : X ⟶ (X ⨿ Bl[X,I]) ⨿ Z := coprod.inl ≫ coprod.inl
    let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
    have : IsClosedImmersion components.left := g.fixed_closed
    have : Mono components := Over.mono_of_mono_left components
    have hincl : incl ≫ components = g.infinityComponent := by
      simp [incl, components, coprod.inl_desc]
    have hfixed := (g.fixed_universal X g.infinityComponent).mpr
      ⟨incl, hincl, fun f hf => (cancel_mono components).mp (hf.trans hincl.symm)⟩
    change (Grp.X T ◁ g.infinityComponent) ≫ ModObj.smul (M := Grp.X T) (X := W[X,I]) =
      snd (Grp.X T) X ≫ g.infinityComponent at hfixed
    change lift (ClosedPointAction.pointsEquiv.symm t) (x ≫ g.infinityComponent) ≫
      ModObj.smul (M := Grp.X T) (X := W[X,I]) = x ≫ g.infinityComponent
    simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
      congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) x ≫ f) hfixed
  letI : MulAction ℂˣ (ComplexPoint X) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  haveI : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
  borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent)
    (fun t x => (hfix t x).symm) k ≫
    setLambdaZero (ComplexPoint X) (fun _ _ => rfl) k

end HodgeAtoms
