module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api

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
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- The special-component Gysin part of `masterBorelSupportGysin` sends homogeneous Borel
classes of degree `j` on the strict transform `X̃ = Bl_Z X` to homogeneous classes of degree
`j + 2` on the master blowup `W`. -/
@[blueprint "HodgeAtoms.masterBorelSupportGysin_fst_lof"]
theorem masterBorelSupportGysin_fst_lof
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    ∀ (j : ℕ) (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Xt) j),
      ∃ ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) (j + 2),
        ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).1)
            (DirectSum.lof ℂ ℕ _ j a) = DirectSum.lof ℂ ℕ _ (j + 2) ξ := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint (Bl[X,I])) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Bl[X,I])))
  letI := trivialTorusAction_continuousSMul (ComplexPoint (Bl[X,I]))
  dsimp only
  intro j a
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hXt := hCharts.2.1
  have hW := hCharts.2.2.2
  obtain ⟨ξ', hξ'⟩ := finiteBorelComplexGysin_lof (R := ℂ) (d + r) (d + r + 1) (by omega)
    (Point.continuousMap g.special)
    (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp))
    hXt hW j a
  have e : j + 2 * (d + r + 1 - (d + r)) = j + 2 := by omega
  have hcast : ∀ (β : ℕ → Type) [∀ i, AddCommMonoid (β i)] [∀ i, Module ℂ (β i)]
      (m n : ℕ) (h : m = n) (x : β m),
      DirectSum.lof ℂ ℕ β m x = DirectSum.lof ℂ ℕ β n (cast (congrArg β h) x) :=
    fun β _ _ m n h x => by cases h; rfl
  refine ⟨cast (congrArg (fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
    (ComplexPoint W[X,I]) k)) e) ξ', ?_⟩
  rw [masterBorelSupportGysin_fst_apply X I r hr hcodim g (DirectSum.lof ℂ ℕ _ j a)]
  exact hξ'.trans (hcast (fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
    (ComplexPoint W[X,I]) k)) _ _ e ξ')

end HodgeAtoms
