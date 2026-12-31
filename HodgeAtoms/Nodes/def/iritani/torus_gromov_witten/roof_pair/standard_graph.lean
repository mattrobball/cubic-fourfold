module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.standard
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.graph
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.closed
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_cycle_comparison
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

open HodgeAtoms.Stack
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

set_option backward.isDefEq.respectTransparency false in
/-- In arbitrary marked standard coordinates the power graph lifts to the
torsors and induces a closed immersion of their quotient bases. -/
theorem standardPairPowerGraph (s i j : ℕ) (hij : i = 1 ∨ j = 1)
    (m d m' d' : ℤ) (hc : d - m < ((s+1 : ℕ) : ℤ)) (hc' : d' - m' < ((s+1 : ℕ) : ℤ))
    (e : TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2)) ≅
        TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} Bool))
    (he : ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))).X) (i : Bool),
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (p ≫ e.hom.hom.hom) ⟨i⟩ =
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p
          ⟨finTwoEquiv.symm i⟩)
    (F : 𝔼[s] → TorusVectors Bool s)
    (hF : ∀ z b k, (F z b).val k = (z.val k) ^ (if b then i else j))
    (hact : ∀ (t : ℂˣ) z, F (t • z) = loopCocharacter i j t • F z) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) m d (s+1) hc
    let c := mkStandardStablePair (k := ℂ) (r := 2) m' d' (s+1) hc'
    let U := a.pair.torsorObject.E
    let V := c.pair.torsorObject.E
    let B := a.pair.quotient
    let D := c.pair.quotient
    let π := a.pair.torsorObject.π
    let ρ := c.pair.torsorObject.π
    letI := a.pair.action
    letI := c.pair.action
    letI := a.pair.torsorObject.act
    letI := c.pair.torsorObject.act
    ∀ (x : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s+1)))
    (y : ULift.{0} (Fin c.pair.dimension) ≃ ULift.{0} (Fin 2) × ULift.{0} (Fin (s+1)))
    (coords : ComplexPoint U ≃ₜ 𝔼[s]) (v : ComplexPoint V ≃ₜ TorusVectors Bool s)
    (hu : ∀ (z : ComplexPoint U) k, (coords z).val k = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((z ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (x.symm (⟨0⟩, ⟨k⟩)))))
    (hv : ∀ (z : ComplexPoint V) b k, (v z b).val k = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((z ≫ c.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (y.symm (⟨finTwoEquiv.symm b⟩, ⟨k⟩)))))
    (av : ∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (z : ComplexPoint V), v (lift g z ≫ γ[(G₂).X,V]) =
      (fun b : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨finTwoEquiv.symm b⟩) • v z)
    (E : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s)
    (hE : ∀ z : ComplexPoint U, E (z ≫ π) = TauCeti.BalancedProduct.mk ℂˣ (coords z) PUnit.unit),
    ∃ (f : U ⟶ V) (g : B ⟶ D), (∀ z : ComplexPoint U, v (z ≫ f) = F (coords z)) ∧
      ((loopTorusCocharacter i j ≫ e.inv).hom.hom ⊗ₘ f) ≫ γ[(G₂).X,V] =
        γ[(G₁).X,U] ≫ f ∧ f ≫ ρ = π ≫ g ∧ IsClosedImmersion g.left := by
  intro a c U V B D π ρ x y coords v hu hv av E hE
  let := a.pair.action
  let := c.pair.action
  let := a.pair.torsorObject.act
  let := c.pair.torsorObject.act
  obtain ⟨labels₀, coords₀, hcoord₀, hEquiv₀⟩ := mkStandardStablePair_rankOne_coordinates m d s hc
  obtain ⟨σ, hσ⟩ := exists_perm_of_coordinate_labels
    (fun (u : ComplexPoint U) k => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S k)))
    labels₀ x (fun u => (coords₀ u).val) (fun u => (coords u).val) hcoord₀ hu
  have hCoordEquiv : ∀ (g : 𝟙_ (Over S) ⟶ (G₁).X) (u : ComplexPoint U),
      coords (lift g u ≫ γ[(G₁).X, U]) =
        SMul.smul (M := ℂˣ) (α := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
          (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
            (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) (coords u) := by
    intro g u
    apply Subtype.ext
    funext j
    rw [hσ (lift g u ≫ γ[(G₁).X, U]) j]
    have h0 := congrFun (congrArg Subtype.val (hEquiv₀ g u)) (σ j)
    refine h0.trans ?_
    change ((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩ : ℂˣ) : ℂ) * (coords₀ u).val (σ j) =
      ((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩ : ℂˣ) : ℂ) * (coords u).val j
    rw [hσ u j]
  have : IsFppfGTorsor (G := (G₁).X) π := a.pair.torsorObject.isTorsor
  have : IsFppfGTorsor (G := (G₂).X) ρ := c.pair.torsorObject.isTorsor
  have : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
  have : IsOpenImmersion c.pair.openTorsor.eps.left := c.pair.isOpen
  have : IsProjective B.hom := (standardPairBaseGeometry 1 s m d hc).2.2
  have : IsProjective D.hom := (standardPairBaseGeometry 2 s m' d' hc').2.2
  have : Smooth (G₁).X.hom := splitTorus_smooth 1
  have : Smooth (G₂).X.hom := splitTorus_smooth 2
  have : SmoothOfRelativeDimension a.pair.dimension
      (AffineSpace (ULift.{0} (Fin a.pair.dimension)) S ↘ S) :=
    AffineSpace.smoothOfRelativeDimension_fin _
  have : Smooth U.hom := by
    change Smooth a.pair.openTorsor.E.hom
    rw [← Over.w a.pair.openTorsor.eps]
    change Smooth (a.pair.openTorsor.eps.left ≫ (AffineSpace (ULift.{0} (Fin a.pair.dimension)) S ↘ S))
    infer_instance
  have : Smooth ((G₁).X ⊗ U).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : AlgebraicGeometry.IsReduced ((G₁).X ⊗ U).left := isReduced_of_smooth ((G₁).X ⊗ U).hom
  have : SmoothOfRelativeDimension c.pair.dimension
      (AffineSpace (ULift.{0} (Fin c.pair.dimension)) S ↘ S) :=
    AffineSpace.smoothOfRelativeDimension_fin _
  have : Smooth V.hom := by
    change Smooth c.pair.openTorsor.E.hom
    rw [← Over.w c.pair.openTorsor.eps]
    change Smooth (c.pair.openTorsor.eps.left ≫ (AffineSpace (ULift.{0} (Fin c.pair.dimension)) S ↘ S))
    infer_instance
  have : Smooth ((G₂).X ⊗ V).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : AlgebraicGeometry.IsReduced ((G₂).X ⊗ V).left := isReduced_of_smooth ((G₂).X ⊗ V).hom
  have : AlgebraicGeometry.IsReduced U.left := isReduced_of_smooth U.hom
  have : IsSeparated V.hom := by
    change IsSeparated c.pair.openTorsor.E.hom
    rw [← Over.w c.pair.openTorsor.eps]
    change IsSeparated (c.pair.openTorsor.eps.left ≫ (AffineSpace (ULift.{0} (Fin c.pair.dimension)) S ↘ S))
    infer_instance
  obtain ⟨f,g,hf,heq,hfg⟩ := exists_powerGraph_map s i j π ρ
    a.pair.openTorsor.eps c.pair.openTorsor.eps x y coords v hu hv hCoordEquiv av e he F hF hact
  refine ⟨f,g,hf,heq,hfg,?_⟩
  obtain ⟨b,hb⟩ : ∃ b : Bool, (if b then i else j) = 1 := by
    rcases hij with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  apply powerGraph_isClosedImmersion s b π ρ a.pair.openTorsor.eps c.pair.openTorsor.eps
    x y coords v hu hv av E hE f g hfg
  intro z
  rw [hf]
  apply Subtype.ext
  funext k
  rw [hF, hb, pow_one]

end HodgeAtoms
