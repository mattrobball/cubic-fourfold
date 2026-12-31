module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.standard
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.graph
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.standard_graph
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_target_cartesian
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.graph_product
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

open HodgeAtoms.Stack
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

set_option backward.isDefEq.respectTransparency false in
/-- The graph on marked free loci gives a Cartesian square of evaluation
products. In the base and associated charts it acts by the same powers. -/
theorem standardPairGraphEvaluation (s i j : ℕ) (hij : i = 1 ∨ j = 1)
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
    (hact : ∀ (t : ℂˣ) z, F (t • z) = loopCocharacter i j t • F z)
    (n : ℕ) (X : Over S) [MulAction ℂˣ (ComplexPoint X)]
    [MulAction (Bool → ℂˣ) (ComplexPoint X)]
    (act₁ : (G₁).X ⊗ X ⟶ X) (act₂ : (G₂).X ⊗ X ⟶ X)
    (hX : ((loopTorusCocharacter i j ≫ e.inv).hom.hom ⊗ₘ 𝟙 X) ≫ act₂ = act₁) :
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
    (E' : ComplexPoint D ≃ₜ torusBorelApproximation Bool PUnit.{1} s)
    (Y : Over B.left) (Z : Over D.left)
    (cover : U ⊗ X ⟶ (Over.map B.hom).obj Y) (cover' : V ⊗ X ⟶ (Over.map D.hom).obj Z)
    (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s)
    (eZ : ComplexPoint ((Over.map D.hom).obj Z) ≃ₜ torusBorelApproximation Bool (ComplexPoint X) s),
    IsAlgebraicAssociatedBundle γ[(G₁).X,U] act₁ π Y cover →
    IsAlgebraicAssociatedBundle γ[(G₂).X,V] act₂ ρ Z cover' →
    (∀ z : ComplexPoint U, E (z ≫ π) = TauCeti.BalancedProduct.mk ℂˣ (coords z) PUnit.unit ∧
      ∀ a : ComplexPoint X, eY (lift z a ≫ cover) =
        TauCeti.BalancedProduct.mk ℂˣ (coords z) a) →
    (∀ z : ComplexPoint V, E' (z ≫ ρ) = TauCeti.BalancedProduct.mk (Bool → ℂˣ) (v z) PUnit.unit ∧
      ∀ a : ComplexPoint X, eZ (lift z a ≫ cover') =
        TauCeti.BalancedProduct.mk (Bool → ℂˣ) (v z) a) →
    let P := (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y)
    let Q := (Over.map D.hom).obj (∏ᶜ fun _ : Fin n => Z)
    ∃ (f : U ⟶ V) (g : B ⟶ D)
      (l : (Over.map B.hom).obj Y ⟶ (Over.map D.hom).obj Z) (r : P ⟶ Q)
      (baseMap : borelApproximation PUnit.{1} s ⟶ torusBorelApproximation Bool PUnit.{1} s)
      (φ : borelApproximation (ComplexPoint X) s ⟶ torusBorelApproximation Bool (ComplexPoint X) s),
      ((loopTorusCocharacter i j ≫ e.inv).hom.hom ⊗ₘ f) ≫ γ[(G₂).X,V] =
        γ[(G₁).X,U] ≫ f ∧ f ≫ ρ = π ≫ g ∧ IsClosedImmersion g.left ∧
      cover ≫ l = (f ▷ X) ≫ cover' ∧
      IsPullback r (Over.homMk (∏ᶜ fun _ : Fin n => Y).hom rfl : P ⟶ B)
        (Over.homMk (∏ᶜ fun _ : Fin n => Z).hom rfl : Q ⟶ D) g ∧
      (∀ k : Fin n, r ≫ (Over.map D.hom).map (Pi.π (fun _ : Fin n => Z) k) =
        (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) k) ≫ l) ∧
      (∀ z, E' (z ≫ g) = baseMap.hom (E z)) ∧
      (∀ z, eZ (z ≫ l) = φ.hom (eY z)) ∧
      (∀ z a, baseMap.hom (TauCeti.BalancedProduct.mk ℂˣ z a) =
        TauCeti.BalancedProduct.mk (Bool → ℂˣ) (F z) a) ∧
      (∀ z a, φ.hom (TauCeti.BalancedProduct.mk ℂˣ z a) =
        TauCeti.BalancedProduct.mk (Bool → ℂˣ) (F z) a) := by
  intro a c U V B D π ρ x y coords v hu hv av E E' Y Z cover cover' eY eZ hY hZ hE hE' P Q
  let := a.pair.torsorObject.act
  let := c.pair.torsorObject.act
  have : IsFppfGTorsor (G := (G₁).X) π := a.pair.torsorObject.isTorsor
  have : IsFppfGTorsor (G := (G₂).X) ρ := c.pair.torsorObject.isTorsor
  obtain ⟨f,g,hf,heq,hfg,hcl⟩ := standardPairPowerGraph s i j hij m d m' d' hc hc' e he
    F hF hact x y coords v hu hv av E (fun z => (hE z).1)
  obtain ⟨l,_,hl,hsq⟩ := associatedBundle_map_isPullback hfg heq hX hY hZ
  obtain ⟨r,hpb,hpr⟩ := exists_fibrePower_graph g n Y Z l hsq
  let baseMap : borelApproximation PUnit.{1} s ⟶ torusBorelApproximation Bool PUnit.{1} s :=
    TopCat.ofHom ⟨fun z => E' (E.symm z ≫ g),
      E'.continuous.comp ((Point.continuous_map g).comp E.symm.continuous)⟩
  let φ : borelApproximation (ComplexPoint X) s ⟶ torusBorelApproximation Bool (ComplexPoint X) s :=
    TopCat.ofHom ⟨fun z => eZ (eY.symm z ≫ l),
      eZ.continuous.comp ((Point.continuous_map l).comp eY.symm.continuous)⟩
  have hi (z : ComplexPoint B) : E' (z ≫ g) = baseMap.hom (E z) := by
    change _ = E' (E.symm (E z) ≫ g)
    rw [Homeomorph.symm_apply_apply]
  have ht (z : ComplexPoint ((Over.map B.hom).obj Y)) : eZ (z ≫ l) = φ.hom (eY z) := by
    change _ = eZ (eY.symm (eY z) ≫ l)
    rw [Homeomorph.symm_apply_apply]
  refine ⟨f,g,l,r,baseMap,φ,heq,hfg,hcl,hl,hpb,hpr,hi,ht,?_,?_⟩
  · intro z a
    cases a
    obtain ⟨u,rfl⟩ := coords.surjective z
    rw [← (hE u).1, ← hi, Category.assoc, ← hfg, ← Category.assoc, (hE' _).1, hf]
  · intro z a
    obtain ⟨u,rfl⟩ := coords.surjective z
    have heq' : lift u a ≫ (f ▷ X) = lift (u ≫ f) a := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← (hE u).2 a, ← ht, Category.assoc, hl, ← Category.assoc, heq', (hE' _).2, hf]

end HodgeAtoms
