module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- Coordinates and curve monomials for the deformation-to-the-normal-cone blowup
`W = Bl_{Z × {0}}(X × ℙ¹)` of a smooth integral projective variety `X` over a field `K` along a smooth
integral closed subvariety `Z` of codimension `r ≥ 2`, with coefficients in a semiring `R`:
1. the formal monomial map `(d, k, l, m) ↦ Q^d x^k y^l S^m` from the abstract lattice
   `L = N₁(X) ⊕ ℤ³` into its group algebra `R[L]`;
2. the numerical curve coordinate homomorphism `c : N₁(W) →+ L`,
   `δ ↦ (pr₁_* φ̂_* δ, [X] · δ, -[D̂] · δ, 0)`;
3. the induced curve monomial map `δ ↦ Q_W^δ = Q^d x^k y^l` in `R[L]`;
4. the additive grading `deg : L →+ ℤ` with `deg Q^d = 2 (c₁(T_X) · d)`, `deg x = 4`,
   `deg y = 2r`, and `deg S = 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials"]
noncomputable def coordinatesAndCurveMonomials
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pr1 := (fst X Pline[S[K]]).left
    let hpr1 : IsProper pr1 := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let NW := oneCycleGroup (C[X,I].blowUp) ⧸
      (⨅ L : InvertibleSheaf (C[X,I].blowUp), (oneCyclePairing w L).ker)
    ((NX × (Fin 3 → ℤ)) → AbstractLatticeAlgebra R NX) ×
      (NW →+ NX × (Fin 3 → ℤ)) ×
      (NW → AbstractLatticeAlgebra R NX) ×
      ((NX × (Fin 3 → ℤ)) →+ ℤ) := by
  intro XP1 pr1 hpr1 hXP1 phiHat hphiHat w hw NX NW
  letI : X.left.Over S[K] := ⟨X.hom⟩
  haveI : IsProper (X.left ↘ S[K]) := by
    change IsProper X.hom
    infer_instance
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hNotTop : topologicalKrullDim X.left ≠ ⊤ :=
    topologicalKrullDim_ne_top_of_locallyOfFiniteType X.hom
  have hNotBot : topologicalKrullDim X.left ≠ ⊥ := by
    rw [topologicalKrullDim, Order.krullDim_ne_bot_iff]
    obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
    exact ⟨⟨closure ({x} : Set X.left), isIrreducible_singleton.closure, isClosed_closure⟩⟩
  let dimension := (topologicalKrullDim X.left).unbot hNotBot
  have hFinite : dimension ≠ ⊤ := by
    intro hTop
    apply hNotTop
    rw [← WithBot.coe_unbot (topologicalKrullDim X.left) hNotBot]
    change (dimension : WithBot ℕ∞) = ⊤
    rw [hTop]
    exact WithBot.coe_top
  let dimX := dimension.untop hFinite
  have hDim : topologicalKrullDim X.left = (dimX : WithBot ℕ∞) := by
    rw [← WithBot.coe_unbot (topologicalKrullDim X.left) hNotBot]
    change (dimension : WithBot ℕ∞) = _
    rw [← WithTop.coe_untop dimension hFinite]
    rfl
  haveI : SmoothOfRelativeDimension dimX (X.left ↘ S[K]) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq X.hom hDim
  let coordAndMon :=
    blowupCurveCoordinateHomomorphism (K := K) R X I r hr hcodim model g
  let deg :=
    gradingOfCurveMonomials (k := K) (X := X.left) dimX (r : ℤ)
  exact (fun v => AddMonoidAlgebra.single v (1 : R), coordAndMon.1, coordAndMon.2, deg)

/-- The lattice grading in the coordinate data has only even values. -/
theorem coordinatesAndCurveMonomials_degree_even
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    ∀ v : NX × (Fin 3 → ℤ),
      Even ((coordinatesAndCurveMonomials R X I r hr hcodim model g).2.2.2 v) := by
  intro NX v
  letI : X.left.Over S[K] := ⟨X.hom⟩
  haveI : IsProper (X.left ↘ S[K]) := by
    change IsProper X.hom
    infer_instance
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hNotTop : topologicalKrullDim X.left ≠ ⊤ :=
    topologicalKrullDim_ne_top_of_locallyOfFiniteType X.hom
  have hNotBot : topologicalKrullDim X.left ≠ ⊥ := by
    rw [topologicalKrullDim, Order.krullDim_ne_bot_iff]
    obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
    exact ⟨⟨closure ({x} : Set X.left), isIrreducible_singleton.closure, isClosed_closure⟩⟩
  let dimension := (topologicalKrullDim X.left).unbot hNotBot
  have hFinite : dimension ≠ ⊤ := by
    intro hTop
    apply hNotTop
    rw [← WithBot.coe_unbot (topologicalKrullDim X.left) hNotBot]
    change (dimension : WithBot ℕ∞) = ⊤
    rw [hTop]
    exact WithBot.coe_top
  let dimX := dimension.untop hFinite
  have hDim : topologicalKrullDim X.left = (dimX : WithBot ℕ∞) := by
    rw [← WithBot.coe_unbot (topologicalKrullDim X.left) hNotBot]
    change (dimension : WithBot ℕ∞) = _
    rw [← WithTop.coe_untop dimension hFinite]
    rfl
  haveI : SmoothOfRelativeDimension dimX (X.left ↘ S[K]) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq X.hom hDim
  exact gradingOfCurveMonomials_even dimX _ v

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
