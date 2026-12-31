module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.cohomology_basis_index_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family_linear_independent
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Data.ZMod.Defs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The finite homogeneous slice basis `c_α` of the span `H` from `actualSliceFamily`,
its dual basis `ϑ^α ∈ H*` constructed by `Module.Basis.dualBasis`, the class degrees
`d_i = q` and `d_(ℓ,m) = q + 2ℓ + 2`, and the dual coordinate bidegrees `(2 - d_α, d_α mod 2)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis"]
def finiteSliceBasis
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I]))) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
    Module.Basis Index ℂ c.2.2 ×
      Module.Basis Index ℂ (Module.Dual ℂ c.2.2) ×
      (Index → ℕ) ×
      (Index → ℤ × ZMod 2) := by
  classical
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  let H := fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) q)
  let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
  let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
  have : AlgebraicGeometry.IsIntegral X.left := hX.1
  have : IsProjective X.hom := hX.2
  have : IsProjective (Z[X,I]).hom := by
    obtain ⟨P⟩ := hX.2.nonempty_presentation
    have : IsClosedImmersion P.immersion := P.isClosedImmersion
    exact ⟨⟨{
      ambientDimension := P.ambientDimension
      immersion := I.subschemeι ≫ P.immersion
      isClosedImmersion := inferInstance
      immersion_toBase := by
        change (I.subschemeι ≫ P.immersion) ≫ _ = I.subschemeι ≫ X.hom
        rw [Category.assoc, P.immersion_toBase]
    }⟩⟩
  have : AlgebraicGeometry.IsIntegral (Z[X,I]).left := inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  have : ConnectedSpace (Z[X,I]).left := inferInstanceAs (ConnectedSpace I.subscheme)
  have : Smooth (Z[X,I]).hom := inferInstanceAs (Smooth (I.subschemeι ≫ X.hom))
  have : Finite (Σ q, ιX q) := cohomologyBasisIndexFinite X bX
  have : Finite (Σ q, ιZ q) := cohomologyBasisIndexFinite Z[X,I] bZ
  have : Finite (Σ q, Fin (r - 1) × ιZ q) :=
    Finite.of_equiv (Fin (r - 1) × Σ q, ιZ q)
      { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
        invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have : Finite Index := inferInstance
  let vec : Index → ⨁ k, H k :=
    Sum.elim
      (fun i => DirectSum.lof ℂ ℕ H i.1 (c.1 i.1 i.2))
      (fun i => DirectSum.lof ℂ ℕ H (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2))
  have hc_span : c.2.2 = Submodule.span ℂ (Set.range vec) := by
    have hrange : Set.range vec =
        Set.range (fun i : Σ q, ιX q => DirectSum.lof ℂ ℕ H i.1 (c.1 i.1 i.2)) ∪
          Set.range (fun i : Σ q, Fin (r - 1) × ιZ q =>
            DirectSum.lof ℂ ℕ H (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)) := by
      ext x
      constructor
      · rintro ⟨a | b, rfl⟩
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨b, rfl⟩
      · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
        · exact ⟨Sum.inl a, rfl⟩
        · exact ⟨Sum.inr b, rfl⟩
    rw [hrange]
    rfl
  have hmem : ∀ α : Index, vec α ∈ c.2.2 := by
    intro α
    rw [hc_span]
    exact Submodule.subset_span ⟨α, rfl⟩
  let vecSub : Index → c.2.2 := fun α => ⟨vec α, hmem α⟩
  have hli_amb : LinearIndependent ℂ vec :=
    actualSliceFamilyLinearIndependent X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
  have hli : LinearIndependent ℂ vecSub :=
    hli_amb.of_comp c.2.2.subtype
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range vecSub) := by
    intro x _
    have hx : (x : ⨁ k, H k) ∈ Submodule.span ℂ (Set.range vec) := hc_span ▸ x.2
    have hmap : Submodule.map c.2.2.subtype (Submodule.span ℂ (Set.range vecSub)) =
        Submodule.span ℂ (Set.range vec) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hmap] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  let basis : Module.Basis Index ℂ c.2.2 := Module.Basis.mk hli hspan
  let dualBasis : Module.Basis Index ℂ (Module.Dual ℂ c.2.2) := basis.dualBasis
  let classDegree : Index → ℕ :=
    Sum.elim (fun i => i.1) (fun i => i.1 + 2 * i.2.1.val + 2)
  let dualBidegree : Index → ℤ × ZMod 2 :=
    fun α => (2 - (classDegree α : ℤ), (classDegree α : ZMod 2))
  exact (basis, dualBasis, classDegree, dualBidegree)

end HodgeAtoms
