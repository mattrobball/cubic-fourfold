module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.finite_slice_kirwan_classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images
public import HodgeAtoms.Nodes.def.iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" => Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- On a base index `(q, a)`, the finite-slice Kirwan class is the degree-`q` component
given by pulling back the basis class `bX q a` along the blowup morphism. -/
theorem finiteSliceKirwanClasses_inl_kirwan
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (q : ℕ) (a : ιX q) :
    let φ : Bl[X.over,I] ⟶ X.over := Over.homMk I.blowUpπ rfl;
    finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ
        (Sum.inl ⟨q, a⟩) =
      DirectSum.of _ q ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap φ)) q).hom (bX q a)) := by
  classical
  intro φ
  let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
  let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
  letI : IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  have hkir :
      finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ
          (Sum.inl ⟨q, a⟩) =
        DirectSum.of (fun q => (TopCat.of (ComplexPoint
            (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)
            q
          ((kirwanMapXTilde h q).hom
            ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
              g h bX bZ ux uz).1 q a)) := by
    rw [finiteSliceKirwanClasses_def]
    dsimp only
    rw [finiteSliceBasis_val X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ ux uz (Sum.inl ⟨q, a⟩)]
    exact masterKirwanMapTotal_apply_of X.over I g h q
      ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
        g h bX bZ ux uz).1 q a)
  rw [hkir]
  have hB := kirwanBasisImages X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
    g h bX bZ ux uz
  obtain ⟨hBase, _, _⟩ := hB
  have hC := hBase q a
  dsimp only at hC ⊢
  rw [hC]
  rfl

end HodgeAtoms
