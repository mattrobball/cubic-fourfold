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

/-- On a center index `(q, l, a)`, the finite-slice Kirwan class is the degree-shifted
complex oriented Gysin pushforward of the `l`-th exceptional hyperplane power cupped with the
pullback of the center basis class. -/
theorem finiteSliceKirwanClasses_inr_kirwan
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
    (hDim : h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1)
    (q : ℕ) (l : Fin (r - 1)) (a : ιZ q) :
    let j : D[X.over,I] ⟶ Bl[X.over,I] :=
      Over.homMk I.exceptionalDivisor.subschemeι rfl
    let D := ComplexPoint D[X.over,I]
    let B := ComplexPoint Bl[X.over,I]
    let d := h.ordinaryDivisorDimension
    let n := h.ordinaryAmbientDimension
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective Bl[X.over,I].hom := (blowup_projectivity (X := X.over) I).2
    letI : IsClosedImmersion j.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    letI : CompactSpace B := IsProjective.complexPoint_compactSpace (X := Bl[X.over,I])
    letI : CompactSpace D :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion j).compactSpace
    letI := h.ordinaryDivisorSmooth
    letI := h.ordinaryAmbientSmooth
    letI := h.ordinaryDivisorHausdorff
    letI := h.ordinaryAmbientHausdorff
    letI := h.ordinaryDivisorSecondCountable
    letI := h.ordinaryAmbientSecondCountable
    let orientedD := complexChartTauOrientation d D
    let orientedB := complexChartTauOrientation n B
    letI := orientedD.choose
    letI := orientedB.choose
    let oD := orientedD.choose_spec.choose
    let oB := orientedB.choose_spec.choose
    let k := 2 * l.val + q
    let pPower := (singularCohomologyCupPower (TopCat.of D) h.p).val l.val
    let πScheme := (I.comapIso I.blowUpπ).hom ≫
      Limits.pullback.snd I.blowUpπ I.subschemeι
    let π : D[X.over,I] ⟶ Z[X.over,I] := Over.homMk πScheme (by
      change πScheme ≫ I.subschemeι ≫ X.over.hom =
        I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.over.hom
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      simp [πScheme, Scheme.IdealSheafData.exceptionalDivisor])
    let push := bettiOrientedGysinPushforward ℂ (2 * d) (2 * n) D B oD oB
      (TopCat.ofHom (Point.continuousMap j)) k (k + 2) (by omega)
    finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ
        (Sum.inr ⟨q, l, a⟩) =
      DirectSum.of _ (k + 2) (push ((TopCat.of D).singularCup ℂ
        (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        (2 * l.val) q k rfl pPower
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap π)) q).hom
          (bZ q a)))) := by
  classical
  intro j D B d n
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
          (Sum.inr ⟨q, l, a⟩) =
        DirectSum.of (fun q => (TopCat.of (ComplexPoint
            (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)
            (2 * l.val + q + 2)
          ((kirwanMapXTilde h (2 * l.val + q + 2)).hom
            ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
              g h bX bZ ux uz).2.1 q l a)) := by
    rw [finiteSliceKirwanClasses_def]
    dsimp only
    rw [finiteSliceBasis_val X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ ux uz (Sum.inr ⟨q, l, a⟩)]
    exact masterKirwanMapTotal_apply_of X.over I g h (2 * l.val + q + 2)
      ((actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
        g h bX bZ ux uz).2.1 q l a)
  rw [hkir]
  have hB := kirwanBasisImages X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
    g h bX bZ ux uz
  obtain ⟨hBase, hDim', hCenter⟩ := hB
  have hC := hCenter q l a
  dsimp only at hC ⊢
  rw [hC]
  rfl

end HodgeAtoms
