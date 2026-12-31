module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_exceptional_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_exceptional_positive
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

set_option maxHeartbeats 1200000 in
/-- The Kirwan map takes the two actual slice families to blowdown pullbacks
and to the complex-oriented Gysin images formed with powers of `h.p` on the divisor. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images"]
theorem kirwanBasisImages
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
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    let φ : Bl[X,I] ⟶ X := Over.homMk I.blowUpπ rfl
    let j : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
    let πScheme := (I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι
    let π : D[X,I] ⟶ Z[X,I] := Over.homMk πScheme (by
      change πScheme ≫ (I.subschemeι ≫ X.hom) =
        I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom)
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      simp [πScheme, Scheme.IdealSheafData.exceptionalDivisor])
    (∀ q i, (kirwanMapXTilde h q).hom (c.1 q i) =
      pull (TopCat.ofHom (Point.continuousMap φ)) q (bX q i)) ∧
    let D := ComplexPoint D[X,I]
    let B := ComplexPoint Bl[X,I]
    let d := h.ordinaryDivisorDimension
    let n := h.ordinaryAmbientDimension
    letI := h.ordinaryDivisorSmooth
    letI := h.ordinaryAmbientSmooth
    letI := h.ordinaryDivisorHausdorff
    letI := h.ordinaryAmbientHausdorff
    letI := h.ordinaryDivisorSecondCountable
    letI := h.ordinaryAmbientSecondCountable
    letI : IsProjective X.hom := hX.2
    letI : IsProjective (Bl[X,I]).hom := (blowup_projectivity I).2
    letI : IsClosedImmersion j.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    letI : CompactSpace B := IsProjective.complexPoint_compactSpace (X := Bl[X,I])
    letI : CompactSpace D := (ComplexPoint.isClosedEmbedding_map_of_closedImmersion j).compactSpace
    let orientedD := complexChartTauOrientation d D
    let orientedB := complexChartTauOrientation n B
    letI := orientedD.choose
    letI := orientedB.choose
    let oD := orientedD.choose_spec.choose
    let oB := orientedB.choose_spec.choose
    ∃ hDim : n = d + 1,
    let push (k : ℕ) := bettiOrientedGysinPushforward ℂ (2 * d) (2 * n) D B
      oD oB (TopCat.ofHom (Point.continuousMap j)) k (k + 2) (by omega)
    ∀ q (l : Fin (r - 1)) i,
      let k := 2 * l.val + q
      let pPower := (singularCohomologyCupPower (TopCat.of D) h.p).val l.val
      (kirwanMapXTilde h (k + 2)).hom (c.2.1 q l i) =
        push k ((TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl pPower
          (pull (TopCat.ofHom (Point.continuousMap π)) q (bZ q i))) := by
  classical
  have hOrdinaryDim := (kirwanBasisImagesDimension X I r hr hcodim g h).2
  constructor
  · exact kirwanBasisImagesBase X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
  · refine ⟨?_, ?_⟩
    · simpa using hOrdinaryDim
    · intro push q l i
      by_cases hzero : l.val = 0
      · exact kirwanBasisImagesExceptionalZero X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
          hOrdinaryDim q l i hzero
      · exact kirwanBasisImagesExceptionalPositive X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
          hOrdinaryDim q l i hzero

end HodgeAtoms
