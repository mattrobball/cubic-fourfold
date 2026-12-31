module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public import Mathlib.LinearAlgebra.Basis.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting
import HodgeAtoms.Nodes.«def».geometric_line_euler_class.cup_power
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.SMul

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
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
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" => Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- Blowup cohomology basis: the fixed-locus restrictions of Iritani's finite-slice classes are
the ordinary pullbacks and the Gysin images formed with powers of `h.p`. These form
a homogeneous basis. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis"]
theorem blowup_cohomology_basis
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
    let φOver : Bl[X,I] ⟶ X := Over.homMk I.blowUpπ rfl
    let jOver : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
    let πOver : D[X,I] ⟶ Z[X,I] := masterExceptionalProj X I
    let TX := TopCat.of (ComplexPoint X)
    let TZ := TopCat.of (ComplexPoint Z[X,I])
    let TD := TopCat.of (ComplexPoint D[X,I])
    let TB := TopCat.of (ComplexPoint Bl[X,I])
    let φTop : TB ⟶ TX := TopCat.ofHom (Point.continuousMap φOver)
    let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let d := h.ordinaryDivisorDimension
    let n := h.ordinaryAmbientDimension
    letI : SmoothOfRelativeDimension d (D[X,I]).hom := h.ordinaryDivisorSmooth
    letI : SmoothOfRelativeDimension n (Bl[X,I]).hom := h.ordinaryAmbientSmooth
    letI : T2Space (ComplexPoint D[X,I]) := h.ordinaryDivisorHausdorff
    letI : T2Space (ComplexPoint Bl[X,I]) := h.ordinaryAmbientHausdorff
    letI : SecondCountableTopology (ComplexPoint D[X,I]) := h.ordinaryDivisorSecondCountable
    letI : SecondCountableTopology (ComplexPoint Bl[X,I]) := h.ordinaryAmbientSecondCountable
    letI : IsProjective X.hom := hX.2
    letI : IsProjective (Bl[X,I]).hom := (blowup_projectivity (X := X) I).2
    letI : IsClosedImmersion jOver.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    letI : CompactSpace (ComplexPoint Bl[X,I]) :=
      IsProjective.complexPoint_compactSpace (X := Bl[X,I])
    letI : CompactSpace (ComplexPoint D[X,I]) :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOver).compactSpace
    let orientedD := complexChartTauOrientation d (ComplexPoint D[X,I])
    let orientedB := complexChartTauOrientation n (ComplexPoint Bl[X,I])
    letI := orientedD.choose
    letI := orientedB.choose
    let oD := orientedD.choose_spec.choose
    let oB := orientedB.choose_spec.choose
    let φDeg (q : ℕ) : ↥(Hℂ TX q) →ₗ[ℂ] ↥(Hℂ TB q) :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) φTop q).hom
    ∃ hDim : n = d + 1,
    let centerDegMap (ℓ : Fin (r - 1)) (q : ℕ) :
        ↥(Hℂ TZ q) →ₗ[ℂ] ↥(Hℂ TB (2 * ℓ.val + q + 2)) :=
      (bettiOrientedGysinPushforward ℂ (2 * d) (2 * n)
        (ComplexPoint D[X,I]) (ComplexPoint Bl[X,I]) oD oB jTop
        (2 * ℓ.val + q) (2 * ℓ.val + q + 2) (by omega)).comp
        ((TD.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * ℓ.val) q (2 * ℓ.val + q) rfl
            ((singularCohomologyCupPower TD h.p).val ℓ.val)).comp
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) πTop q).hom)
    let vec : Index → ⨁ k, ↥(Hℂ TB k) :=
      Sum.elim
        (fun i => DirectSum.lof ℂ ℕ (fun k => ↥(Hℂ TB k)) i.1 (φDeg i.1 (bX i.1 i.2)))
        (fun i => DirectSum.lof ℂ ℕ (fun k => ↥(Hℂ TB k)) (2 * i.2.1.val + i.1 + 2)
          (centerDegMap i.2.1 i.1 (bZ i.1 i.2.2)))
    (∀ q, ∀ i : ιX q, (kirwanMapXTilde h q).hom (c.1 q i) = φDeg q (bX q i)) ∧
    (∀ q, ∀ (ℓ : Fin (r - 1)), ∀ i : ιZ q,
      (kirwanMapXTilde h (2 * ℓ.val + q + 2)).hom (c.2.1 q ℓ i) =
        centerDegMap ℓ q (bZ q i)) ∧
    ∃ b : Module.Basis Index ℂ (⨁ k, ↥(Hℂ TB k)), ∀ α, b α = vec α := by
  classical
  have : AlgebraicGeometry.IsIntegral X.left := hX.1
  have : IsProjective X.hom := hX.2
  let Y : SmoothProjectiveComplexVariety := { scheme := X.left, structureMap := X.hom }
  have : Smooth (I.subschemeι ≫ Y.over.hom) := by
    change Smooth (I.subschemeι ≫ X.hom)
    infer_instance
  obtain ⟨hx, hdim, hz⟩ := kirwanBasisImages X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
  have hsplit := ordinary_blowup_cohomology_splitting Y I r hr hcodim g h
  dsimp only [Y, SmoothProjectiveComplexVariety.over,
    Nodes.ROOT.nonempty.general_nonrational.blowup] at hsplit
  obtain ⟨_, e, he⟩ := hsplit
  intro c Index φOver jOver πOver TX TZ TD TB φTop jTop πTop d n orientedD orientedB oD oB φDeg
  refine ⟨hdim, ?_⟩
  intro centerDegMap vec
  refine ⟨hx, hz, ?_⟩
  let BX : Module.Basis (Σ q, ιX q) ℂ (⨁ q, ↥(Hℂ TX q)) := DFinsupp.basis bX
  let BZ : Module.Basis (Σ q, ιZ q) ℂ (⨁ q, ↥(Hℂ TZ q)) := DFinsupp.basis bZ
  let B := BX.prod (DFinsupp.basis (fun _ : Fin (r - 1) => BZ))
  let perm : Index ≃ ((Σ q, ιX q) ⊕ (Σ _ : Fin (r - 1), Σ q, ιZ q)) :=
    Equiv.sumCongr (Equiv.refl _)
      { toFun := fun i => ⟨i.2.1, i.1, i.2.2⟩
        invFun := fun i => ⟨i.2.1, i.1, i.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine ⟨(B.reindex perm.symm).map e, ?_⟩
  intro a
  rw [Module.Basis.map_apply, Module.Basis.reindex_apply]
  change e (B (perm a)) = vec a
  rcases a with ⟨q, i⟩ | ⟨q, l, i⟩
  · change e (B (Sum.inl ⟨q,i⟩)) = _
    have hxv : B (Sum.inl ⟨q,i⟩) =
        (DirectSum.lof ℂ ℕ (fun t => ↥(Hℂ TX t)) q (bX q i), 0) := by
      simp only [B, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, BX,
        LinearMap.inl_apply]
      exact congrArg (fun v => (v, (0 : ⨁ _ : Fin (r - 1), ⨁ t, ↥(Hℂ TZ t))))
        (DFinsupp.basis_apply bX ⟨q,i⟩)
    rw [hxv, ← LinearEquiv.coe_toLinearMap, he]
    have evalLeft {U V M : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup M]
        [Module ℂ U] [Module ℂ V] [Module ℂ M] (f : U →ₗ[ℂ] M) (g : V →ₗ[ℂ] M) (x : U) :
        (f.comp (LinearMap.fst ℂ U V) + g.comp (LinearMap.snd ℂ U V)) (x, 0) = f x := by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_zero, add_zero]
    refine (evalLeft _ _ _).trans ?_
    exact DirectSum.lmap_lof φDeg q (bX q i)
  · change e (B (Sum.inr ⟨l, q, i⟩)) = _
    have hzv : B (Sum.inr ⟨l, q, i⟩) =
        (0, DirectSum.lof ℂ (Fin (r-1)) (fun _ => ⨁ t, ↥(Hℂ TZ t)) l
          (DirectSum.lof ℂ ℕ (fun t => ↥(Hℂ TZ t)) q (bZ q i))) := by
      simp only [B, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, BZ,
        DFinsupp.basis_apply, LinearMap.inr_apply]
      exact congrArg (fun v => ((0 : ⨁ t, ↥(Hℂ TX t)),
        DirectSum.lof ℂ (Fin (r - 1)) (fun _ => ⨁ t, ↥(Hℂ TZ t)) l v))
        (DFinsupp.basis_apply bZ ⟨q,i⟩)
    rw [hzv, ← LinearEquiv.coe_toLinearMap, he]
    erw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_zero, zero_add,
      DirectSum.toModule_lof, DirectSum.toModule_lof, LinearMap.comp_apply]
    dsimp only [vec, centerDegMap, Sum.elim_inr, LinearMap.comp_apply]
    have : T2Space (ComplexPoint D[X,I]) := h.ordinaryDivisorHausdorff
    have : T2Space (ComplexPoint Bl[X,I]) := h.ordinaryAmbientHausdorff
    have : IsProjective (Bl[X,I]).hom := (blowup_projectivity (X := X) I).2
    have : IsClosedImmersion jOver.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    have : CompactSpace (ComplexPoint Bl[X,I]) :=
      IsProjective.complexPoint_compactSpace (X := Bl[X,I])
    have : CompactSpace (ComplexPoint D[X,I]) :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOver).compactSpace
    let := orientedD.choose
    let := orientedB.choose
    have hdeg (a b : ℕ) (ha : 2 * l.val + q + 2 * n = a + 2 * d)
        (hb : 2 * l.val + q + 2 * n = b + 2 * d) (v : ↥(Hℂ TD (2 * l.val + q))) :
        DirectSum.lof ℂ ℕ (fun k => ↥(Hℂ TB k)) a
          (bettiOrientedGysinPushforward ℂ (2 * d) (2 * n)
            (ComplexPoint D[X,I]) (ComplexPoint Bl[X,I]) oD oB jTop (2 * l.val + q) a ha v) =
        DirectSum.lof ℂ ℕ (fun k => ↥(Hℂ TB k)) b
          (bettiOrientedGysinPushforward ℂ (2 * d) (2 * n)
            (ComplexPoint D[X,I]) (ComplexPoint Bl[X,I]) oD oB jTop (2 * l.val + q) b hb v) := by
      obtain rfl : a = b := Nat.add_right_cancel (ha.symm.trans hb)
      rfl
    exact hdeg _ _ _ _ _

end HodgeAtoms

end
