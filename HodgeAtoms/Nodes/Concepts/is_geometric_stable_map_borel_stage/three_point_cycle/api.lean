module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.smooth_projective.api
import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product.three_point.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.scheme_evaluation.virtual.api
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.diagonal.api
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack AlgebraicTopology.Singular MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem IsGeometricStableMapBorelStage.threePoint_cycle
    {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] {s : ℕ}
    {st : FiniteBorelDescendantStage PUnit.{1} 3 s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s)}
    (h : IsGeometricStableMapBorelStage Y 3 0 s st) :
    ∀ hd : st.v PUnit.unit + s = ((TopologicalSpace.dim Y.over.left + s : ℕ) : ℤ),
      letI := st.integral
      letI := st.noetherian
      letI := st.projective
      letI := st.finiteType
      let t := TopologicalSpace.dim Y.over.left + s
      let i := PUnit.unit
      let vir := (Equiv.ofBijective _ (st.homotopy i)).symm (st.cone i)
      let e := (exists_addEquiv_chowGroup_schemeStack ℂ st.P.left (t : ℤ)).choose
      let z : Homology ℚ (TopCat.of (ComplexPoint st.P)) (2 * t) :=
        projectiveCycleClass st.P (t : ℤ)
          ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
            (chowProperPushforward ℂ (t : ℤ) (st.hM i) st.hP (st.ev i) (st.proper i)
              (hd ▸ vir)))
      ∃ (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)),
        let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
        let B := a.pair.quotient
        let U := a.pair.torsorObject.E
        letI := a.pair.action
        ∃ (W : Over B.left) (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s)
          (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
          (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1))),
          let Z := (Over.map B.hom).obj W
          ∃ (cover : U ⊗ Y.over ⟶ Z)
            (eY : ComplexPoint Z ≃ₜ borelApproximation (ComplexPoint Y.over) s)
            (_ : AlgebraicGeometry.IsIntegral Z.left) (_ : SmoothOfRelativeDimension t Z.hom)
            (_ : IsProjective Z.hom) (δ : TopCat.of (ComplexPoint Z) ⟶ TopCat.of (ComplexPoint st.P)),
            (∀ (u : ComplexPoint U) (j : Fin (s + 1)),
              (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
                ((u ≫ a.pair.openTorsor.eps).left.appTop
                  (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) ∧
            BorelAssociatedBundleChart s U Y.over B W a.pair.torsorObject.π cover coordinates eB eY ∧
            IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := U))
              (((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
              a.pair.torsorObject.π W cover ∧
            z = homologyMap ℚ (2 * t) δ (rationalFundamentalClass t Z) ∧
            δ ≫ st.p = TopCat.ofHom eY.toContinuousMap ≫
              borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
                (fun _ _ => rfl) s ∧
            ∀ i, δ ≫ st.pr i = TopCat.ofHom eY.toContinuousMap := by
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let X := stableMapEquivariantChowStack Y T hT 3 0 (𝟙 T)
  let d := X.toStackOver.chowDimension
  have hc : d - (d + 1) < ((s + 1 : ℕ) : ℤ) := by omega
  let a := mkStandardStablePair (k := ℂ) (r := 1) (d + 1) d (s + 1) hc
  let B := a.pair.quotient
  let m := TopologicalSpace.dim Y.over.left
  let _ := a.pair.action
  obtain ⟨-, _, _, _, r₁, r₀, A, H, _, _, _, _, hdim, hB, H', _, hSA⟩ := h
  obtain ⟨-, W, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, hAlg, -, hInt, hNoeth,
    hProj, hFT, hP, br, ev, marks, lines, inv, hstage⟩ := hSA
  let Z := (Over.map B.hom).obj W
  let P := (Over.map B.hom).obj (∏ᶜ fun _ : Fin 3 => W)
  let Δ : Z ⟶ P := (Over.map B.hom).map (Pi.lift (fun _ : Fin 3 => 𝟙 W))
  have hb : SmoothOfRelativeDimension s B.hom := by
    have hb' := pair_quotient_smoothOfRelativeDimension 1 a
    have ha : a.pair.dimension = s + 1 := hdim
    rw [ha, Nat.add_sub_cancel] at hb'
    exact hb'
  have hm : SmoothOfRelativeDimension m Y.over.hom := inferInstance
  have ht := a.pair.openTorsor.isTorsor
  obtain ⟨hI, hPr, hSm⟩ := associatedBundle_smoothProjective_properties
    (m := m) (s := s) (B := B) (Y := W) hAlg hInt hProj
  have hZ : Smooth Z.hom := SmoothOfRelativeDimension.smooth (m + s) Z.hom
  let V : SmoothProjectiveComplexVariety := ⟨Z.left, Z.hom⟩
  have hδ : IsProper Δ.left := by
    have : IsProper (Δ.left ≫ P.hom) := by rw [Δ.w]; exact IsProjective.isProper (f := Z.hom)
    exact IsProper.of_comp Δ.left P.hom
  obtain ⟨c, he, hdiag⟩ := marks.threePoint_diagonal Y T hT (𝟙 T) a B W _ hP br yr ev
  rw [hstage]
  intro hd
  refine ⟨d + 1, d, hc, W, eB, coordinates, labels, cover, eY, hI, hSm, hPr,
    complexAnalytification.map Δ, hcoord, hchart, hAlg, ?_, geometricBorelEvaluationProjections_diagonal 3 hchart⟩
  have hV : SmoothOfRelativeDimension (m + s) V.structureMap := hSm
  have hvft : LocallyOfFiniteType V.over.hom := (inferInstance : LocallyOfFiniteType Z.hom)
  have : LocallyOfFiniteType (V.over.left ↘ S) := hvft
  have : IsLocallyNoetherian V.over.left := LocallyOfFiniteType.isLocallyNoetherian V.over.hom
  exact projectiveCycleClass_virtualEvaluation_of_equivalence V (m + s) P Δ _ hB _ _ H'
    ((r₀ : ℤ) - r₁ + s) (by omega) hd hP ev marks.2.2.2.1 c he hdiag (by
      rw [show (r₀ : ℤ) - r₁ + s = (s : ℤ) + r₀ - r₁ by omega]
      exact H'.presentation.homotopy)

end HodgeAtoms
