module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.BlowUp.ProductCenter
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import Hironaka.Scheme.Smooth.ExceptionalBundle
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.Projective.Space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace

public section

open CategoryTheory

namespace HodgeAtoms

/-- Every complex point of a smooth center in a codimension-at-least-two blow-up has a
complex point above it. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_homeomorphism.center_surjective"]
theorem relative_pair_cohomology_complement_homeomorphism_center_surjective

    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X)
    (I : X.left.IdealSheafData)

    (hXsmooth : AlgebraicGeometry.Smooth X.hom)
    (hXconnected : _root_.IsConnected (Set.univ : Set X.left))
    (hZsmooth : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom))
    (hZconnected : _root_.IsConnected (Set.univ : Set I.subscheme))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r)
    (hblowup : AlgebraicGeometry.IsBlowUp I φ.left) :

    let Z : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.subschemeι ≫ X.hom)
    let i : Z ⟶ X := Over.homMk I.subschemeι rfl
    let zPoints : Set (AlgebraicGeometry.ComplexPoint X) :=
      Set.range (AlgebraicGeometry.Point.map i)
    let dPoints : Set (AlgebraicGeometry.ComplexPoint B) :=
      (AlgebraicGeometry.Point.map φ) ⁻¹' zPoints

    ∀ y ∈ zPoints, ∃ b ∈ dPoints, AlgebraicGeometry.Point.map φ b = y := by
  intro Z i zPoints dPoints
  intro y hy
  rcases hy with ⟨zPoint, rfl⟩
  letI : ConnectedSpace X.left := connectedSpace_iff_univ.mpr hXconnected
  letI : AlgebraicGeometry.Smooth X.hom := hXsmooth
  have hXirr : IrreducibleSpace X.left :=
    irreducibleSpace_of_smooth_connectedSpace X.hom
  letI : IrreducibleSpace X.left := hXirr
  have hXred : AlgebraicGeometry.IsReduced X.left :=
    AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth X.hom
  have hXint : AlgebraicGeometry.IsIntegral X.left :=
    (AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced X.left).2
      ⟨hXirr, hXred⟩
  letI : AlgebraicGeometry.IsIntegral X.left := hXint
  letI : ConnectedSpace I.subscheme := connectedSpace_iff_univ.mpr hZconnected
  letI : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom) := hZsmooth
  have hZirr : IrreducibleSpace I.subscheme :=
    irreducibleSpace_of_smooth_connectedSpace (I.subschemeι ≫ X.hom)
  letI : IrreducibleSpace I.subscheme := hZirr
  have hZred : AlgebraicGeometry.IsReduced I.subscheme :=
    AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth (I.subschemeι ≫ X.hom)
  have hZint : AlgebraicGeometry.IsIntegral I.subscheme :=
    (AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced I.subscheme).2
      ⟨hZirr, hZred⟩
  letI : AlgebraicGeometry.IsIntegral I.subscheme := hZint
  have hXrel : AlgebraicGeometry.SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom := by
    infer_instance
  have hZrel : AlgebraicGeometry.SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme)
      (I.subschemeι ≫ X.hom) := by
    infer_instance
  letI : AlgebraicGeometry.SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom := hXrel
  letI : AlgebraicGeometry.SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme)
      (I.subschemeι ≫ X.hom) := hZrel
  have hdimX : topologicalKrullDim X.left = TopologicalSpace.dim X.left := by
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom
  have hdimZ : topologicalKrullDim I.subscheme = TopologicalSpace.dim I.subscheme := by
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (I.subschemeι ≫ X.hom)
  have hcastdims : (TopologicalSpace.dim X.left : WithBot ℕ∞) =
      (TopologicalSpace.dim I.subscheme : WithBot ℕ∞) + r := by
    simpa [hdimX, hdimZ] using hcodim
  have hdims : TopologicalSpace.dim X.left = TopologicalSpace.dim I.subscheme + r := by
    exact_mod_cast hcastdims
  have hrle : r ≤ TopologicalSpace.dim X.left := by omega
  have hZdim : TopologicalSpace.dim X.left - r = TopologicalSpace.dim I.subscheme := by omega
  have hZrel' : AlgebraicGeometry.SmoothOfRelativeDimension
      (TopologicalSpace.dim X.left - r) (I.subschemeι ≫ X.hom) := by
    rw [hZdim]
    exact hZrel
  letI : AlgebraicGeometry.SmoothOfRelativeDimension
      (TopologicalSpace.dim X.left - r) (I.subschemeι ≫ X.hom) := hZrel'
  let z : I.subscheme := zPoint.underlying
  have hproj := AlgebraicGeometry.exists_iso_fiber_proj X.hom
    (TopologicalSpace.dim X.left) r I hrle z
  have hfiber : ∃ b : AlgebraicGeometry.ComplexPoint B,
      AlgebraicGeometry.Point.map φ b = AlgebraicGeometry.Point.map i zPoint := by
    rcases hproj with ⟨e, he⟩
    let i0 : Fin r := ⟨0, by omega⟩
    let v : Fin r → I.subscheme.residueField z := fun i => if i = i0 then 1 else 0
    have hv : v ≠ 0 := by
      intro hv
      have h := congrFun hv i0
      simp [v] at h
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n + 1 = r :=
      ⟨r - 1, Nat.sub_add_cancel (by omega : 1 ≤ r)⟩
    let iChart : Fin (n + 1) := ⟨0, by omega⟩
    let v₀ : Fin n → I.subscheme.residueField z := fun _ => 0
    let pAff := AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (MvPolynomial.aeval
        (R := I.subscheme.residueField z) (S₁ := I.subscheme.residueField z) v₀).toRingHom)
    let pK₀ := pAff ≫ AlgebraicGeometry.ProjectiveSpace.chart (R := I.subscheme.residueField z) iChart
    letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin r) (I.subscheme.residueField z)) :=
      MvPolynomial.gradedAlgebra
    have hs : AlgebraicGeometry.ProjectiveSpace n (I.subscheme.residueField z) =
        AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin r) (I.subscheme.residueField z)) := by
      dsimp [AlgebraicGeometry.ProjectiveSpace]
      exact congrArg (fun m =>
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin m)
            (I.subscheme.residueField z)) := MvPolynomial.gradedAlgebra
        AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin m) (I.subscheme.residueField z))) hn
    let pK : AlgebraicGeometry.Spec (CommRingCat.of (I.subscheme.residueField z)) ⟶
        AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin r) (I.subscheme.residueField z)) :=
      hs ▸ pK₀
    have hpK : pK ≫ AlgebraicGeometry.Proj.projToSpec (Fin r)
        (I.subscheme.residueField z) = 𝟙 _ := by
      cases hn
      dsimp [pK, pK₀, pAff]
      rw [AlgebraicGeometry.Proj.projToSpec]
      simp only [Category.assoc]
      change AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (MvPolynomial.aeval
            (R := I.subscheme.residueField z) (S₁ := I.subscheme.residueField z) v₀).toRingHom) ≫
        (AlgebraicGeometry.ProjectiveSpace.chart (R := I.subscheme.residueField z) iChart ≫
          AlgebraicGeometry.ProjectiveSpace.toSpec n (I.subscheme.residueField z)) = _
      rw [AlgebraicGeometry.ProjectiveSpace.chart_toSpec]
      rw [← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_id]
      congr 1
      ext x
      simp [MvPolynomial.aeval_C]
    letI : IsLocalHom zPoint.stalkHom.hom := zPoint.stalkData.2.2
    let α := I.subscheme.descResidueField zPoint.stalkHom
    let u := AlgebraicGeometry.Spec.map α ≫ pK ≫ e.inv
    let J := I.comap I.blowUpπ
    let F := AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap J I I.blowUpπ
      (AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap I I.blowUpπ)
    have heInv : e.inv ≫ F.fiberToSpecResidueField z =
        AlgebraicGeometry.Proj.projToSpec (Fin r) (I.subscheme.residueField z) := by
      rw [← he]
      simp
    have hu : u ≫ F.fiberToSpecResidueField z = AlgebraicGeometry.Spec.map α := by
      dsimp [u]
      simp only [Category.assoc, heInv, hpK, Category.comp_id]
      exact Category.comp_id _
    have hz : AlgebraicGeometry.Spec.map α ≫ I.subscheme.fromSpecResidueField z = zPoint.left := by
      simpa [α, z, AlgebraicGeometry.Point.stalkData, AlgebraicGeometry.Point.stalkHom,
        AlgebraicGeometry.Point.underlying, AlgebraicGeometry.SpecToEquivOfLocalRing] using
        (AlgebraicGeometry.Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField
          ℂ I.subscheme zPoint.left)
    have hcenter : u ≫ F.fiberι z ≫ J.subschemeι ≫ I.blowUpπ =
        zPoint.left ≫ I.subschemeι := by
      calc
        u ≫ F.fiberι z ≫ J.subschemeι ≫ I.blowUpπ =
            u ≫ F.fiberι z ≫ F ≫ I.subschemeι := by
          simp [F, J, Category.assoc]
        _ = u ≫ F.fiberToSpecResidueField z ≫ I.subscheme.fromSpecResidueField z ≫
            I.subschemeι := by
          rw [AlgebraicGeometry.Scheme.Hom.fiber_fac_assoc]
        _ = zPoint.left ≫ I.subschemeι := by
          rw [reassoc_of% hu, reassoc_of% hz]
    obtain ⟨eB, heB, _⟩ := AlgebraicGeometry.IsBlowUp.exists_iso
      (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isBlowUp I) hblowup
    let bLeft : AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ B.left :=
      u ≫ F.fiberι z ≫ J.subschemeι ≫ eB.hom
    have hBbase : bLeft ≫ φ.left = u ≫ F.fiberι z ≫ J.subschemeι ≫ I.blowUpπ := by
      calc
        bLeft ≫ φ.left =
            u ≫ F.fiberι z ≫ J.subschemeι ≫ eB.hom ≫ φ.left := rfl
        _ = u ≫ F.fiberι z ≫ J.subschemeι ≫ I.blowUpπ := by
          rw [heB]
    have hbOver : bLeft ≫ B.hom = 𝟙 _ := by
      calc
        bLeft ≫ B.hom = bLeft ≫ φ.left ≫ X.hom := by rw [← Over.w φ]
        _ = (bLeft ≫ φ.left) ≫ X.hom := by
          exact (Category.assoc _ _ _).symm
        _ = (u ≫ F.fiberι z ≫ J.subschemeι ≫ I.blowUpπ) ≫ X.hom :=
          congrArg (fun f => f ≫ X.hom) hBbase
        _ = (zPoint.left ≫ I.subschemeι) ≫ X.hom :=
          congrArg (fun f => f ≫ X.hom) hcenter
        _ = zPoint.left ≫ Z.hom := rfl
        _ = 𝟙 _ := Over.w zPoint
    let b : AlgebraicGeometry.ComplexPoint B := Over.homMk bLeft hbOver
    have hmapLeft : bLeft ≫ φ.left = zPoint.left ≫ i.left := by
      calc
        bLeft ≫ φ.left = u ≫ F.fiberι z ≫ J.subschemeι ≫ I.blowUpπ := hBbase
        _ = zPoint.left ≫ I.subschemeι := hcenter
        _ = zPoint.left ≫ i.left := rfl
    have hmap : AlgebraicGeometry.Point.map φ b = AlgebraicGeometry.Point.map i zPoint :=
      Over.OverMorphism.ext hmapLeft
    exact ⟨b, hmap⟩
  rcases hfiber with ⟨b, hb⟩
  refine ⟨b, ?_, hb⟩
  change AlgebraicGeometry.Point.map φ b ∈ Set.range (AlgebraicGeometry.Point.map i)
  exact ⟨zPoint, hb.symm⟩

end HodgeAtoms
