module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.smooth_projective_dimension
import Mathlib.Algebra.DirectSum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.sub_hodge_group_incl_stabilizes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.hodge_subspace_stabilizer.point_preserves_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.sub_hodge_group_incl_restriction_exists.restriction_circle_points_land
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.sub_hodge_group_incl_restriction_exists.factor_through_hodge_group_from_circle_points
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Submodule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Data.Finsupp.Interval
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.ModelTheory.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.LocalRing.ResidueField.Separable
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.ProperAction.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.hodge_group_kills_hopf_ideal
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.AffineGroupScheme.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import Mathlib.AlgebraicGeometry.Group.Affine
import StacksFrontier.AlgebraicGeometry.RelativeWeakNormalizationAway.Criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dominant_group_scheme_hom_surjective

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Algebra AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety

attribute [local instance] MvPolynomial.gradedAlgebra
open scoped TensorProduct DirectSum

namespace HodgeAtoms

private theorem restrictionAmbientHom :
    ∀ (H1 H2 : Type) [AddCommGroup H1] [AddCommGroup H2] [Module ℚ H1] [Module ℚ H2]
        [FiniteDimensional ℚ H1] [FiniteDimensional ℚ H2]
        (D1 : RationalHodgeStructure H1) (D2 : RationalHodgeStructure H2)
        (i : H1 →ₗ[ℚ] H2),
        Function.Injective i →
        (∀ pq : ℤ × ℤ, (D1.piece pq).map (i.baseChange ℂ) ≤ D2.piece pq) →
        let n1 := Module.finrank ℚ H1
        let n2 := Module.finrank ℚ H2
        let b1 := Module.finBasis ℚ H1
        let b2 := Module.finBasis ℚ H2
        let G2 := Subobject.underlying.obj (Offline.hodgeGroup H2 D2).1
        let GL1 := TauCeti.GeneralLinear.groupScheme ℚ n1
        ∃ ψ : G2 ⟶ GL1,
          ∀ (A : Type) [CommRing A] [Algebra ℚ A]
            (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
              (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj G2),
            let g2 :=
              (Algebra.TensorProduct.basis A b2).toGL.symm
                ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := A))
                  (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                    (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
            let g1 :=
              (Algebra.TensorProduct.basis A b1).toGL.symm
                ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A))
                  (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ))
            (LinearMap.range (i.baseChange A)).map g2.toLinearMap =
                LinearMap.range (i.baseChange A) ∧
              g2.toLinearMap.comp (i.baseChange A) =
                (i.baseChange A).comp g1.toLinearMap := by
  classical
  intro H1 H2 _ _ _ _ _ _ D1 D2 i hinj hpiece n1 n2 b1 b2 G2 GL1
  let W : Submodule ℚ H2 := LinearMap.range i
  let H : _root_.CommHopfAlgCat.{0} ℚ := TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n2
  let _ : TauCeti.Comodule ℚ H (Fin n2 → ℚ) :=
    TauCeti.GeneralLinear.standardComodule ℚ n2
  let Wcoord : Submodule ℚ (Fin n2 → ℚ) := W.map b2.equivFun.toLinearMap
  let J : TauCeti.HopfIdeal ℚ H := Wcoord.stabilizerHopfIdeal H
  let stab : TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ n2) :=
    TauCeti.ClosedSubgroupScheme.mk (TauCeti.GeneralLinear.hopfIdealInclusion ℚ n2 J)
  have hstab : (Offline.hodgeGroup H2 D2).1 ≤ stab.1 :=
    sub_hodge_group_incl_stabilizes H1 H2 D1 D2 i hinj hpiece
  let K : _root_.CommHopfAlgCat.{0} ℚ := CommHopfAlgCat.quotient H J
  let q : H ⟶ K := CommHopfAlgCat.mkQuotient H J
  let eStab : Subobject.underlying.obj stab.1 ≅ TauCeti.CommHopfAlgCat.quotientSpec H J :=
    TauCeti.ClosedSubgroupScheme.mkIso (TauCeti.GeneralLinear.hopfIdealInclusion ℚ n2 J)
  let ι : G2 ⟶ TauCeti.CommHopfAlgCat.quotientSpec H J :=
    Subobject.ofLE (Offline.hodgeGroup H2 D2).1 stab.1 hstab ≫ eStab.hom
  have hι : ι ≫ TauCeti.GeneralLinear.hopfIdealInclusion ℚ n2 J =
      (Offline.hodgeGroup H2 D2).1.arrow := by
    calc
      ι ≫ TauCeti.GeneralLinear.hopfIdealInclusion ℚ n2 J
          = Subobject.ofLE (Offline.hodgeGroup H2 D2).1 stab.1 hstab ≫
              (eStab.hom ≫ TauCeti.GeneralLinear.hopfIdealInclusion ℚ n2 J) := by
            rw [Category.assoc]
      _ = Subobject.ofLE (Offline.hodgeGroup H2 D2).1 stab.1 hstab ≫ stab.1.arrow := by
            congr 1
            rw [← TauCeti.ClosedSubgroupScheme.mkIso_inv_comp_arrow
              (TauCeti.GeneralLinear.hopfIdealInclusion ℚ n2 J), Iso.hom_inv_id_assoc]
      _ = (Offline.hodgeGroup H2 D2).1.arrow := Subobject.ofLE_arrow hstab
  -- Corestrict the standard comodule to the quotient Hopf algebra `K = H / J`.
  let _ : TauCeti.Comodule ℚ K (Fin n2 → ℚ) :=
    TauCeti.Comodule.Corestrict q.hom.toCoalgHom
  have hWcoact : ∀ ⦃v : Fin n2 → ℚ⦄, v ∈ Wcoord →
      TauCeti.Comodule.coact (R := ℚ) (C := K) (M := Fin n2 → ℚ) v ∈
        LinearMap.range (TensorProduct.map Wcoord.subtype (LinearMap.id : K →ₗ[ℚ] K)) := by
    intro v hv
    rw [Wcoord.coact_mem_range_iff_forall_matrixCoefficient_eq_zero]
    intro φ
    have hcontract (t : (Fin n2 → ℚ) ⊗[ℚ] H) :
        TensorProduct.lid ℚ K
            (TensorProduct.map (φ ∘ₗ Wcoord.mkQ) LinearMap.id
              (TensorProduct.map LinearMap.id q.hom.toCoalgHom.toLinearMap t)) =
          q.hom (TensorProduct.lid ℚ H
            (TensorProduct.map (φ ∘ₗ Wcoord.mkQ) LinearMap.id t)) := by
      induction t with
      | tmul m c =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, map_smul]
          rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    have hmc :
        TauCeti.Comodule.matrixCoefficient (R := ℚ) (C := K) (φ ∘ₗ Wcoord.mkQ) v =
          q.hom (TauCeti.Comodule.matrixCoefficient (R := ℚ) (C := H) (φ ∘ₗ Wcoord.mkQ) v) := by
      rw [TauCeti.Comodule.matrixCoefficient_def, TauCeti.Comodule.matrixCoefficient_def,
        TauCeti.Comodule.corestrict_coact_apply]
      exact hcontract _
    rw [hmc, CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Submodule.matrixCoefficient_mem_stabilizerHopfIdeal (H := H) Wcoord φ hv
  let N : TauCeti.Subcomodule ℚ K (Fin n2 → ℚ) :=
    TauCeti.Subcomodule.ofSubmodule Wcoord hWcoact
  -- Identify `H1` linearly with `N` via `b2.equivFun ∘ i`.
  let e1Lin : H1 →ₗ[ℚ] N :=
    { toFun := fun x => ⟨b2.equivFun (i x), Submodule.mem_map.mpr ⟨i x, ⟨x, rfl⟩, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun r x => Subtype.ext (by simp) }
  have he1Bij : Function.Bijective e1Lin := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hval : b2.equivFun (i x) = b2.equivFun (i y) := congrArg Subtype.val hxy
      exact hinj (b2.equivFun.injective hval)
    · rintro ⟨v, hv⟩
      obtain ⟨y, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_map.mp hv
      exact ⟨x, rfl⟩
  let e1 : H1 ≃ₗ[ℚ] N := LinearEquiv.ofBijective e1Lin he1Bij
  let bN : Module.Basis (Fin n1) ℚ N := b1.map e1
  let ρ : TauCeti.CommHopfAlgCat.quotientSpec H J ⟶ GL1 :=
    TauCeti.Comodule.coordinateGroupSchemeHom (H := K) bN
  refine ⟨ι ≫ ρ, ?_⟩
  intro A _ _ p
  let F := Grp.forget (Over (Spec (CommRingCat.of ℚ)))
  let pStab : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (TauCeti.CommHopfAlgCat.quotientSpec H J).X :=
    p ≫ F.map ι
  let _ : Group ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (TauCeti.CommHopfAlgCat.quotientSpec H J).X) := CategoryTheory.Hom.group
  let eK : WithConv (K →ₐ[ℚ] A) ≃*
      ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (TauCeti.CommHopfAlgCat.quotientSpec H J).X) :=
    TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation K A
      (rfl : TauCeti.CommHopfAlgCat.quotientSpec H J =
        (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).obj (Opposite.op K))
  let u : WithConv (K →ₐ[ℚ] A) := eK.symm pStab
  have hu : eK u = pStab := eK.apply_symm_apply pStab
  let gH : WithConv (H →ₐ[ℚ] A) :=
    (CommHopfAlgCat.Hom.mapPointsFunctor q).app (CommAlgCat.of ℚ A) u
  have hgH_ofConv : gH.ofConv = u.ofConv.comp q.hom.toAlgHom := by
    dsimp only [gH]
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, WithConv.ofConv_toConv]
  have hp2_eq :
      p ≫ F.map (Subobject.arrow (Offline.hodgeGroup H2 D2).1) =
        TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℚ) n2 A gH := by
    have hdom := TauCeti.CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain
      (R := ℚ) (H := H) (K := K) A
      (G := TauCeti.GeneralLinear.groupScheme ℚ n2)
      (H' := TauCeti.CommHopfAlgCat.quotientSpec H J)
      (TauCeti.GeneralLinear.groupScheme_def ℚ n2) rfl
      (TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℚ) n2 A)
      eK
      (TauCeti.GeneralLinear.groupSchemePointMulEquiv_apply_left (R := ℚ) n2 A)
      (fun f => TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_apply_left K A rfl rfl f)
      q u
    have hinc :
        (eqToHom (rfl : TauCeti.CommHopfAlgCat.quotientSpec H J =
            (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).obj (Opposite.op K)) ≫
          (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).map q.op ≫
          eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n2).symm) =
        TauCeti.GeneralLinear.hopfIdealInclusion ℚ n2 J := by
      rw [eqToHom_refl, Category.id_comp, TauCeti.GeneralLinear.hopfIdealInclusion_def,
        TauCeti.CommHopfAlgCat.quotientSpecι_def]
    rw [hinc, hu] at hdom
    rw [← hι, F.map_comp, ← Category.assoc]
    exact hdom
  let M2 : Matrix.GeneralLinearGroup (Fin n2) A :=
    TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := A)
      (p ≫ F.map (Subobject.arrow (Offline.hodgeGroup H2 D2).1))
  have hM2 : M2 = TauCeti.GeneralLinear.pointToGeneralLinear n2 gH := by
    calc
      M2 = TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := A)
            (TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℚ) n2 A gH) :=
          congrArg (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := A)) hp2_eq
      _ = TauCeti.GeneralLinear.pointToGeneralLinear n2 gH := by
          rw [TauCeti.GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv,
            TauCeti.GeneralLinear.pointsMulEquiv_apply]
  let g2 : (A ⊗[ℚ] H2) ≃ₗ[A] (A ⊗[ℚ] H2) := (Algebra.TensorProduct.basis A b2).toGL.symm M2
  let M1 : Matrix.GeneralLinearGroup (Fin n1) A :=
    TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A)
      (p ≫ F.map (ι ≫ ρ))
  let g1 : (A ⊗[ℚ] H1) ≃ₗ[A] (A ⊗[ℚ] H1) := (Algebra.TensorProduct.basis A b1).toGL.symm M1
  let coordHom : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n1 ⟶ K :=
    CommHopfAlgCat.ofHom (TauCeti.Comodule.coordinateBialgHom (H := K) bN)
  have hp1_eq :
      p ≫ F.map (ι ≫ ρ) =
        TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℚ) n1 A
          ((CommHopfAlgCat.Hom.mapPointsFunctor coordHom).app (CommAlgCat.of ℚ A) u) := by
    have hdom := TauCeti.CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain
      (R := ℚ) (H := TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n1) (K := K) A
      (G := GL1)
      (H' := TauCeti.CommHopfAlgCat.quotientSpec H J)
      (TauCeti.GeneralLinear.groupScheme_def ℚ n1) rfl
      (TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℚ) n1 A)
      eK
      (TauCeti.GeneralLinear.groupSchemePointMulEquiv_apply_left (R := ℚ) n1 A)
      (fun f => TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_apply_left K A rfl rfl f)
      coordHom u
    have hρ :
        (eqToHom (rfl : TauCeti.CommHopfAlgCat.quotientSpec H J =
            (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).obj (Opposite.op K)) ≫
          (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).map coordHom.op ≫
          eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1).symm) = ρ := by
      dsimp only [ρ, coordHom]
      rw [eqToHom_refl, Category.id_comp, TauCeti.Comodule.coordinateGroupSchemeHom_def]
    rw [hρ, hu] at hdom
    rw [F.map_comp, ← Category.assoc]
    exact hdom
  have hM1 : (M1 : Matrix (Fin n1) (Fin n1) A) =
      (TauCeti.Comodule.coefficientMatrix (C := K) bN).map u.ofConv := by
    have h1 : M1 = TauCeti.GeneralLinear.pointsMulEquiv n1
        (WithConv.toConv (u.ofConv.comp
          (TauCeti.Comodule.coordinateBialgHom (H := K) bN).toAlgHom)) := by
      calc
        M1 = TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A)
              (TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℚ) n1 A
                ((CommHopfAlgCat.Hom.mapPointsFunctor coordHom).app (CommAlgCat.of ℚ A) u)) :=
            congrArg (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A)) hp1_eq
        _ = TauCeti.GeneralLinear.pointsMulEquiv n1
              ((CommHopfAlgCat.Hom.mapPointsFunctor coordHom).app (CommAlgCat.of ℚ A) u) :=
            TauCeti.GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv _ _ _
        _ = _ := by
            rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
            rfl
    rw [h1]
    exact AlgHom.pointsMulEquiv_comp_coordinateBialgHom u.ofConv bN
  -- Intertwining equations between `endOfPoint gH`, `M2.toLin`, and `g2`.
  have hpi :
      (TensorProduct.piScalarRight ℚ A A (Fin n2)).toLinearMap.comp
          (TauCeti.Comodule.endOfPoint (Fin n2 → ℚ) gH.ofConv) =
        (Matrix.GeneralLinearGroup.toLin M2 :
            (Fin n2 → A) →ₗ[A] (Fin n2 → A)).comp
          (TensorProduct.piScalarRight ℚ A A (Fin n2)).toLinearMap := by
    rw [hM2]
    exact TauCeti.GeneralLinear.piScalarRight_comp_endOfPoint (R := ℚ) (n := n2) (A := A) gH
  have hbas2 :
      (Algebra.TensorProduct.basis A b2).equivFun.toLinearMap.comp g2.toLinearMap =
        (Matrix.GeneralLinearGroup.toLin M2 :
            (Fin n2 → A) →ₗ[A] (Fin n2 → A)).comp
          (Algebra.TensorProduct.basis A b2).equivFun.toLinearMap := by
    apply LinearMap.ext
    intro y
    let B := Algebra.TensorProduct.basis A b2
    change B.equivFun (B.toGL.symm M2 y) = (M2 : Matrix _ _ A).mulVec (B.equivFun y)
    simpa only [← Module.Basis.coe_toGL, B.toGL.apply_symm_apply,
      Module.Basis.equivFun_apply, LinearEquiv.coe_toLinearMap] using
      (LinearMap.toMatrix_mulVec_repr B B (B.toGL.symm M2).toLinearMap y).symm
  have hWrange : W.baseChange A = LinearMap.range (i.baseChange A) := by
    rw [Submodule.baseChange_eq_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z ⟨y, ⟨x, rfl⟩, rfl⟩
      exact ⟨(1 : A) ⊗ₜ[ℚ] x, by simp⟩
    · rintro z ⟨t, rfl⟩
      induction t with
      | tmul a x =>
          have h1 : (1 : A) ⊗ₜ[ℚ] i x ∈ Submodule.span A
              (TensorProduct.mk ℚ A H2 1 '' (W : Set H2)) :=
            Submodule.subset_span ⟨i x, ⟨x, rfl⟩, rfl⟩
          have h2 := Submodule.smul_mem _ a h1
          simpa [TensorProduct.smul_tmul'] using h2
      | add x y hx hy =>
          rw [map_add]
          exact add_mem hx hy
  constructor
  · -- Part 1: `(LinearMap.range (i.baseChange A)).map g2.toLinearMap = LinearMap.range (i.baseChange A)`
    rw [← hWrange]
    have hJker : J.toIdeal ≤ RingHom.ker gH.ofConv := by
      intro x hx
      rw [RingHom.mem_ker, hgH_ofConv, AlgHom.comp_apply]
      change u.ofConv (q.hom x) = 0
      rw [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk,
        (Ideal.Quotient.eq_zero_iff_mem).mpr hx, map_zero]
    have hpresCoord :
        (Wcoord.baseChange A).map (TauCeti.Comodule.endOfPoint (Fin n2 → ℚ) gH.ofConv) =
          Wcoord.baseChange A :=
      (Submodule.stabilizerHopfIdeal_le_ker_iff Wcoord gH).mp hJker
    have htransport :
        (Wcoord.baseChange A).map
            (TensorProduct.piScalarRight ℚ A A (Fin n2)).toLinearMap =
          (W.baseChange A).map
            (Algebra.TensorProduct.basis A b2).equivFun.toLinearMap := by
      rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span,
        Submodule.map_span]
      congr 1
      ext v
      constructor
      · rintro ⟨z, ⟨w', ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(1 : A) ⊗ₜ[ℚ] w, ⟨w, hw, rfl⟩, Offline.basisToPiScalarPure b2 (1 : A) w⟩
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨(1 : A) ⊗ₜ[ℚ] b2.equivFun w, ⟨b2.equivFun w, ⟨w, hw, rfl⟩, rfl⟩,
          (Offline.basisToPiScalarPure b2 (1 : A) w).symm⟩
    have hpresPi := (Offline.mapEqOfIntertwine (Wcoord.baseChange A)
      (TensorProduct.piScalarRight ℚ A A (Fin n2)).toLinearMap
      (TauCeti.Comodule.endOfPoint (Fin n2 → ℚ) gH.ofConv)
      (Matrix.GeneralLinearGroup.toLin M2 : (Fin n2 → A) →ₗ[A] (Fin n2 → A))
      (TensorProduct.piScalarRight ℚ A A (Fin n2)).injective hpi).mp hpresCoord
    rw [htransport] at hpresPi
    exact (Offline.mapEqOfIntertwine (W.baseChange A)
      (Algebra.TensorProduct.basis A b2).equivFun.toLinearMap
      g2.toLinearMap
      (Matrix.GeneralLinearGroup.toLin M2 : (Fin n2 → A) →ₗ[A] (Fin n2 → A))
      (Algebra.TensorProduct.basis A b2).equivFun.injective hbas2).mpr hpresPi
  · -- Part 2: `g2.toLinearMap.comp (i.baseChange A) = (i.baseChange A).comp g1.toLinearMap`
    apply (Algebra.TensorProduct.basis A b1).ext
    intro j
    apply (Algebra.TensorProduct.basis A b2).equivFun.injective
    simp only [LinearMap.comp_apply, Algebra.TensorProduct.basis_apply,
      LinearMap.baseChange_tmul]
    -- Compute LHS via `hbas2`, `hpi`, `endOfPoint_corestrict`, `baseChange_comp_endOfPoint`.
    have hlhs1 :
        (Algebra.TensorProduct.basis A b2).equivFun (g2 ((1 : A) ⊗ₜ[ℚ] i (b1 j))) =
          TensorProduct.piScalarRight ℚ A A (Fin n2)
            (TauCeti.Comodule.endOfPoint (H := H) (Fin n2 → ℚ) gH.ofConv
              ((1 : A) ⊗ₜ[ℚ] b2.equivFun (i (b1 j)))) := by
      have h1 := LinearMap.congr_fun hbas2 ((1 : A) ⊗ₜ[ℚ] i (b1 j))
      have h2 := LinearMap.congr_fun hpi ((1 : A) ⊗ₜ[ℚ] b2.equivFun (i (b1 j)))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
      rw [h1, Offline.basisToPiScalarPure b2 (1 : A) (i (b1 j)), ← h2]
    have hlhs2 :
        TauCeti.Comodule.endOfPoint (H := H) (Fin n2 → ℚ) gH.ofConv
            ((1 : A) ⊗ₜ[ℚ] b2.equivFun (i (b1 j))) =
          ∑ k : Fin n1, (M1 k j) ⊗ₜ[ℚ] b2.equivFun (i (b1 k)) := by
      have hcore :
          TauCeti.Comodule.endOfPoint (H := H) (Fin n2 → ℚ) gH.ofConv =
            TauCeti.Comodule.endOfPoint (H := K) (Fin n2 → ℚ) u.ofConv := by
        rw [hgH_ofConv]
        exact (TauCeti.Comodule.endOfPoint_corestrict (V := Fin n2 → ℚ) q.hom u.ofConv).symm
      rw [hcore]
      have hsub := LinearMap.congr_fun
        (TauCeti.Comodule.baseChange_comp_endOfPoint (A := A) N.subtype u.ofConv)
        ((1 : A) ⊗ₜ[ℚ] bN j)
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
        TauCeti.Subcomodule.subtype_toLinearMap, SMulMemClass.subtype_apply] at hsub
      have hbNj : (bN j : Fin n2 → ℚ) = b2.equivFun (i (b1 j)) := rfl
      rw [← hbNj, ← hsub]
      have hendN :
          TauCeti.Comodule.endOfPoint (H := K) N u.ofConv ((1 : A) ⊗ₜ[ℚ] bN j) =
            ∑ k : Fin n1,
              u.ofConv (TauCeti.Comodule.coefficientMatrix (C := K) bN k j) ⊗ₜ[ℚ] bN k := by
        rw [TauCeti.Comodule.endOfPoint_tmul, one_smul,
          TauCeti.Comodule.coact_basis_eq_sum_coefficientMatrix (C := K) bN j,
          map_sum (LinearMap.lTensor (↥N) u.ofConv.toLinearMap),
          ← LinearEquiv.coe_toLinearMap, map_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
          LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
      rw [hendN, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [LinearMap.baseChange_tmul, SMulMemClass.subtype_apply]
      have hentry : u.ofConv (TauCeti.Comodule.coefficientMatrix (C := K) bN k j) = M1 k j := by
        have := congrFun (congrFun hM1 k) j
        simpa only [Matrix.map_apply] using this.symm
      rw [hentry]
      rfl
    have hlhs :
        (Algebra.TensorProduct.basis A b2).equivFun (g2 ((1 : A) ⊗ₜ[ℚ] i (b1 j))) =
          ∑ k : Fin n1, (M1 k j) •
            (Algebra.TensorProduct.basis A b2).equivFun ((1 : A) ⊗ₜ[ℚ] i (b1 k)) := by
      rw [hlhs1, hlhs2, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Offline.basisToPiScalarPure b2 (M1 k j) (i (b1 k))]
      have hsmul : (M1 k j) ⊗ₜ[ℚ] i (b1 k) = (M1 k j) • ((1 : A) ⊗ₜ[ℚ] i (b1 k)) := by
        simp [TensorProduct.smul_tmul']
      rw [hsmul, map_smul]
    -- Compute RHS using the matrix of `g1` in basis `Algebra.TensorProduct.basis A b1`.
    have hg1_apply :
        g1 ((1 : A) ⊗ₜ[ℚ] b1 j) =
          ∑ k : Fin n1, (M1 k j) • ((1 : A) ⊗ₜ[ℚ] b1 k) := by
      let B1 := Algebra.TensorProduct.basis A b1
      have hrepr : B1.repr (g1 (B1 j)) = Finsupp.equivFunOnFinite.symm (fun k => M1 k j) := by
        ext k
        have hmat := LinearMap.toMatrix_apply B1 B1 g1.toLinearMap k j
        have hgl : LinearMap.toMatrix B1 B1 g1.toLinearMap = (M1 : Matrix (Fin n1) (Fin n1) A) := by
          rw [← Module.Basis.coe_toGL]
          exact congrArg Units.val (B1.toGL.apply_symm_apply M1)
        change (B1.repr (g1.toLinearMap (B1 j))) k = _
        rw [← hmat, hgl]
        rfl
      calc
        g1 ((1 : A) ⊗ₜ[ℚ] b1 j) = g1 (B1 j) := by simp [B1]
        _ = ∑ k : Fin n1, B1.repr (g1 (B1 j)) k • B1 k := (B1.sum_repr _).symm
        _ = ∑ k : Fin n1, (M1 k j) • ((1 : A) ⊗ₜ[ℚ] b1 k) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [hrepr]
            simp [B1]
    simp only [LinearEquiv.coe_toLinearMap]
    rw [hlhs, hg1_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_smul, LinearMap.baseChange_tmul]

private theorem restrictionFactorsThroughHodgeGroup :
    ∀ (H1 H2 : Type) [AddCommGroup H1] [AddCommGroup H2] [Module ℚ H1] [Module ℚ H2]
        [FiniteDimensional ℚ H1] [FiniteDimensional ℚ H2]
        (D1 : RationalHodgeStructure H1) (D2 : RationalHodgeStructure H2)
        (i : H1 →ₗ[ℚ] H2),
        Function.Injective i →
        (∀ pq : ℤ × ℤ, (D1.piece pq).map (i.baseChange ℂ) ≤ D2.piece pq) →
        let n1 := Module.finrank ℚ H1
        let n2 := Module.finrank ℚ H2
        let b1 := Module.finBasis ℚ H1
        let b2 := Module.finBasis ℚ H2
        let G2 := Subobject.underlying.obj (Offline.hodgeGroup H2 D2).1
        let G1 := Subobject.underlying.obj (Offline.hodgeGroup H1 D1).1
        let GL1 := TauCeti.GeneralLinear.groupScheme ℚ n1
        ∀ (ψ : G2 ⟶ GL1),
          (∀ (A : Type) [CommRing A] [Algebra ℚ A]
            (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
              (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj G2),
            let g2 :=
              (Algebra.TensorProduct.basis A b2).toGL.symm
                ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := A))
                  (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                    (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
            let g1 :=
              (Algebra.TensorProduct.basis A b1).toGL.symm
                ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A))
                  (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ))
            (LinearMap.range (i.baseChange A)).map g2.toLinearMap =
                LinearMap.range (i.baseChange A) ∧
              g2.toLinearMap.comp (i.baseChange A) =
                (i.baseChange A).comp g1.toLinearMap) →
          ∃ φ : G2 ⟶ G1,
            φ ≫ (Offline.hodgeGroup H1 D1).1.arrow = ψ ∧
            (∀ (A : Type) [CommRing A] [Algebra ℚ A]
              (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj G2),
              let g2 :=
                (Algebra.TensorProduct.basis A b2).toGL.symm
                  ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := A))
                    (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                      (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
              let g1 :=
                (Algebra.TensorProduct.basis A b1).toGL.symm
                  ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A))
                    (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φ ≫
                      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                        (Offline.hodgeGroup H1 D1).1.arrow))
              (LinearMap.range (i.baseChange A)).map g2.toLinearMap =
                  LinearMap.range (i.baseChange A) ∧
                g2.toLinearMap.comp (i.baseChange A) =
                  (i.baseChange A).comp g1.toLinearMap) := by
  intro H1 H2 inst1 inst2 mod1 mod2 fd1 fd2 D1 D2 i hinj hpiece
    n1 n2 b1 b2 G2 G1 GL1 ψ hrestriction
  have hcircle := fun z : Circle =>
    (hrestriction ℝ (Offline.hodgeGroupCirclePointLift H2 D2 z).1).2
  have hcircleImage :=
    restrictionCirclePointsLandInHodgeGroup H1 H2 D1 D2 i hinj hpiece ψ hcircle
  obtain ⟨φ, hφ⟩ :=
    factorThroughHodgeGroupFromCirclePoints H1 H2 D1 D2 ψ hcircleImage
  refine ⟨φ, hφ, ?_⟩
  intro A instA algA p
  have hψmap :
      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φ ≫
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
            (Subobject.arrow (Offline.hodgeGroup H1 D1).1) =
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ := by
    calc
      _ = (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
          (φ ≫ Subobject.arrow (Offline.hodgeGroup H1 D1).1) :=
        (Functor.map_comp (Grp.forget (Over (Spec (CommRingCat.of ℚ)))) φ
          (Subobject.arrow (Offline.hodgeGroup H1 D1).1)).symm
      _ = _ := congrArg (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map hφ
  have hmaps :
      p ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φ ≫
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
            (Subobject.arrow (Offline.hodgeGroup H1 D1).1)) =
        p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ := by
    rw [hψmap]
  intro g2 g1
  rcases hrestriction A p with ⟨hrange, hformula⟩
  rw [← hψmap] at hformula
  exact ⟨hrange, hformula⟩

open scoped MonObj in
@[blueprint "restrictionFactorIsDominant"]
private theorem restrictionFactorIsDominant :
    ∀ (H1 H2 : Type) [AddCommGroup H1] [AddCommGroup H2] [Module ℚ H1] [Module ℚ H2]
        [FiniteDimensional ℚ H1] [FiniteDimensional ℚ H2]
        (D1 : RationalHodgeStructure H1) (D2 : RationalHodgeStructure H2)
        (i : H1 →ₗ[ℚ] H2),
        Function.Injective i →
        (∀ pq : ℤ × ℤ, (D1.piece pq).map (i.baseChange ℂ) ≤ D2.piece pq) →
        let n1 := Module.finrank ℚ H1
        let n2 := Module.finrank ℚ H2
        let b1 := Module.finBasis ℚ H1
        let b2 := Module.finBasis ℚ H2
        let G2 := Subobject.underlying.obj (Offline.hodgeGroup H2 D2).1
        let G1 := Subobject.underlying.obj (Offline.hodgeGroup H1 D1).1
        let GL1 := TauCeti.GeneralLinear.groupScheme ℚ n1
        ∀ (ψ : G2 ⟶ GL1),
          (∀ z : Circle,
            let p := (Offline.hodgeGroupCirclePointLift H2 D2 z).1
            let g2 :=
              (Algebra.TensorProduct.basis ℝ b2).toGL.symm
                ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := ℝ))
                  (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                    (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
            let g1 :=
              (Algebra.TensorProduct.basis ℝ b1).toGL.symm
                ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ))
                  (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ))
            g2.toLinearMap.comp (i.baseChange ℝ) =
              (i.baseChange ℝ).comp g1.toLinearMap) →
          ∀ (φ : G2 ⟶ G1),
            φ ≫ (Offline.hodgeGroup H1 D1).1.arrow = ψ →
            AlgebraicGeometry.IsDominant φ.hom.hom.left := by
  intro H1 H2 _ _ _ _ _ _ D1 D2 i hinj hpiece n1 n2 b1 b2 G2 G1 GL1 ψ hcircle φ hfactor
  let F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)
  let A1 : _root_.CommHopfAlgCat.{0} ℚ :=
    TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n1
  let incl1 : G1 ⟶ GL1 := (Offline.hodgeGroup H1 D1).1.arrow
  let incl2 : G2 ⟶ TauCeti.GeneralLinear.groupScheme ℚ n2 :=
    (Offline.hodgeGroup H2 D2).1.arrow
  have hi1 : AlgebraicGeometry.IsClosedImmersion incl1.hom.hom.left :=
    (TauCeti.closedSubgroupMorphismProperty_iff _ incl1).mp (Offline.hodgeGroup H1 D1).2
  have hi2 : AlgebraicGeometry.IsClosedImmersion incl2.hom.hom.left :=
    (TauCeti.closedSubgroupMorphismProperty_iff _ incl2).mp (Offline.hodgeGroup H2 D2).2
  have haff1 : AlgebraicGeometry.IsAffine G1.X.left :=
    (@AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine _ _
      inferInstance incl1.hom.hom.left hi1).1
  have haff2 : AlgebraicGeometry.IsAffine G2.X.left :=
    (@AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine _ _
      inferInstance incl2.hom.hom.left hi2).1
  have hEss1 : F.essImage G1 := AlgebraicGeometry.essImage_hopfSpec.mpr haff1
  have hEss2 : F.essImage G2 := AlgebraicGeometry.essImage_hopfSpec.mpr haff2
  let K1 : _root_.CommHopfAlgCat.{0} ℚ := hEss1.witness.unop
  let K2 : _root_.CommHopfAlgCat.{0} ℚ := hEss2.witness.unop
  let e1 : F.obj (Opposite.op K1) ≅ G1 := hEss1.getIso
  let e2 : F.obj (Opposite.op K2) ≅ G2 := hEss2.getIso
  let hF := AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of ℚ)
  let q1 : A1 ⟶ K1 := (hF.preimage
    (e1.hom ≫ incl1 ≫ eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1))).unop
  let Φh : K1 ⟶ K2 := (hF.preimage (e2.hom ≫ φ ≫ e1.inv)).unop
  let Ψh : A1 ⟶ K2 := (hF.preimage
    (e2.hom ≫ ψ ≫ eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1))).unop
  have hq1map : F.map q1.op =
      e1.hom ≫ incl1 ≫ eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1) := by
    simp only [q1, Quiver.Hom.op_unop]
    exact hF.map_preimage _
  have hΦmap : F.map Φh.op = e2.hom ≫ φ ≫ e1.inv := by
    simp only [Φh, Quiver.Hom.op_unop]
    exact hF.map_preimage _
  have hΨmap : F.map Ψh.op =
      e2.hom ≫ ψ ≫ eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1) := by
    simp only [Ψh, Quiver.Hom.op_unop]
    exact hF.map_preimage _
  have hfactor' : φ ≫ incl1 = ψ := hfactor
  have hΨeq : Ψh = q1 ≫ Φh := by
    have hop : Ψh.op = (q1 ≫ Φh).op := by
      apply hF.map_injective
      calc F.map Ψh.op = e2.hom ≫ ψ ≫
            eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1) := hΨmap
        _ = e2.hom ≫ φ ≫ incl1 ≫
            eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1) := by
            rw [← hfactor']; simp only [Category.assoc]
        _ = (e2.hom ≫ φ ≫ e1.inv) ≫
            (e1.hom ≫ incl1 ≫ eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1)) := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
        _ = F.map Φh.op ≫ F.map q1.op := by rw [hΦmap, hq1map]
        _ = F.map (q1 ≫ Φh).op := by
            rw [op_comp, Functor.map_comp]
    simpa only [Quiver.Hom.unop_op] using congrArg Quiver.Hom.unop hop
  have hq1surj : Function.Surjective q1.hom := by
    apply (TauCeti.CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff
      (S := CommRingCat.of ℚ) (A := A1) (B := K1) q1).mp
    rw [hq1map]
    apply (TauCeti.closedSubgroupMorphismProperty_iff _ _).mp
    refine MorphismProperty.RespectsIso.precomp
      (TauCeti.closedSubgroupMorphismProperty (Spec (CommRingCat.of ℚ))) e1.hom _ ?_
    refine MorphismProperty.RespectsIso.postcomp
      (TauCeti.closedSubgroupMorphismProperty (Spec (CommRingCat.of ℚ)))
      (eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1)) incl1 ?_
    exact (Offline.hodgeGroup H1 D1).2
  let J : TauCeti.HopfIdeal ℚ A1 := TauCeti.HopfIdeal.ker Ψh.hom
  have hCircleKills : ∀ z : Circle, J.toIdeal ≤ RingHom.ker
      ((TauCeti.GeneralLinear.groupSchemePointMulEquiv n1 ℝ).symm
        (Offline.circleActionRealSchemePoint H1 n1 b1 D1 z)).ofConv := by
    intro z x hx
    have hxΨ : Ψh.hom.toAlgHom.toRingHom x = 0 := by
      have hJeq : J.toIdeal = RingHom.ker Ψh.hom.toAlgHom.toRingHom := by
        dsimp only [J]
        exact TauCeti.HopfIdeal.ker_toIdeal Ψh.hom
      rw [hJeq, RingHom.mem_ker] at hx
      exact hx
    let p2 := (Offline.hodgeGroupCirclePointLift H2 D2 z).1
    let p2K : (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (F.obj (Opposite.op K2)).X :=
      p2 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e2.inv
    let eK2 : WithConv (K2 →ₐ[ℚ] ℝ) ≃*
        ((Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (F.obj (Opposite.op K2)).X) :=
      TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation K2 ℝ rfl
    let u2 : WithConv (K2 →ₐ[ℚ] ℝ) := eK2.symm p2K
    have hu2 : eK2 u2 = p2K := eK2.apply_symm_apply p2K
    have hdom := TauCeti.CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain
      (R := ℚ) (H := A1) (K := K2) ℝ
      (TauCeti.GeneralLinear.groupScheme_def ℚ n1) rfl
      (TauCeti.GeneralLinear.groupSchemePointMulEquiv n1 ℝ) eK2
      (TauCeti.GeneralLinear.groupSchemePointMulEquiv_apply_left (R := ℚ) n1 ℝ)
      (fun f => TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_apply_left
        K2 ℝ rfl rfl f)
      Ψh u2
    have htrans : (eqToHom rfl ≫ F.map Ψh.op ≫
        eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1).symm) =
        e2.hom ≫ ψ := by
      rw [hΨmap]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        Category.comp_id]
    rw [htrans, hu2] at hdom
    have hcirclePt : p2K ≫ (e2.hom ≫ ψ).hom.hom =
        Offline.circleActionRealSchemePoint H1 n1 b1 D1 z := by
      have h1 := (Offline.hodgeGroupCirclePointLift H1 D1 z).2
      have hrestr : (Offline.hodgeGroupCirclePointLift H1 D1 z).1 ≫
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
            (Subobject.arrow (Offline.hodgeGroup H1 D1).1) =
          p2 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ :=
        restrictionCirclePointsLandInHodgeGroup H1 H2 D1 D2 i hinj hpiece ψ hcircle z
      have stepB : (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e2.inv ≫
          (e2.hom ≫ ψ).hom.hom =
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ := by
        have hmerge : (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e2.inv ≫
            (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (e2.hom ≫ ψ) =
            (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (e2.inv ≫ e2.hom ≫ ψ) :=
          (Functor.map_comp _ _ _).symm
        have hcancel : (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
            (e2.inv ≫ e2.hom ≫ ψ) =
            (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ := by
          rw [Iso.inv_hom_id_assoc]
        exact (congrArg (fun t => (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
          e2.inv ≫ t)
          (show (e2.hom ≫ ψ).hom.hom =
            (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (e2.hom ≫ ψ) from rfl)).trans
          (hmerge.trans hcancel)
      have stepA : p2K ≫ (e2.hom ≫ ψ).hom.hom =
          p2 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ :=
        (Category.assoc _ _ _).trans (congrArg (fun t => p2 ≫ t) stepB)
      have h1' : (Offline.hodgeGroupCirclePointLift H1 D1 z).1 ≫
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
            (Subobject.arrow (Offline.hodgeGroup H1 D1).1) =
          Offline.circleActionRealSchemePoint H1 n1 b1 D1 z := h1
      exact stepA.trans (hrestr.symm.trans h1')
    rw [hcirclePt] at hdom
    rw [RingHom.mem_ker]
    have hpt : (TauCeti.GeneralLinear.groupSchemePointMulEquiv n1 ℝ).symm
        (Offline.circleActionRealSchemePoint H1 n1 b1 D1 z) =
        (CommHopfAlgCat.Hom.mapPointsFunctor Ψh).app (CommAlgCat.of ℚ ℝ) u2 := by
      rw [hdom]
      exact MulEquiv.symm_apply_apply _ _
    rw [hpt]
    have hof : ((CommHopfAlgCat.Hom.mapPointsFunctor Ψh).app
        (CommAlgCat.of ℚ ℝ) u2).ofConv =
        u2.ofConv.comp Ψh.hom.toAlgHom := by
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, WithConv.ofConv_toConv]
    rw [hof, AlgHom.comp_apply]
    change u2.ofConv (Ψh.hom.toAlgHom.toRingHom x) = 0
    rw [hxΨ, map_zero]
  have hJle : J.toIdeal ≤ RingHom.ker q1.hom.toAlgHom.toRingHom := by
    let eK1 : WithConv (K1 →ₐ[ℚ] K1) ≃*
        ((Spec (CommRingCat.of K1)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (F.obj (Opposite.op K1)).X) :=
      TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation K1 K1 rfl
    let u1 : WithConv (K1 →ₐ[ℚ] K1) := WithConv.toConv (AlgHom.id ℚ K1)
    let pK1 := eK1 u1
    let pUniv : (Spec (CommRingCat.of K1)).asOver (Spec (CommRingCat.of ℚ)) ⟶ G1.X :=
      pK1 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e1.hom
    have hdom := TauCeti.CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain
      (R := ℚ) (H := A1) (K := K1) K1
      (TauCeti.GeneralLinear.groupScheme_def ℚ n1) rfl
      (TauCeti.GeneralLinear.groupSchemePointMulEquiv n1 K1) eK1
      (TauCeti.GeneralLinear.groupSchemePointMulEquiv_apply_left (R := ℚ) n1 K1)
      (fun f => TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_apply_left
        K1 K1 rfl rfl f)
      q1 u1
    have htrans : (eqToHom rfl ≫ F.map q1.op ≫
        eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n1).symm) =
        e1.hom ≫ incl1 := by
      rw [hq1map]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        Category.comp_id]
    rw [htrans] at hdom
    have hptEq : pUniv ≫ incl1.hom.hom =
        TauCeti.GeneralLinear.groupSchemePointMulEquiv (Module.finrank ℚ H1) K1
          ((CommHopfAlgCat.Hom.mapPointsFunctor q1).app (CommAlgCat.of ℚ K1) u1) := by
      have h2 : (e1.hom ≫ incl1).hom.hom =
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e1.hom ≫ incl1.hom.hom := by
        rw [show (e1.hom ≫ incl1).hom.hom =
            (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (e1.hom ≫ incl1) from rfl,
          Functor.map_comp]
        rfl
      calc pUniv ≫ incl1.hom.hom
          = eK1 u1 ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e1.hom ≫
              incl1.hom.hom) := Category.assoc _ _ _
        _ = eK1 u1 ≫ (e1.hom ≫ incl1).hom.hom := by
          rw [h2]
          rfl
        _ = TauCeti.GeneralLinear.groupSchemePointMulEquiv (Module.finrank ℚ H1) K1
            ((CommHopfAlgCat.Hom.mapPointsFunctor q1).app (CommAlgCat.of ℚ K1) u1) :=
          hdom
    have hkills := hodgeGroupKillsHopfIdeal H1 D1 J hCircleKills K1 pUniv
    rw [hptEq] at hkills
    have hmp : (TauCeti.GeneralLinear.groupSchemePointMulEquiv (Module.finrank ℚ H1) K1).symm
        ((TauCeti.GeneralLinear.groupSchemePointMulEquiv (Module.finrank ℚ H1) K1)
          ((CommHopfAlgCat.Hom.mapPointsFunctor q1).app (CommAlgCat.of ℚ K1) u1)) =
        ((CommHopfAlgCat.Hom.mapPointsFunctor q1).app (CommAlgCat.of ℚ K1) u1) :=
      MulEquiv.symm_apply_apply _ _
    have hkills' : J.toIdeal ≤ RingHom.ker
        (((CommHopfAlgCat.Hom.mapPointsFunctor q1).app
          (CommAlgCat.of ℚ K1) u1).ofConv.toRingHom) := hmp ▸ hkills
    have hof : ((CommHopfAlgCat.Hom.mapPointsFunctor q1).app
        (CommAlgCat.of ℚ K1) u1).ofConv = q1.hom.toAlgHom := by
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, WithConv.ofConv_toConv]
      simp [u1]
    rwa [hof] at hkills'
  have hΦinj : Function.Injective Φh.hom.toAlgHom.toRingHom := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply le_antisymm _ bot_le
    intro y hy
    rw [RingHom.mem_ker] at hy
    obtain ⟨x, hx⟩ := hq1surj y
    have hxΨ : x ∈ J.toIdeal := by
      have hJeq : J.toIdeal = RingHom.ker Ψh.hom.toAlgHom.toRingHom := by
        dsimp only [J]
        exact TauCeti.HopfIdeal.ker_toIdeal Ψh.hom
      rw [hJeq, RingHom.mem_ker]
      have hcomp : Ψh.hom.toAlgHom.toRingHom x = Φh.hom.toAlgHom.toRingHom y := by
        rw [hΨeq, ← hx]
        rfl
      rw [hcomp]
      exact hy
    have hqx : q1.hom.toAlgHom.toRingHom x = 0 := hJle hxΨ
    rw [Ideal.mem_bot, ← hx]
    exact hqx
  have hdomSpec : AlgebraicGeometry.IsDominant
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom Φh.hom.toAlgHom.toRingHom)) := by
    letI : Algebra K1 K2 := Φh.hom.toAlgHom.toRingHom.toAlgebra
    have halg : algebraMap K1 K2 = Φh.hom.toAlgHom.toRingHom :=
      RingHom.algebraMap_toAlgebra _
    have hker : RingHom.ker (algebraMap K1 K2) ≤ nilradical K1 := by
      rw [halg, Iff.mp (RingHom.injective_iff_ker_eq_bot _) hΦinj]
      exact bot_le
    have h := (Stacks.AlgebraicGeometry.isDominant_specMap_iff_ker_le_nilradical
      (A := K1) (B := K2)).mpr hker
    rw [halg] at h
    exact h
  have hφeq : φ = e2.inv ≫ F.map Φh.op ≫ e1.hom := by
    calc φ = e2.inv ≫ (e2.hom ≫ φ ≫ e1.inv) ≫ e1.hom := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
            Category.comp_id]
      _ = e2.inv ≫ F.map Φh.op ≫ e1.hom := by rw [hΦmap]
  rw [show φ.hom.hom.left =
      (e2.inv ≫ F.map Φh.op ≫ e1.hom).hom.hom.left from congrArg (fun f => f.hom.hom.left) hφeq]
  change AlgebraicGeometry.IsDominant
    (e2.inv.hom.hom.left ≫ (F.map Φh.op).hom.hom.left ≫ e1.hom.hom.hom.left)
  rw [TauCeti.hopfSpec_map_hom_hom_left]
  haveI : CategoryTheory.IsIso e2.inv.hom.hom.left := by
    change CategoryTheory.IsIso
      ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
        Over.forget (Spec (CommRingCat.of ℚ))).map e2.inv)
    infer_instance
  haveI : CategoryTheory.IsIso e1.hom.hom.hom.left := by
    change CategoryTheory.IsIso
      ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
        Over.forget (Spec (CommRingCat.of ℚ))).map e1.hom)
    infer_instance
  have hda : AlgebraicGeometry.IsDominant e2.inv.hom.hom.left := inferInstance
  have hdb : AlgebraicGeometry.IsDominant e1.hom.hom.hom.left := inferInstance
  have hbD : DenseRange e1.hom.hom.hom.left := hdb.denseRange
  have haD : DenseRange e2.inv.hom.hom.left := hda.denseRange
  have hSpecD : DenseRange (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom Φh.hom.toAlgHom.toRingHom)) := hdomSpec.denseRange
  refine ⟨?_⟩
  simp only [AlgebraicGeometry.Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_def]
  exact hbD.comp (hSpecD.comp haD
    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom Φh.hom.toAlgHom.toRingHom)).continuous)
    e1.hom.hom.hom.left.continuous

@[blueprint "dominantHodgeGroupMapSurjective"]
private theorem dominantHodgeGroupMapSurjective :
    ∀ (n1 n2 : ℕ)
        (G1 : TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ n1))
        (G2 : TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ n2)),
        ∀ (φ : Subobject.underlying.obj G2.1 ⟶ Subobject.underlying.obj G1.1),
          AlgebraicGeometry.IsDominant φ.hom.hom.left →
            AlgebraicGeometry.Surjective φ.hom.hom.left := by
  intro n1 n2 G1 G2 φ hφ
  haveI hlt1 : AlgebraicGeometry.LocallyOfFiniteType
      (Subobject.underlying.obj G1.1).X.hom := by
    have hstruct : G1.1.arrow.hom.hom.left ≫
        (TauCeti.GeneralLinear.groupScheme ℚ n1).X.hom =
        (Subobject.underlying.obj G1.1).X.hom := Over.w G1.1.arrow.hom.hom
    rw [← hstruct]
    exact MorphismProperty.comp_mem _ _ _
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType G1.1.arrow.hom.hom.left)
      (TauCeti.GeneralLinear.locallyOfFiniteType_groupScheme ℚ n1)
  have haff1 : AlgebraicGeometry.IsAffine (Subobject.underlying.obj G1.1).X.left :=
    (@AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine _ _
      (TauCeti.GeneralLinear.isAffine_groupScheme ℚ n1) G1.1.arrow.hom.hom.left
      (TauCeti.ClosedSubgroupScheme.isClosedImmersion_arrow G1)).1
  haveI hc1 : CompactSpace (Subobject.underlying.obj G1.1).X.left := by
    haveI := haff1
    exact AlgebraicGeometry.Scheme.compactSpace_of_isAffine _
  haveI hlt2 : AlgebraicGeometry.LocallyOfFiniteType
      (Subobject.underlying.obj G2.1).X.hom := by
    have hstruct : G2.1.arrow.hom.hom.left ≫
        (TauCeti.GeneralLinear.groupScheme ℚ n2).X.hom =
        (Subobject.underlying.obj G2.1).X.hom := Over.w G2.1.arrow.hom.hom
    rw [← hstruct]
    exact MorphismProperty.comp_mem _ _ _
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType G2.1.arrow.hom.hom.left)
      (TauCeti.GeneralLinear.locallyOfFiniteType_groupScheme ℚ n2)
  have haff2 : AlgebraicGeometry.IsAffine (Subobject.underlying.obj G2.1).X.left :=
    (@AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine _ _
      (TauCeti.GeneralLinear.isAffine_groupScheme ℚ n2) G2.1.arrow.hom.hom.left
      (TauCeti.ClosedSubgroupScheme.isClosedImmersion_arrow G2)).1
  haveI hc2 : CompactSpace (Subobject.underlying.obj G2.1).X.left := by
    haveI := haff2
    exact AlgebraicGeometry.Scheme.compactSpace_of_isAffine _
  exact groupSchemeHom_surjective_of_isDominant φ hφ

private theorem restrictionFactorIsSurjective :
    ∀ (H1 H2 : Type) [AddCommGroup H1] [AddCommGroup H2] [Module ℚ H1] [Module ℚ H2]
        [FiniteDimensional ℚ H1] [FiniteDimensional ℚ H2]
        (D1 : RationalHodgeStructure H1) (D2 : RationalHodgeStructure H2)
        (i : H1 →ₗ[ℚ] H2),
        Function.Injective i →
        (∀ pq : ℤ × ℤ, (D1.piece pq).map (i.baseChange ℂ) ≤ D2.piece pq) →
        let n1 := Module.finrank ℚ H1
        let n2 := Module.finrank ℚ H2
        let b1 := Module.finBasis ℚ H1
        let b2 := Module.finBasis ℚ H2
        let G2 := Subobject.underlying.obj (Offline.hodgeGroup H2 D2).1
        let G1 := Subobject.underlying.obj (Offline.hodgeGroup H1 D1).1
        let GL1 := TauCeti.GeneralLinear.groupScheme ℚ n1
        ∀ (ψ : G2 ⟶ GL1),
          (∀ z : Circle,
            let p := (Offline.hodgeGroupCirclePointLift H2 D2 z).1
            let g2 :=
              (Algebra.TensorProduct.basis ℝ b2).toGL.symm
                ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := ℝ))
                  (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                    (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
            let g1 :=
              (Algebra.TensorProduct.basis ℝ b1).toGL.symm
                ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ))
                  (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ))
            g2.toLinearMap.comp (i.baseChange ℝ) =
              (i.baseChange ℝ).comp g1.toLinearMap) →
          ∀ (φ : G2 ⟶ G1),
            φ ≫ (Offline.hodgeGroup H1 D1).1.arrow = ψ →
              AlgebraicGeometry.Surjective φ.hom.hom.left := by
  intro H1 H2 _ _ _ _ _ _ D1 D2 i hi hpieces n1 n2 b1 b2 G2 G1 GL1 ψ hcircle φ hfactor
  have hdom : AlgebraicGeometry.IsDominant φ.hom.hom.left :=
    restrictionFactorIsDominant H1 H2 D1 D2 i hi hpieces ψ hcircle φ hfactor
  exact dominantHodgeGroupMapSurjective n1 n2 (Offline.hodgeGroup H1 D1) (Offline.hodgeGroup H2 D2) φ hdom

/-- Restriction-map existence step of `sub_hodge_group_surjection_incl`: restriction along
`i` induces a surjective `Hod H₂ → Hod H₁` with the pointwise restriction formula. -/
@[blueprint "sub_hodge_group_incl_restriction_exists"]
theorem sub_hodge_group_incl_restriction_exists :
    ∀ (H1 H2 : Type) [AddCommGroup H1] [AddCommGroup H2] [Module ℚ H1] [Module ℚ H2]
        [FiniteDimensional ℚ H1] [FiniteDimensional ℚ H2]
        (D1 : RationalHodgeStructure H1) (D2 : RationalHodgeStructure H2)
        (i : H1 →ₗ[ℚ] H2),
        Function.Injective i →
        (∀ pq : ℤ × ℤ, (D1.piece pq).map (i.baseChange ℂ) ≤ D2.piece pq) →
        let n1 := Module.finrank ℚ H1
        let n2 := Module.finrank ℚ H2
        let b1 := Module.finBasis ℚ H1
        let b2 := Module.finBasis ℚ H2
        let W := LinearMap.range i
        letI : TauCeti.Comodule ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n2)
            (Fin n2 → ℚ) :=
          TauCeti.GeneralLinear.standardComodule ℚ n2
        let stab : TauCeti.ClosedSubgroupScheme
            (TauCeti.GeneralLinear.groupScheme ℚ n2) :=
          TauCeti.ClosedSubgroupScheme.mk
            (TauCeti.GeneralLinear.hopfIdealInclusion ℚ n2
              ((W.map b2.equivFun.toLinearMap).stabilizerHopfIdeal
                (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n2)))
        let G2 := Subobject.underlying.obj (Offline.hodgeGroup H2 D2).1
        let G1 := Subobject.underlying.obj (Offline.hodgeGroup H1 D1).1
        ∃ φ : G2 ⟶ G1,
            AlgebraicGeometry.Surjective φ.hom.hom.left ∧
            (∀ (A : Type) [CommRing A] [Algebra ℚ A]
                (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
                  (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj G2),
                let g2 :=
                  (Algebra.TensorProduct.basis A b2).toGL.symm
                    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := A))
                      (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                        (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
                let g1 :=
                  (Algebra.TensorProduct.basis A b1).toGL.symm
                    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A))
                      (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φ ≫
                        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                          (Subobject.arrow (Offline.hodgeGroup H1 D1).1)))
        (LinearMap.range (i.baseChange A)).map g2.toLinearMap =
                    LinearMap.range (i.baseChange A) ∧
                  g2.toLinearMap.comp (i.baseChange A) =
                    (i.baseChange A).comp g1.toLinearMap) := by
  intro H1 H2 _ _ _ _ _ _ D1 D2 i hinj hpiece
  obtain ⟨ψ, hψ⟩ := restrictionAmbientHom H1 H2 D1 D2 i hinj hpiece
  obtain ⟨φ, hfactor, hpoint⟩ :=
    restrictionFactorsThroughHodgeGroup H1 H2 D1 D2 i hinj hpiece ψ hψ
  exact ⟨φ,
    restrictionFactorIsSurjective H1 H2 D1 D2 i hinj hpiece ψ
      (fun z => (hψ ℝ (Offline.hodgeGroupCirclePointLift H2 D2 z).1).2) φ hfactor,
    hpoint⟩

end HodgeAtoms

end
