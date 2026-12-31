module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.Algebra.Field.IsField
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_borel_point_cohomology_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_borel_point_cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_homology_of_finite_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_power_ne_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import TauCeti.Topology.ComplexProjectiveSpace.Inclusion
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection.api

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-- The coefficient-transported projective class on the finite Borel models of a point.
Its cup powers give the graded cohomology basis, and the models have finite projective
homology over the transported coefficients. -/
@[blueprint "finite_borel_point_weight_basis"]
theorem finiteBorelPointWeightBasis (A : Type u) [CommRing A] (e : ℂ ≃+* A) :
    letI : Field A := (MulEquiv.isField (Field.toIsField ℂ) e.symm.toMulEquiv).toField
    let B := borelApproximation (PUnit.{u + 1})
    let P := fun n ↦ TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let C := ModuleCat.of ℂ ℂ
    let R := ModuleCat.of A A
    let H := fun n d ↦ (B n).singularCohomology R A R d
    let Hₛ := fun n d ↦
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} A) d).obj R).obj (B n)
    let I := fun n d ↦ {j : ℕ // j ≤ n ∧ 2 * j = d}
    ∃ l : ∀ n, H n 2,
      let power (n : ℕ) (j : ℕ) : H n (2 * j) :=
        (singularCohomologyCupPower (B n) (l n)).1 j
      (∀ (n : ℕ) (φ : ((P n).singularCochainComplex C ℂ C).cycles 2),
        ((P n).singularCochainComplex C ℂ C).homologyπ 2 φ = weightOneChernClass n →
        ∃ ψ : ((B n).singularCochainComplex R A R).cycles 2,
          ((B n).singularCochainComplex R A R).homologyπ 2 ψ = l n ∧
          ∀ σ : (TopCat.toSSet.obj (B n)) _⦋2⦌,
            let s := (B n).toSSetObjEquiv (.op (SimplexCategory.mk 2)) σ
            let τ := ((P n).toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm
              ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp s)
            TauCeti.cochainValuesEquiv A R (TopCat.toSSet.obj (B n)) 2
                (((B n).singularCochainComplex R A R).iCycles 2 ψ) σ =
              e (TauCeti.cochainValuesEquiv ℂ C (TopCat.toSSet.obj (P n)) 2
                (((P n).singularCochainComplex C ℂ C).iCycles 2 φ) τ)) ∧
      (∀ n m (h : n ≤ m), TopCat.singularCohomologyMap
        (finiteModelInclusion (PUnit.{u + 1}) n m h) 2 (l m) = l n) ∧
      (∀ n d, Projective (Hₛ n d)) ∧
      (∀ n d, Module.Finite A (Hₛ n d)) ∧
      (∀ n d, let b : I n d → H n d := fun j ↦ j.2.2 ▸ power n j.1
        LinearIndependent A b ∧ ⊤ ≤ Submodule.span A (Set.range b)) ∧
      (∀ n j, n < j → power n j = 0) := by
  letI : RingHomInvPair (e : ℂ →+* A) (e.symm : A →+* ℂ) := RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair (e.symm : A →+* ℂ) (e : ℂ →+* A) :=
    RingHomInvPair.of_ringEquiv_symm e
  letI : Field A := (MulEquiv.isField (Field.toIsField ℂ) e.symm.toMulEquiv).toField
  obtain ⟨E, hE⟩ := finiteBorelPointCohomologyEquiv A e
  have hrep : ∀ (n : ℕ)
      (φ : ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).cycles 2),
      ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 2 φ = weightOneChernClass n →
      ∃ ψ : ((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
          (ModuleCat.of A A) A (ModuleCat.of A A)).cycles 2,
        ((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
            (ModuleCat.of A A) A (ModuleCat.of A A)).homologyπ 2 ψ =
            E n 2 (weightOneChernClass n) ∧
        ∀ σ : (TopCat.toSSet.obj (borelApproximation (PUnit.{u + 1}) n)) _⦋2⦌,
          let s := (borelApproximation (PUnit.{u + 1}) n).toSSetObjEquiv
            (.op (SimplexCategory.mk 2)) σ
          let τ := ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).toSSetObjEquiv
            (.op (SimplexCategory.mk 2))).symm
            ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp s)
          TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
              (TopCat.toSSet.obj (borelApproximation (PUnit.{u + 1}) n)) 2
              (((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
                (ModuleCat.of A A) A (ModuleCat.of A A)).iCycles 2 ψ) σ =
            e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
              (TopCat.toSSet.obj (TopCat.of (TauCeti.ComplexProjectiveSpace n))) 2
              (((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).iCycles 2 φ) τ) := by
    intro n φ hφ
    obtain ⟨ψ, hψc, hψv⟩ := hE n 2 φ
    exact ⟨ψ, by rw [hψc, hφ], hψv⟩
  have hrestr : ∀ (l : ∀ n, (borelApproximation (PUnit.{u + 1}) n).singularCohomology
        (ModuleCat.of A A) A (ModuleCat.of A A) 2),
      (∀ (n : ℕ) (φ : ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).cycles 2),
        ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 2 φ = weightOneChernClass n →
        ∃ ψ : ((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
            (ModuleCat.of A A) A (ModuleCat.of A A)).cycles 2,
          ((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
              (ModuleCat.of A A) A (ModuleCat.of A A)).homologyπ 2 ψ = l n ∧
          ∀ σ : (TopCat.toSSet.obj (borelApproximation (PUnit.{u + 1}) n)) _⦋2⦌,
            let s := (borelApproximation (PUnit.{u + 1}) n).toSSetObjEquiv
              (.op (SimplexCategory.mk 2)) σ
            let τ := ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).toSSetObjEquiv
              (.op (SimplexCategory.mk 2))).symm
              ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp s)
            TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
                (TopCat.toSSet.obj (borelApproximation (PUnit.{u + 1}) n)) 2
                (((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
                  (ModuleCat.of A A) A (ModuleCat.of A A)).iCycles 2 ψ) σ =
              e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
                (TopCat.toSSet.obj (TopCat.of (TauCeti.ComplexProjectiveSpace n))) 2
                (((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).iCycles 2 φ) τ)) →
      ∀ n m (h : n ≤ m), TopCat.singularCohomologyMap
        (finiteModelInclusion (PUnit.{u + 1}) n m h) 2 (l m) = l n := by
    intro l hlrep
    have hsquare : ∀ (n : ℕ) (x : borelApproximation (PUnit.{u + 1}) n),
        finiteModelProjectiveProjection (PUnit.{u + 1}) (n + 1)
            (finiteModelInclusion (PUnit.{u + 1}) n (n + 1) (Nat.le_succ n) x) =
          TauCeti.ComplexProjectiveSpace.inclusion n
            (finiteModelProjectiveProjection (PUnit.{u + 1}) n x) := by
      intro n x
      obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep
        (show TauCeti.BalancedProduct ℂˣ (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ))
          PUnit.{u + 1} from x)
      exact finiteModelProjectiveProjection_inclusion_mk n v y
    have hsucc : ∀ n, TopCat.singularCohomologyMap
        (finiteModelInclusion (PUnit.{u + 1}) n (n + 1) (Nat.le_succ n)) 2 (l (n + 1)) =
        l n := by
      intro n
      set Bn := borelApproximation (PUnit.{u + 1}) n with hBn
      set B1 := borelApproximation (PUnit.{u + 1}) (n + 1) with hB1
      set Pn := TopCat.of (TauCeti.ComplexProjectiveSpace n) with hPn
      set P1 := TopCat.of (TauCeti.ComplexProjectiveSpace (n + 1)) with hP1
      set KBn := Bn.singularCochainComplex (ModuleCat.of A A) A (ModuleCat.of A A) with hKBn
      set KB1 := B1.singularCochainComplex (ModuleCat.of A A) A (ModuleCat.of A A) with hKB1
      set KCn := Pn.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) with hKCn
      set KC1 := P1.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) with hKC1
      set ιB := finiteModelInclusion (PUnit.{u + 1}) n (n + 1) (Nat.le_succ n) with hιB
      set ιP : Pn ⟶ P1 := TopCat.ofHom (TauCeti.ComplexProjectiveSpace.inclusion n) with hιP
      set ψmap := TopCat.singularCochainComplexMap (R := ModuleCat.of A A) (k := A)
        (M := ModuleCat.of A A) ιB with hψmap
      set φmap := TopCat.singularCochainComplexMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) ιP with hφmap
      obtain ⟨φ, hφ⟩ := (ModuleCat.epi_iff_surjective (KC1.homologyπ 2)).1 inferInstance
        (weightOneChernClass (n + 1))
      obtain ⟨ψ1, hψ1c, hψ1v⟩ := hlrep (n + 1) φ hφ
      have hψ1c' : (KB1.homologyπ 2).hom ψ1 = l (n + 1) := hψ1c
      set φn := HomologicalComplex.cyclesMap φmap 2 φ with hφn
      set ψn1 := HomologicalComplex.cyclesMap ψmap 2 ψ1 with hψn1
      have hφnclass : (KCn.homologyπ 2).hom φn = weightOneChernClass n := by
        have hnat := congrArg (fun f => f.hom φ)
          (HomologicalComplex.homologyπ_naturality φmap 2)
        simp only [ModuleCat.comp_apply] at hnat
        rw [← hφn, hφ] at hnat
        exact hnat.symm.trans (weightOneChernClass_pullback_succ n)
      obtain ⟨ψn, hψnc, hψnv⟩ := hlrep n φn hφnclass
      have hψnc' : (KBn.homologyπ 2).hom ψn = l n := hψnc
      have hτ : ∀ σ : (TopCat.toSSet.obj Bn) _⦋2⦌,
          ((P1.toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm
            ((finiteModelProjectiveProjection (PUnit.{u + 1}) (n + 1)).comp
              ((B1.toSSetObjEquiv (.op (SimplexCategory.mk 2)))
                ((TopCat.toSSet.map ιB).app _ σ)))) =
          ((TopCat.toSSet.map ιP).app _
            ((Pn.toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm
              ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp
                ((Bn.toSSetObjEquiv (.op (SimplexCategory.mk 2))) σ)))) := by
        intro σ
        rw [TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm]
        congr 1
        rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
        ext z
        simp only [ContinuousMap.comp_apply]
        exact hsquare n (((Bn.toSSetObjEquiv (.op (SimplexCategory.mk 2))) σ) z)
      have hL : ∀ σ : (TopCat.toSSet.obj Bn) _⦋2⦌,
          TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) 2
              ((KBn.iCycles 2) ψn1) σ =
            e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj P1) 2
              ((KC1.iCycles 2) φ)
              ((TopCat.toSSet.map ιP).app _
                ((Pn.toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm
                  ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp
                    ((Bn.toSSetObjEquiv (.op (SimplexCategory.mk 2))) σ))))) := by
        intro σ
        have hsimp : TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) 2
              ((KBn.iCycles 2) ψn1) σ =
            TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj B1) 2
              ((KB1.iCycles 2) ψ1) ((TopCat.toSSet.map ιB).app _ σ) := by
          have s1 : (KBn.iCycles 2).hom ψn1 =
              ((TopCat.singularCochainComplexMap ιB).f 2).hom ((KB1.iCycles 2).hom ψ1) :=
            HomologicalComplex.moduleCat_iCycles_cyclesMap_apply KB1 2 ψmap ψ1
          have s2 : ((TopCat.singularCochainComplexMap ιB).f 2).hom ((KB1.iCycles 2).hom ψ1) =
              ((SSet.chainComplexMap (TopCat.toSSet.map ιB) (ModuleCat.of A A)).f 2 ≫
                (KB1.iCycles 2).hom ψ1) :=
            TopCat.singularCochainComplexMap_f_apply ιB 2 _
          have s3 := TauCeti.cochainValuesEquiv_chainComplexMap A (ModuleCat.of A A)
            (TopCat.toSSet.obj Bn) (TopCat.toSSet.map ιB) 2 ((KB1.iCycles 2).hom ψ1) σ
          rw [s1, s2, s3]
        rw [hsimp]
        have h1 : TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj B1) 2
              ((KB1.iCycles 2) ψ1) ((TopCat.toSSet.map ιB).app _ σ) =
            e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj P1) 2
              ((KC1.iCycles 2) φ)
              ((P1.toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm
                ((finiteModelProjectiveProjection (PUnit.{u + 1}) (n + 1)).comp
                  ((B1.toSSetObjEquiv (.op (SimplexCategory.mk 2)))
                    ((TopCat.toSSet.map ιB).app _ σ))))) :=
          hψ1v ((TopCat.toSSet.map ιB).app _ σ)
        rw [hτ σ] at h1
        exact h1
      have hR : ∀ σ : (TopCat.toSSet.obj Bn) _⦋2⦌,
          TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) 2
              ((KBn.iCycles 2) ψn) σ =
            e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj P1) 2
              ((KC1.iCycles 2) φ)
              ((TopCat.toSSet.map ιP).app _
                ((Pn.toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm
                  ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp
                    ((Bn.toSSetObjEquiv (.op (SimplexCategory.mk 2))) σ))))) := by
        intro σ
        have hsimp : TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) 2
              ((KBn.iCycles 2) ψn) σ =
            e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) 2
              ((KCn.iCycles 2) φn)
              ((Pn.toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm
                ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp
                  ((Bn.toSSetObjEquiv (.op (SimplexCategory.mk 2))) σ)))) :=
          hψnv σ
        rw [hsimp]
        have s1 : (KCn.iCycles 2).hom φn =
            ((TopCat.singularCochainComplexMap ιP).f 2).hom ((KC1.iCycles 2).hom φ) :=
          HomologicalComplex.moduleCat_iCycles_cyclesMap_apply KC1 2 φmap φ
        have s2 : ((TopCat.singularCochainComplexMap ιP).f 2).hom ((KC1.iCycles 2).hom φ) =
            ((SSet.chainComplexMap (TopCat.toSSet.map ιP) (ModuleCat.of ℂ ℂ)).f 2 ≫
              (KC1.iCycles 2).hom φ) :=
          TopCat.singularCochainComplexMap_f_apply ιP 2 _
        have s3 := TauCeti.cochainValuesEquiv_chainComplexMap ℂ (ModuleCat.of ℂ ℂ)
          (TopCat.toSSet.obj Pn) (TopCat.toSSet.map ιP) 2 ((KC1.iCycles 2).hom φ)
          ((Pn.toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm
            ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp
              ((Bn.toSSetObjEquiv (.op (SimplexCategory.mk 2))) σ)))
        rw [s1, s2, s3]
      have hψeq : ψn1 = ψn := by
        have hinj := HomologicalComplex.moduleCat_iCycles_injective (K := KBn) (n := 2)
        apply hinj
        apply (TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) 2).injective
        funext σ
        rw [hL σ, hR σ]
      have hnatB := congrArg (fun f => f.hom ψ1)
        (HomologicalComplex.homologyπ_naturality ψmap 2)
      simp only [ModuleCat.comp_apply] at hnatB
      rw [← hψn1, hψ1c'] at hnatB
      exact hnatB.trans (by rw [hψeq]; exact hψnc')
    intro n m h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    revert h
    induction k with
    | zero =>
      intro h
      simp only [Nat.add_zero]
      have hid : finiteModelInclusion (PUnit.{u + 1}) n n h = 𝟙 _ :=
        finiteModelInclusion_self _ n
      rw [hid]
      simp
    | succ k ih =>
      intro h
      have hcomp : finiteModelInclusion (PUnit.{u + 1}) n (n + (k + 1)) h =
          finiteModelInclusion (PUnit.{u + 1}) n (n + k) (Nat.le_add_right n k) ≫
            finiteModelInclusion (PUnit.{u + 1}) (n + k) (n + (k + 1)) (Nat.le_succ _) :=
        (finiteModelInclusion_trans _ (Nat.le_add_right n k) (Nat.le_succ (n + k))).symm
      calc TopCat.singularCohomologyMap
              (finiteModelInclusion (PUnit.{u + 1}) n (n + (k + 1)) h) 2 (l (n + (k + 1)))
          = TopCat.singularCohomologyMap
              (finiteModelInclusion (PUnit.{u + 1}) n (n + k) (Nat.le_add_right n k)) 2
              (TopCat.singularCohomologyMap
                (finiteModelInclusion (PUnit.{u + 1}) (n + k) (n + (k + 1)) (Nat.le_succ _)) 2
                (l (n + (k + 1)))) := by
            rw [hcomp, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
        _ = TopCat.singularCohomologyMap
              (finiteModelInclusion (PUnit.{u + 1}) n (n + k) (Nat.le_add_right n k)) 2
              (l (n + k)) := by
            have hstep : TopCat.singularCohomologyMap
                (finiteModelInclusion (PUnit.{u + 1}) (n + k) (n + (k + 1)) (Nat.le_succ _)) 2
                (l (n + (k + 1))) = l (n + k) := hsucc (n + k)
            rw [hstep]
        _ = l n := ih _
  have hbasis_aux : ∀ (q : ∀ n (j : ℕ), (borelApproximation (PUnit.{u + 1}) n).singularCohomology
        (ModuleCat.of A A) A (ModuleCat.of A A) (2 * j)),
      (∀ n (j : ℕ), j ≤ n → q n j ≠ 0) → ∀ n d,
      LinearIndependent A (fun j : {j : ℕ // j ≤ n ∧ 2 * j = d} ↦
        (j.2.2 ▸ q n j.1 : (borelApproximation (PUnit.{u + 1}) n).singularCohomology
          (ModuleCat.of A A) A (ModuleCat.of A A) d)) ∧
      ⊤ ≤ Submodule.span A (Set.range fun j : {j : ℕ // j ≤ n ∧ 2 * j = d} ↦
        (j.2.2 ▸ q n j.1 : (borelApproximation (PUnit.{u + 1}) n).singularCohomology
          (ModuleCat.of A A) A (ModuleCat.of A A) d)) := by
    intro q hq n d
    have hzero_of_isZero : ∀ {d : ℕ}, Limits.IsZero
        ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d) →
        ∀ y : (borelApproximation (PUnit.{u + 1}) n).singularCohomology
          (ModuleCat.of A A) A (ModuleCat.of A A) d, y = 0 := by
      intro d hd y
      haveI := ModuleCat.subsingleton_of_isZero hd
      have h1 : (E n d).symm y = 0 := Subsingleton.elim _ _
      have h2 := congrArg (E n d) h1
      rwa [map_zero, LinearEquiv.apply_symm_apply] at h2
    rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
    · by_cases hm : m ≤ n
      · letI : Unique {j : ℕ // j ≤ n ∧ 2 * j = 2 * m} :=
          { default := ⟨m, hm, rfl⟩
            uniq := by
              rintro ⟨j, hj, h⟩
              apply Subtype.ext
              change j = m
              omega }
        refine ⟨linearIndependent_unique_iff.mpr ?_, ?_⟩
        · exact hq n m hm
        · intro y _
          set w := (E n (2 * m)).symm y with hw
          set wq := (E n (2 * m)).symm (q n m) with hwq
          have hwq0 : wq ≠ 0 :=
            fun h => hq n m hm ((E n (2 * m)).symm.map_eq_zero_iff.mp h)
          let φ := TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf ℂ
            (ModuleCat.of ℂ ℂ) (n := n) (i := m) hm
          have hφwq : (φ wq : ℂ) ≠ 0 := fun h => hwq0 (φ.map_eq_zero_iff.mp h)
          have hy : w = ((φ w : ℂ) / φ wq) • wq := by
            apply φ.injective
            refine Eq.trans ?_ (φ.map_smul _ _).symm
            change (φ w : ℂ) = ((φ w : ℂ) / φ wq) * φ wq
            field_simp
          have hyq : y = (e ((φ w : ℂ) / φ wq)) • q n m := by
            calc y = E n (2 * m) w := (LinearEquiv.apply_symm_apply _ _).symm
              _ = E n (2 * m) (((φ w : ℂ) / φ wq) • wq) := congrArg (E n (2 * m)) hy
              _ = (e ((φ w : ℂ) / φ wq)) • (E n (2 * m)) wq := (E n (2 * m)).map_smulₛₗ _ _
              _ = (e ((φ w : ℂ) / φ wq)) • q n m := by
                  rw [show (E n (2 * m)) wq = q n m from LinearEquiv.apply_symm_apply _ _]
          rw [hyq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, hm, rfl⟩, rfl⟩)
      · haveI : IsEmpty {j : ℕ // j ≤ n ∧ 2 * j = 2 * m} :=
          ⟨fun j => by have h1 := j.2.1; have h2 := j.2.2; omega⟩
        refine ⟨linearIndependent_empty_type, fun y _ => ?_⟩
        rw [hzero_of_isZero (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt
          (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (n := n) (m := 2 * m) (by omega)) y]
        exact zero_mem _
    · haveI : IsEmpty {j : ℕ // j ≤ n ∧ 2 * j = 2 * m + 1} :=
        ⟨fun j => by have h2 := j.2.2; omega⟩
      refine ⟨linearIndependent_empty_type, fun y _ => ?_⟩
      rw [hzero_of_isZero (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd
        (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (n := n) (m := 2 * m + 1)
        (odd_two_mul_add_one m)) y]
      exact zero_mem _
  have hq : ∀ (n j : ℕ), j ≤ n →
      (singularCohomologyCupPower (borelApproximation (PUnit.{u + 1}) n) (K := A)
        (E n 2 (weightOneChernClass n))).1 j ≠ 0 := by
    intro n j hj hzero
    have hcup := finiteBorelPointCupPower A e E hE n j (weightOneChernClass n)
    have hzero' : E n (2 * j)
        ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n)) (K := ℂ)
          (weightOneChernClass n)).1 j) = 0 := hcup.trans hzero
    exact weightOneChernClass_cupPower_ne_zero n j hj
      ((E n (2 * j)).map_eq_zero_iff.mp hzero')
  have hfin : ∀ n d, Module.Finite A ((borelApproximation (PUnit.{u + 1}) n).singularCohomology
      (ModuleCat.of A A) A (ModuleCat.of A A) d) := by
    intro n d
    haveI : Subsingleton {j : ℕ // j ≤ n ∧ 2 * j = d} :=
      ⟨fun a b ↦ Subtype.ext (by have ha := a.2.2; have hb := b.2.2; omega)⟩
    exact Module.Finite.of_basis (Module.Basis.mk (hbasis_aux _ hq n d).1 (hbasis_aux _ hq n d).2)
  refine ⟨fun n ↦ E n 2 (weightOneChernClass n), hrep, hrestr _ hrep, ?_, ?_, ?_, ?_⟩
  · intro n d
    haveI := hfin n d
    exact (finiteProjectiveHomology_of_finiteCohomology (k := A)
      (borelApproximation (PUnit.{u + 1}) n) d).2
  · intro n d
    haveI := hfin n d
    exact (finiteProjectiveHomology_of_finiteCohomology (k := A)
      (borelApproximation (PUnit.{u + 1}) n) d).1
  · intro n d
    exact hbasis_aux _ hq n d
  · intro n j hj
    have hcup := finiteBorelPointCupPower A e E hE n j (weightOneChernClass n)
    have hsub : Subsingleton ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * j)) :=
      ModuleCat.subsingleton_of_isZero
        (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt
          (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (n := n) (m := 2 * j) (by omega))
    have h0 : (singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
        (K := ℂ) (weightOneChernClass n)).1 j = 0 := Subsingleton.elim _ _
    show (singularCohomologyCupPower (borelApproximation (PUnit.{u + 1}) n) (K := A)
      (E n 2 (weightOneChernClass n))).1 j = 0
    rw [← hcup, h0, map_zero]

end HodgeAtoms
