module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.Algebra.Field.IsField
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_borel_cocycle_transport_differential

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-- The projective-projection equivalence from complex cohomology of `CP^n` to
`A`-cohomology of the finite Borel model `B_n`, with the simplex representative formula. -/
@[blueprint "finite_borel_point_cohomology_equiv"]
theorem finiteBorelPointCohomologyEquiv (A : Type u) [CommRing A] (e : ℂ ≃+* A)
    [RingHomInvPair (e : ℂ →+* A) (e.symm : A →+* ℂ)]
    [RingHomInvPair (e.symm : A →+* ℂ) (e : ℂ →+* A)] :
    letI : Field A := (MulEquiv.isField (Field.toIsField ℂ) e.symm.toMulEquiv).toField
    let B := borelApproximation (PUnit.{u + 1})
    let P := fun n ↦ TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let C := ModuleCat.of ℂ ℂ
    let R := ModuleCat.of A A
    ∃ E : ∀ (n : ℕ) (d : ℕ),
        ((P n).singularCohomology C ℂ C d) ≃ₛₗ[(e : ℂ →+* A)] ((B n).singularCohomology R A R d),
      ∀ (n : ℕ) (d : ℕ) (φ : ((P n).singularCochainComplex C ℂ C).cycles d),
        ∃ ψ : ((B n).singularCochainComplex R A R).cycles d,
          ((B n).singularCochainComplex R A R).homologyπ d ψ =
              E n d (((P n).singularCochainComplex C ℂ C).homologyπ d φ) ∧
          ∀ σ : (TopCat.toSSet.obj (B n)) _⦋d⦌,
            let s := (B n).toSSetObjEquiv (.op (SimplexCategory.mk d)) σ
            let τ := ((P n).toSSetObjEquiv (.op (SimplexCategory.mk d))).symm
              ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp s)
            TauCeti.cochainValuesEquiv A R (TopCat.toSSet.obj (B n)) d
                (((B n).singularCochainComplex R A R).iCycles d ψ) σ =
              e (TauCeti.cochainValuesEquiv ℂ C (TopCat.toSSet.obj (P n)) d
                (((P n).singularCochainComplex C ℂ C).iCycles d φ) τ) := by
  have key : ∀ (n : ℕ) (d : ℕ),
      ∃ E : ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d) ≃ₛₗ[(e : ℂ →+* A)]
          ((borelApproximation (PUnit.{u + 1}) n).singularCohomology
            (ModuleCat.of A A) A (ModuleCat.of A A) d),
        ∀ φ : ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).cycles d,
          ∃ ψ : ((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
              (ModuleCat.of A A) A (ModuleCat.of A A)).cycles d,
            ((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
                (ModuleCat.of A A) A (ModuleCat.of A A)).homologyπ d ψ =
                E (((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ d φ) ∧
            ∀ σ : (TopCat.toSSet.obj (borelApproximation (PUnit.{u + 1}) n)) _⦋d⦌,
              let s := (borelApproximation (PUnit.{u + 1}) n).toSSetObjEquiv
                (.op (SimplexCategory.mk d)) σ
              let τ := ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).toSSetObjEquiv
                (.op (SimplexCategory.mk d))).symm
                ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp s)
              TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
                  (TopCat.toSSet.obj (borelApproximation (PUnit.{u + 1}) n)) d
                  (((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
                    (ModuleCat.of A A) A (ModuleCat.of A A)).iCycles d ψ) σ =
                e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
                  (TopCat.toSSet.obj (TopCat.of (TauCeti.ComplexProjectiveSpace n))) d
                  (((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
                    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).iCycles d φ) τ) := by
    intro n d
    set Bn := borelApproximation (PUnit.{u + 1}) n with hBn
    set Pn := TopCat.of (TauCeti.ComplexProjectiveSpace n) with hPn
    set KCP := Pn.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) with hKCP
    set KB := Bn.singularCochainComplex (ModuleCat.of A A) A (ModuleCat.of A A) with hKB
    let projCM : C(↥Bn, ↥Pn) := finiteModelProjectiveProjection (PUnit.{u + 1}) n
    have hhomeo : IsHomeomorph projCM :=
      finiteModelProjectiveProjection_point_isHomeomorph n
    let homeo : ↥Bn ≃ₜ ↥Pn := IsHomeomorph.homeomorph projCM hhomeo
    let invCM : C(↥Pn, ↥Bn) := ⟨homeo.symm, homeo.continuous_symm⟩
    have hprojCM : ∀ x : ↥Bn, projCM x = homeo x := fun x => rfl
    have hinvCM : ∀ y : ↥Pn, invCM y = homeo.symm y := fun y => rfl
    let projS : ∀ {m : ℕ}, (TopCat.toSSet.obj Bn) _⦋m⦌ → (TopCat.toSSet.obj Pn) _⦋m⦌ :=
      fun {m} σ => (Pn.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
        (projCM.comp ((Bn.toSSetObjEquiv (.op (SimplexCategory.mk m))) σ))
    let invS : ∀ {m : ℕ}, (TopCat.toSSet.obj Pn) _⦋m⦌ → (TopCat.toSSet.obj Bn) _⦋m⦌ :=
      fun {m} τ => (Bn.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
        (invCM.comp ((Pn.toSSetObjEquiv (.op (SimplexCategory.mk m))) τ))
    have hprojS : ∀ {m : ℕ} (σ : (TopCat.toSSet.obj Bn) _⦋m⦌),
        projS σ = (Pn.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
          (projCM.comp ((Bn.toSSetObjEquiv (.op (SimplexCategory.mk m))) σ)) :=
      fun {m} σ => rfl
    have hinvS : ∀ {m : ℕ} (τ : (TopCat.toSSet.obj Pn) _⦋m⦌),
        invS τ = (Bn.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
          (invCM.comp ((Pn.toSSetObjEquiv (.op (SimplexCategory.mk m))) τ)) :=
      fun {m} τ => rfl
    have hfaceF : ∀ {m : ℕ} (i : Fin (m + 2)) (σ : (TopCat.toSSet.obj Bn) _⦋m + 1⦌),
        projS ((TopCat.toSSet.obj Bn).δ i σ) = (TopCat.toSSet.obj Pn).δ i (projS σ) := by
      intro m i σ
      apply (Pn.toSSetObjEquiv (.op (SimplexCategory.mk m))).injective
      ext z
      simp only [hprojS, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
        TopCat.toSSetObjEquiv_δ_apply]
    have hfaceG : ∀ {m : ℕ} (i : Fin (m + 2)) (τ : (TopCat.toSSet.obj Pn) _⦋m + 1⦌),
        invS ((TopCat.toSSet.obj Pn).δ i τ) = (TopCat.toSSet.obj Bn).δ i (invS τ) := by
      intro m i τ
      apply (Bn.toSSetObjEquiv (.op (SimplexCategory.mk m))).injective
      ext z
      simp only [hinvS, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
        TopCat.toSSetObjEquiv_δ_apply]
    have hInvProj : ∀ {m : ℕ} (σ : (TopCat.toSSet.obj Bn) _⦋m⦌),
        invS (projS σ) = σ := by
      intro m σ
      apply (Bn.toSSetObjEquiv (.op (SimplexCategory.mk m))).injective
      ext z
      simp only [hinvS, hprojS, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
        hprojCM, hinvCM]
      exact homeo.symm_apply_apply _
    have hProjInv : ∀ {m : ℕ} (τ : (TopCat.toSSet.obj Pn) _⦋m⦌),
        projS (invS τ) = τ := by
      intro m τ
      apply (Pn.toSSetObjEquiv (.op (SimplexCategory.mk m))).injective
      ext z
      simp only [hprojS, hinvS, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
        hprojCM, hinvCM]
      exact homeo.apply_symm_apply _
    let transpF : ∀ {m : ℕ}, KCP.X m → KB.X m := fun {m} θ =>
      (TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m).symm
        (fun σ => e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
          (TopCat.toSSet.obj Pn) m θ (projS σ)))
    let transpG : ∀ {m : ℕ}, KB.X m → KCP.X m := fun {m} ψ =>
      (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m).symm
        (fun τ => e.symm (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
          (TopCat.toSSet.obj Bn) m ψ (invS τ)))
    have hFval : ∀ {m : ℕ} (θ : KCP.X m) (σ : (TopCat.toSSet.obj Bn) _⦋m⦌),
        TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            (transpF θ) σ =
          e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            θ (projS σ)) := by
      intro m θ σ
      exact congrFun ((TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
        (TopCat.toSSet.obj Bn) m).apply_symm_apply
          (fun σ => e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
            (TopCat.toSSet.obj Pn) m θ (projS σ)))) σ
    have hGval : ∀ {m : ℕ} (ψ : KB.X m) (τ : (TopCat.toSSet.obj Pn) _⦋m⦌),
        TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            (transpG ψ) τ =
          e.symm (TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            ψ (invS τ)) := by
      intro m ψ τ
      exact congrFun ((TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.toSSet.obj Pn) m).apply_symm_apply
          (fun τ => e.symm (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
            (TopCat.toSSet.obj Bn) m ψ (invS τ)))) τ
    have hFdiff : ∀ {m : ℕ} (θ : KCP.X m),
        (KB.d m (m + 1)).hom (transpF θ) = transpF ((KCP.d m (m + 1)).hom θ) := by
      intro m θ
      have heq : TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) (m + 1)
            ((KB.d m (m + 1)).hom (transpF θ)) =
          TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) (m + 1)
            (transpF ((KCP.d m (m + 1)).hom θ)) := by
        funext σ
        rw [TauCeti.cochainValuesEquiv_linearYonedaObj_d, hFval,
          TauCeti.cochainValuesEquiv_linearYonedaObj_d]
        simp only [hFval, hfaceF, ← map_zsmul, ← map_sum]
      have hcongr := congrArg (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
        (TopCat.toSSet.obj Bn) (m + 1)).symm heq
      simpa using hcongr
    have hGdiff : ∀ {m : ℕ} (ψ : KB.X m),
        (KCP.d m (m + 1)).hom (transpG ψ) = transpG ((KB.d m (m + 1)).hom ψ) := by
      intro m ψ
      have heq : TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) (m + 1)
            ((KCP.d m (m + 1)).hom (transpG ψ)) =
          TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) (m + 1)
            (transpG ((KB.d m (m + 1)).hom ψ)) := by
        funext τ
        rw [TauCeti.cochainValuesEquiv_linearYonedaObj_d, hGval,
          TauCeti.cochainValuesEquiv_linearYonedaObj_d]
        simp only [hGval, hfaceG, ← map_zsmul, ← map_sum]
      have hcongr := congrArg (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.toSSet.obj Pn) (m + 1)).symm heq
      simpa using hcongr
    have hFzero : ∀ {m : ℕ}, transpF (0 : KCP.X m) = 0 := by
      intro m
      have heq : TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            (transpF (0 : KCP.X m)) =
          TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            (0 : KB.X m) := by
        funext σ
        rw [hFval]
        simp
      have hcongr := congrArg (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
        (TopCat.toSSet.obj Bn) m).symm heq
      simpa using hcongr
    have hGzero : ∀ {m : ℕ}, transpG (0 : KB.X m) = 0 := by
      intro m
      have heq : TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            (transpG (0 : KB.X m)) =
          TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            (0 : KCP.X m) := by
        funext τ
        rw [hGval]
        simp
      have hcongr := congrArg (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.toSSet.obj Pn) m).symm heq
      simpa using hcongr
    have hFadd : ∀ {m : ℕ} (θ θ' : KCP.X m),
        transpF (θ + θ') = transpF θ + transpF θ' := by
      intro m θ θ'
      have heq : TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            (transpF (θ + θ')) =
          TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            (transpF θ + transpF θ') := by
        funext σ
        simp only [hFval, map_add, Pi.add_apply]
      have hcongr := congrArg (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
        (TopCat.toSSet.obj Bn) m).symm heq
      simpa using hcongr
    have hGadd : ∀ {m : ℕ} (ψ ψ' : KB.X m),
        transpG (ψ + ψ') = transpG ψ + transpG ψ' := by
      intro m ψ ψ'
      have heq : TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            (transpG (ψ + ψ')) =
          TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            (transpG ψ + transpG ψ') := by
        funext τ
        simp only [hGval, map_add, Pi.add_apply]
      have hcongr := congrArg (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.toSSet.obj Pn) m).symm heq
      simpa using hcongr
    have hFneg : ∀ {m : ℕ} (θ : KCP.X m), transpF (-θ) = -transpF θ := by
      intro m θ
      have heq : TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            (transpF (-θ)) =
          TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            (-transpF θ) := by
        funext σ
        simp only [hFval, map_neg, Pi.neg_apply]
      have hcongr := congrArg (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
        (TopCat.toSSet.obj Bn) m).symm heq
      simpa using hcongr
    have hGneg : ∀ {m : ℕ} (ψ : KB.X m), transpG (-ψ) = -transpG ψ := by
      intro m ψ
      have heq : TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            (transpG (-ψ)) =
          TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            (-transpG ψ) := by
        funext τ
        simp only [hGval, map_neg, Pi.neg_apply]
      have hcongr := congrArg (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.toSSet.obj Pn) m).symm heq
      simpa using hcongr
    have hvalsmulCP : ∀ {m : ℕ} (c : ℂ) (θ : KCP.X m) (τ : (TopCat.toSSet.obj Pn) _⦋m⦌),
        TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m (c • θ) τ =
          c * TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m θ τ := by
      intro m c θ τ
      rw [TauCeti.cochainValuesEquiv_apply, TauCeti.cochainValuesEquiv_apply]
      change (c • θ).hom _ = c * θ.hom _
      rw [ModuleCat.hom_smul, LinearMap.smul_apply, smul_eq_mul]
    have hvalsmulKB : ∀ {m : ℕ} (a : A) (ψ : KB.X m) (σ : (TopCat.toSSet.obj Bn) _⦋m⦌),
        TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m (a • ψ) σ =
          a * TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m ψ σ := by
      intro m a ψ σ
      rw [TauCeti.cochainValuesEquiv_apply, TauCeti.cochainValuesEquiv_apply]
      change (a • ψ).hom _ = a * ψ.hom _
      rw [ModuleCat.hom_smul, LinearMap.smul_apply, smul_eq_mul]
    have hFsmul : ∀ {m : ℕ} (c : ℂ) (θ : KCP.X m),
        transpF (c • θ) = (e c) • transpF θ := by
      intro m c θ
      have heq : TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            (transpF (c • θ)) =
          TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            ((e c) • transpF θ) := by
        funext σ
        rw [hFval, hvalsmulCP, hvalsmulKB, hFval, map_mul]
      have hcongr := congrArg (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
        (TopCat.toSSet.obj Bn) m).symm heq
      simpa using hcongr
    have hGsmul : ∀ {m : ℕ} (a : A) (ψ : KB.X m),
        transpG (a • ψ) = (e.symm a) • transpG ψ := by
      intro m a ψ
      have heq : TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            (transpG (a • ψ)) =
          TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            ((e.symm a) • transpG ψ) := by
        funext τ
        rw [hGval, hvalsmulKB, hvalsmulCP, hGval, map_mul]
      have hcongr := congrArg (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.toSSet.obj Pn) m).symm heq
      simpa using hcongr
    have hFG : ∀ {m : ℕ} (θ : KCP.X m), transpG (transpF θ) = θ := by
      intro m θ
      have heq : TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m
            (transpG (transpF θ)) =
          TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) m θ := by
        funext τ
        rw [hGval, hFval, hProjInv]
        simp
      have hcongr := congrArg (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.toSSet.obj Pn) m).symm heq
      simpa using hcongr
    have hGF : ∀ {m : ℕ} (ψ : KB.X m), transpF (transpG ψ) = ψ := by
      intro m ψ
      have heq : TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m
            (transpF (transpG ψ)) =
          TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) m ψ := by
        funext σ
        rw [hFval, hGval, hInvProj]
        simp
      have hcongr := congrArg (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
        (TopCat.toSSet.obj Bn) m).symm heq
      simpa using hcongr
    have hnext : (ComplexShape.up ℕ).next d = d + 1 := ComplexShape.next_eq' _ rfl
    have hcycleF : ∀ φ : KCP.cycles d,
        (KB.d d (d + 1)).hom (transpF ((KCP.iCycles d).hom φ)) = 0 := by
      intro φ
      rw [hFdiff]
      have h0 : (KCP.d d (d + 1)).hom ((KCP.iCycles d).hom φ) = 0 := by
        have h := KCP.iCycles_d d (d + 1)
        have h' := congrArg (fun f => f.hom φ) h
        rw [ModuleCat.comp_apply] at h'
        simp
      rw [h0, hFzero]
    have hcycleG : ∀ ψ : KB.cycles d,
        (KCP.d d (d + 1)).hom (transpG ((KB.iCycles d).hom ψ)) = 0 := by
      intro ψ
      rw [hGdiff]
      have h0 : (KB.d d (d + 1)).hom ((KB.iCycles d).hom ψ) = 0 := by
        have h := KB.iCycles_d d (d + 1)
        have h' := congrArg (fun f => f.hom ψ) h
        rw [ModuleCat.comp_apply] at h'
        simp
      rw [h0, hGzero]
    let Fcyc : KCP.cycles d → KB.cycles d := fun φ =>
      KB.moduleCatCyclesMk (transpF ((KCP.iCycles d).hom φ)) (d + 1) hnext (hcycleF φ)
    let Gcyc : KB.cycles d → KCP.cycles d := fun ψ =>
      KCP.moduleCatCyclesMk (transpG ((KB.iCycles d).hom ψ)) (d + 1) hnext (hcycleG ψ)
    have hiF : ∀ φ : KCP.cycles d,
        (KB.iCycles d).hom (Fcyc φ) = transpF ((KCP.iCycles d).hom φ) := by
      intro φ
      exact HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
    have hiG : ∀ ψ : KB.cycles d,
        (KCP.iCycles d).hom (Gcyc ψ) = transpG ((KB.iCycles d).hom ψ) := by
      intro ψ
      exact HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
    have hFcyc_add : ∀ φ φ' : KCP.cycles d, Fcyc (φ + φ') = Fcyc φ + Fcyc φ' := by
      intro φ φ'
      have hinj := (ModuleCat.mono_iff_injective (KB.iCycles d)).1 inferInstance
      apply hinj
      rw [map_add, hiF, hiF, hiF, map_add, hFadd]
    have hFcyc_neg : ∀ φ : KCP.cycles d, Fcyc (-φ) = -Fcyc φ := by
      intro φ
      have hinj := (ModuleCat.mono_iff_injective (KB.iCycles d)).1 inferInstance
      apply hinj
      rw [map_neg, hiF, hiF, map_neg, hFneg]
    have hGcyc_add : ∀ ψ ψ' : KB.cycles d, Gcyc (ψ + ψ') = Gcyc ψ + Gcyc ψ' := by
      intro ψ ψ'
      have hinj := (ModuleCat.mono_iff_injective (KCP.iCycles d)).1 inferInstance
      apply hinj
      rw [map_add, hiG, hiG, hiG, map_add, hGadd]
    have hGcyc_neg : ∀ ψ : KB.cycles d, Gcyc (-ψ) = -Gcyc ψ := by
      intro ψ
      have hinj := (ModuleCat.mono_iff_injective (KCP.iCycles d)).1 inferInstance
      apply hinj
      rw [map_neg, hiG, hiG, map_neg, hGneg]
    have hFcyc_smul : ∀ (c : ℂ) (φ : KCP.cycles d), Fcyc (c • φ) = (e c) • Fcyc φ := by
      intro c φ
      have hinj := (ModuleCat.mono_iff_injective (KB.iCycles d)).1 inferInstance
      apply hinj
      rw [map_smul, hiF, hiF, map_smul, hFsmul]
    have hFindep : ∀ φ φ' : KCP.cycles d,
        (KCP.homologyπ d).hom φ = (KCP.homologyπ d).hom φ' →
          (KB.homologyπ d).hom (Fcyc φ) = (KB.homologyπ d).hom (Fcyc φ') := by
      intro φ φ' h
      cases d with
      | zero =>
        have hprev : (ComplexShape.up ℕ).prev 0 = 0 :=
          ComplexShape.prev_eq_self' (ComplexShape.up ℕ) 0 (fun k h => Nat.succ_ne_zero k h)
        obtain ⟨y, hy⟩ := (KCP.moduleCat_homologyπ_eq_iff hprev φ φ').1 h
        have hy' : (KCP.d 0 0).hom y =
            (KCP.iCycles 0).hom φ - (KCP.iCycles 0).hom φ' := hy
        have hz : KCP.d 0 0 = 0 := KCP.shape 0 0 (by simp)
        rw [hz] at hy'
        simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at hy'
        have hi : (KCP.iCycles 0).hom φ = (KCP.iCycles 0).hom φ' := sub_eq_zero.1 hy'.symm
        have hinj := (ModuleCat.mono_iff_injective (KB.iCycles 0)).1 inferInstance
        have hFc : Fcyc φ = Fcyc φ' := by
          apply hinj
          rw [hiF, hiF, hi]
        rw [hFc]
      | succ k =>
        have hprev : (ComplexShape.up ℕ).prev (k + 1) = k :=
          ComplexShape.prev_eq' (ComplexShape.up ℕ) rfl
        obtain ⟨y, hy⟩ := (KCP.moduleCat_homologyπ_eq_iff hprev φ φ').1 h
        have hy' : (KCP.d k (k + 1)).hom y =
            (KCP.iCycles (k + 1)).hom φ - (KCP.iCycles (k + 1)).hom φ' := hy
        apply (KB.moduleCat_homologyπ_eq_iff hprev (Fcyc φ) (Fcyc φ')).2
        refine ⟨transpF y, ?_⟩
        show (KB.d k (k + 1)).hom (transpF y) =
          (KB.iCycles (k + 1)).hom (Fcyc φ) - (KB.iCycles (k + 1)).hom (Fcyc φ')
        rw [hFdiff, hy', hiF, hiF, sub_eq_add_neg, sub_eq_add_neg, hFadd, hFneg]
    have hGindep : ∀ ψ ψ' : KB.cycles d,
        (KB.homologyπ d).hom ψ = (KB.homologyπ d).hom ψ' →
          (KCP.homologyπ d).hom (Gcyc ψ) = (KCP.homologyπ d).hom (Gcyc ψ') := by
      intro ψ ψ' h
      cases d with
      | zero =>
        have hprev : (ComplexShape.up ℕ).prev 0 = 0 :=
          ComplexShape.prev_eq_self' (ComplexShape.up ℕ) 0 (fun k h => Nat.succ_ne_zero k h)
        obtain ⟨y, hy⟩ := (KB.moduleCat_homologyπ_eq_iff hprev ψ ψ').1 h
        have hy' : (KB.d 0 0).hom y =
            (KB.iCycles 0).hom ψ - (KB.iCycles 0).hom ψ' := hy
        have hz : KB.d 0 0 = 0 := KB.shape 0 0 (by simp)
        rw [hz] at hy'
        simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at hy'
        have hi : (KB.iCycles 0).hom ψ = (KB.iCycles 0).hom ψ' := sub_eq_zero.1 hy'.symm
        have hinj := (ModuleCat.mono_iff_injective (KCP.iCycles 0)).1 inferInstance
        have hGc : Gcyc ψ = Gcyc ψ' := by
          apply hinj
          rw [hiG, hiG, hi]
        rw [hGc]
      | succ k =>
        have hprev : (ComplexShape.up ℕ).prev (k + 1) = k :=
          ComplexShape.prev_eq' (ComplexShape.up ℕ) rfl
        obtain ⟨y, hy⟩ := (KB.moduleCat_homologyπ_eq_iff hprev ψ ψ').1 h
        have hy' : (KB.d k (k + 1)).hom y =
            (KB.iCycles (k + 1)).hom ψ - (KB.iCycles (k + 1)).hom ψ' := hy
        apply (KCP.moduleCat_homologyπ_eq_iff hprev (Gcyc ψ) (Gcyc ψ')).2
        refine ⟨transpG y, ?_⟩
        show (KCP.d k (k + 1)).hom (transpG y) =
          (KCP.iCycles (k + 1)).hom (Gcyc ψ) - (KCP.iCycles (k + 1)).hom (Gcyc ψ')
        rw [hGdiff, hy', hiG, hiG, sub_eq_add_neg, sub_eq_add_neg, hGadd, hGneg]
    have hsurjCP : Function.Surjective (KCP.homologyπ d).hom :=
      (ModuleCat.epi_iff_surjective (KCP.homologyπ d)).1 inferInstance
    have hsurjKB : Function.Surjective (KB.homologyπ d).hom :=
      (ModuleCat.epi_iff_surjective (KB.homologyπ d)).1 inferInstance
    let Fhom : (KCP.homology d) →ₛₗ[(e : ℂ →+* A)] (KB.homology d) :=
      { toFun := fun x => (KB.homologyπ d).hom (Fcyc (Function.surjInv hsurjCP x))
        map_add' := by
          intro x y
          have hx := Function.surjInv_eq hsurjCP x
          have hy := Function.surjInv_eq hsurjCP y
          have hxy := Function.surjInv_eq hsurjCP (x + y)
          have hsum : (KCP.homologyπ d).hom (Function.surjInv hsurjCP (x + y)) =
              (KCP.homologyπ d).hom
                (Function.surjInv hsurjCP x + Function.surjInv hsurjCP y) := by
            rw [hxy, map_add, hx, hy]
          have hind := hFindep _ _ hsum
          rw [hind, hFcyc_add, map_add]
        map_smul' := by
          intro c x
          have hx := Function.surjInv_eq hsurjCP x
          have hcx := Function.surjInv_eq hsurjCP (c • x)
          have hrep : (KCP.homologyπ d).hom (Function.surjInv hsurjCP (c • x)) =
              (KCP.homologyπ d).hom (c • Function.surjInv hsurjCP x) := by
            rw [hcx, map_smul, hx]
          have hind := hFindep _ _ hrep
          rw [hind, hFcyc_smul, map_smul]
          rfl }
    have hFhom_apply : ∀ φ : KCP.cycles d,
        Fhom ((KCP.homologyπ d).hom φ) = (KB.homologyπ d).hom (Fcyc φ) := by
      intro φ
      exact hFindep _ _ (Function.surjInv_eq hsurjCP _)
    let Gfun : (KB.homology d) → (KCP.homology d) := fun z =>
      (KCP.homologyπ d).hom (Gcyc (Function.surjInv hsurjKB z))
    have hGfun_Fhom : ∀ x : (KCP.homology d), Gfun (Fhom x) = x := by
      intro x
      show (KCP.homologyπ d).hom (Gcyc (Function.surjInv hsurjKB (Fhom x))) = x
      have h1 : (KB.homologyπ d).hom (Function.surjInv hsurjKB (Fhom x)) =
          (KB.homologyπ d).hom (Fcyc (Function.surjInv hsurjCP x)) := by
        rw [Function.surjInv_eq hsurjKB]
        rfl
      have h2 := hGindep _ _ h1
      rw [h2]
      have h3 : (KCP.homologyπ d).hom (Gcyc (Fcyc (Function.surjInv hsurjCP x))) =
          (KCP.homologyπ d).hom (Function.surjInv hsurjCP x) := by
        apply (KCP.moduleCat_homologyπ_eq_iff rfl _ _).2
        refine ⟨0, ?_⟩
        show (KCP.d ((ComplexShape.up ℕ).prev d) d).hom
            (0 : KCP.X ((ComplexShape.up ℕ).prev d)) =
          (KCP.iCycles d).hom (Gcyc (Fcyc (Function.surjInv hsurjCP x))) -
            (KCP.iCycles d).hom (Function.surjInv hsurjCP x)
        rw [map_zero, hiG, hiF, hFG, sub_self]
      rw [h3, Function.surjInv_eq hsurjCP]
    have hFhom_Gfun : ∀ z : (KB.homology d), Fhom (Gfun z) = z := by
      intro z
      show Fhom ((KCP.homologyπ d).hom (Gcyc (Function.surjInv hsurjKB z))) = z
      rw [hFhom_apply]
      have h3 : (KB.homologyπ d).hom (Fcyc (Gcyc (Function.surjInv hsurjKB z))) =
          (KB.homologyπ d).hom (Function.surjInv hsurjKB z) := by
        apply (KB.moduleCat_homologyπ_eq_iff rfl _ _).2
        refine ⟨0, ?_⟩
        show (KB.d ((ComplexShape.up ℕ).prev d) d).hom
            (0 : KB.X ((ComplexShape.up ℕ).prev d)) =
          (KB.iCycles d).hom (Fcyc (Gcyc (Function.surjInv hsurjKB z))) -
            (KB.iCycles d).hom (Function.surjInv hsurjKB z)
        rw [map_zero, hiF, hiG, hGF, sub_self]
      rw [h3, Function.surjInv_eq hsurjKB]
    have hbij : Function.Bijective Fhom := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        rw [← hGfun_Fhom x, ← hGfun_Fhom y, hxy]
      · intro z
        exact ⟨Gfun z, hFhom_Gfun z⟩
    refine ⟨LinearEquiv.ofBijective Fhom hbij, fun φ => ⟨Fcyc φ, ?_, ?_⟩⟩
    · exact (hFhom_apply φ).symm
    · intro σ
      show TauCeti.cochainValuesEquiv A (ModuleCat.of A A) (TopCat.toSSet.obj Bn) d
            ((KB.iCycles d).hom (Fcyc φ)) σ =
          e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj Pn) d
            ((KCP.iCycles d).hom φ) (projS σ))
      rw [hiF, hFval]
  exact ⟨fun n d => (key n d).choose, fun n d φ => (key n d).choose_spec φ⟩

end HodgeAtoms
