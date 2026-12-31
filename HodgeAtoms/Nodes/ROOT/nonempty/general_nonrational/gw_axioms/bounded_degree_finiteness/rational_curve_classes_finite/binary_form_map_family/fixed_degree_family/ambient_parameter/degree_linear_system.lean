module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- On TauCeti's projective line over a field, the twisting sheaf in degree `d` exists and its
global sections are spanned by `d + 1` binary monomials. -/
private theorem binaryFormDegreeLinearSystem_projectiveLine (k : Type u) [Field k] (d : ℕ) :
    let P := TauCeti.AlgebraicGeometry.projectiveLine k
    let scalars := Scheme.Modules.baseRingToGlobalSections k P
    ∃ (L₀ : InvertibleSheaf P) (b : Fin (d + 1) → Γ(L₀.obj, ⊤)),
      (∀ L : InvertibleSheaf P, L.eulerDegree k = (d : ℤ) → Nonempty (L.obj ≅ L₀.obj)) ∧
      ∀ s : Γ(L₀.obj, ⊤), ∃ c : Fin (d + 1) → k,
        s = ∑ j, scalars (c j) • b j := by
  show ∃ (L₀ : InvertibleSheaf (TauCeti.AlgebraicGeometry.projectiveLine k))
      (b : Fin (d + 1) → Γ(L₀.obj, ⊤)),
    (∀ L : InvertibleSheaf (TauCeti.AlgebraicGeometry.projectiveLine k),
      L.eulerDegree k = (d : ℤ) → Nonempty (L.obj ≅ L₀.obj)) ∧
    ∀ s : Γ(L₀.obj, ⊤), ∃ c : Fin (d + 1) → k,
      s = ∑ j, Scheme.Modules.baseRingToGlobalSections k
        (TauCeti.AlgebraicGeometry.projectiveLine k) (c j) • b j
  let L₀ : InvertibleSheaf (TauCeti.AlgebraicGeometry.projectiveLine k) :=
    ObjectProperty.FullSubcategory.mk
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (d : ℤ))
      inferInstance
  let B0 := TauCeti.SymmetricAlgebra.cohomologyZeroTwistingSheafBasis d (Pi.basisFun k (Fin 2))
  let B1 := B0.map (Scheme.Modules.cohomologyZeroBaseLinearEquiv k
    (TauCeti.AlgebraicGeometry.projectiveLine k)
    (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (d : ℤ)))
  let ecard : Sym (Fin 2) d ≃ Fin (d + 1) :=
    Fintype.equivFinOfCardEq (by
      rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_two])
  let B := B1.reindex ecard
  refine ⟨L₀, fun j => B j, ?_, ?_⟩
  · intro L hL
    exact (TauCeti.AlgebraicGeometry.projectiveLine.nonempty_iso_twistingSheaf_iff k L (d : ℤ)).mpr hL
  · intro s
    refine ⟨fun j => B.repr s j, ?_⟩
    calc s = ∑ j, B.repr s j • B j := (B.sum_repr s).symm
      _ = ∑ j, Scheme.Modules.baseRingToGlobalSections k
            (TauCeti.AlgebraicGeometry.projectiveLine k) (B.repr s j) • B j :=
          Finset.sum_congr rfl fun j _ =>
            Scheme.Modules.base_smul_globalSections k _ _ (B.repr s j) (B j)

/-- TauCeti's projective line over a field is isomorphic, over the field's spectrum, to
HodgeConjecture's projective line. -/
private theorem projectiveLineIsoProjectiveSpaceOverField (k : Type u) [Field k] :
    ∃ e : TauCeti.AlgebraicGeometry.projectiveLine k ≅ ℙ(Fin 2; Spec (.of k)),
      e.hom ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of k)) =
        TauCeti.AlgebraicGeometry.projectiveLine k ↘ Spec (.of k) := by
  have h : CategoryTheory.IsPullback
      (TauCeti.AlgebraicGeometry.projectiveLine k ↘ Spec (.of k))
      (TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection (ULift.{u} ℤ) k ≫
        (HodgeAtoms.basisProjComparison (ULift.{u} ℤ) (Fin 2 → ULift.{u} ℤ) (Fin 2)
          (Pi.basisFun (ULift.{u} ℤ) (Fin 2))).inv)
      (CategoryTheory.Limits.terminal.from (Spec (.of k)))
      (CategoryTheory.Limits.terminal.from
        (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)))) :=
    (TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection
      (ULift.{u} ℤ) k).flip.of_iso (Iso.refl _) (Iso.refl _)
      (HodgeAtoms.basisProjComparison (ULift.{u} ℤ) (Fin 2 → ULift.{u} ℤ) (Fin 2)
        (Pi.basisFun (ULift.{u} ℤ) (Fin 2))).symm
      (AlgebraicGeometry.specULiftZIsTerminal.uniqueUpToIso
        CategoryTheory.Limits.terminalIsTerminal)
      (by simp) (by simp)
      (CategoryTheory.Limits.terminalIsTerminal.hom_ext _ _)
      (CategoryTheory.Limits.terminalIsTerminal.hom_ext _ _)
  exact ⟨h.isoPullback, h.isoPullback_hom_fst⟩

/-- On the projective line over a field `k`, the degree determines the line bundle, and the
sections in nonnegative degree are spanned by the binary monomials of that degree. -/
@[blueprint "binary_form_degree_linear_system"]
theorem binaryFormDegreeLinearSystem (k : Type u) [Field k] (d : ℕ) :
    let S := Spec (.of k)
    let X := ℙ(Fin 2; S)
    let p := ProjectiveSpace.toBase (Fin 2) S
    letI : X.Over S := ⟨p⟩
    let scalars := Scheme.Modules.baseRingToGlobalSections k X
    ∃ (L₀ : InvertibleSheaf X) (b : Fin (d + 1) → Γ(L₀.obj, ⊤)),
      (∀ L : InvertibleSheaf X, L.eulerDegree k = (d : ℤ) → Nonempty (L.obj ≅ L₀.obj)) ∧
      ∀ s : Γ(L₀.obj, ⊤), ∃ c : Fin (d + 1) → k,
        s = ∑ j, scalars (c j) • b j := by
  letI : (ℙ(Fin 2; Spec (.of k))).Over (Spec (.of k)) :=
    ⟨ProjectiveSpace.toBase (Fin 2) (Spec (.of k))⟩
  show ∃ (L₀ : InvertibleSheaf ℙ(Fin 2; Spec (.of k))) (b : Fin (d + 1) → Γ(L₀.obj, ⊤)),
    (∀ L : InvertibleSheaf ℙ(Fin 2; Spec (.of k)),
      L.eulerDegree k = (d : ℤ) → Nonempty (L.obj ≅ L₀.obj)) ∧
    ∀ s : Γ(L₀.obj, ⊤), ∃ c : Fin (d + 1) → k,
      s = ∑ j, Scheme.Modules.baseRingToGlobalSections k ℙ(Fin 2; Spec (.of k)) (c j) • b j
  obtain ⟨e, he⟩ := projectiveLineIsoProjectiveSpaceOverField k
  obtain ⟨T, bP, hclassP, hspanP⟩ := binaryFormDegreeLinearSystem_projectiveLine k d
  have he' : e.hom ≫ (ℙ(Fin 2; Spec (.of k)) ↘ Spec (.of k)) =
      TauCeti.AlgebraicGeometry.projectiveLine k ↘ Spec (.of k) := he
  haveI : Scheme.Hom.IsOver e.inv (Spec (.of k)) :=
    ⟨by rw [← he', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]⟩
  let Φ : Γ((((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj T).obj), ⊤) ≃ₗ[k]
      Γ(T.obj, ⊤) :=
    ((Scheme.Modules.cohomologyZeroBaseLinearEquiv k ℙ(Fin 2; Spec (.of k))
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj T).obj)).symm.trans
      (Scheme.Hom.cohomologyPullbackBaseLinearEquivOfIsIso e.inv k T.obj 0)).trans
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv k
        (TauCeti.AlgebraicGeometry.projectiveLine k) T.obj)
  refine ⟨(TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj T,
    fun j => Φ.symm (bP j), ?_, ?_⟩
  · intro L hL
    have hdeg : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj L).eulerDegree k =
        (d : ℤ) := by
      have h2 := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso
        (k := k) e.hom he' (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk, hL] at h2
      exact h2
    obtain ⟨α⟩ := hclassP _ hdeg
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff]
    have key : TauCeti.AlgebraicGeometry.LineBundleClass.pullback e.hom
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback e.hom
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj T)) := by
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk e.inv T,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, Iso.hom_inv_id,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
      exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr ⟨α⟩
    have happ := congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback e.inv) key
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, Iso.inv_hom_id,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, Iso.inv_hom_id,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id] at happ
    exact happ
  · intro s
    obtain ⟨c, hc⟩ := hspanP (Φ s)
    refine ⟨c, ?_⟩
    have hc' : Φ s = ∑ j, c j • bP j := by
      rw [hc]
      exact Finset.sum_congr rfl fun j _ =>
        (Scheme.Modules.base_smul_globalSections k _ _ (c j) (bP j)).symm
    calc s = Φ.symm (Φ s) := (Φ.symm_apply_apply s).symm
      _ = Φ.symm (∑ j, c j • bP j) := by rw [hc']
      _ = ∑ j, c j • Φ.symm (bP j) := by simp only [map_sum, map_smul]
      _ = ∑ j, Scheme.Modules.baseRingToGlobalSections k ℙ(Fin 2; Spec (.of k)) (c j) •
            Φ.symm (bP j) :=
          Finset.sum_congr rfl fun j _ =>
            Scheme.Modules.base_smul_globalSections k _ _ (c j) (Φ.symm (bP j))

end HodgeAtoms
