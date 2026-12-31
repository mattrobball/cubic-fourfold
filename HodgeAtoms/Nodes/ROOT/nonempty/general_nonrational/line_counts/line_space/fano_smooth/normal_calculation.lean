module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.fano_graph_form_section_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.fano_graph_first_order_cubic_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.linear_independent_cotangent_of_dual_number_tests
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory

namespace HodgeAtoms

/-- Normal-sequence calculation for the cubic section: at every closed point of the Fano
scheme `F₁(X)` in `Gr(2, V)`, the four local equations of `σ` in a local frame of
`Sym³(S∨)` have linearly independent differentials in `m_{G,x} / m_{G,x}²` at `x` on `G`
(rank-four Jacobian). The four binary quadrics from the partial derivatives of `F` in a
basis of `W⊥` along the line are basepoint-free because `X` is smooth along the line, so by
`normalUnobstructed` their multiples by linear forms span the binary cubics, and the normal
sequence of the line in `X` then gives the Jacobian at `x`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation"]
theorem fano_normal_calculation
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Module.Dual ℂ V) 3)
    (hF0 : F ≠ 0)
    (b : Module.Basis (Fin 6) ℂ V)
    (Fpoly : MvPolynomial (Fin 6) ℂ)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F)
    (hFpoly0 : Fpoly ≠ 0)
    (hhom : Fpoly ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» Fpoly hFpoly0 hhom).1.hom)
    (X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hX : X = («def.cubic_fourfold» Fpoly hFpoly0 hhom hSmooth).2.1) :
    letI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
    let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
    let S :=
      Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle ℂ V (by omega)
    let hS : Scheme.Modules.isFiniteLocallyFree G S := by
      dsimp only [S, Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle]
      exact (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
        ℂ V (by omega) _ (fun _ => rfl)).choose_spec.1.choose
    let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf G := ⟨S, hS⟩
    let B := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower G 3).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)
    let structureMap := Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2)
    let inc : S ⟶ (Scheme.Modules.pullback structureMap).obj
        (tilde (ModuleCat.of (CommRingCat.of ℂ) V)) :=
      SheafOfModules.Submodule.ι _
    let σ : SheafOfModules.unit G.ringCatSheaf ⟶ B.obj :=
      formSection structureMap V S inc 3 F hF ≫
        eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj 3
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)).symm
    let rankFour : ∀ x : G,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨B.obj, B.property⟩ x = 4 := by
      intro x
      have hC : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank G 2 E :=
        (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
          ℂ V (by omega) _ (fun _ => rfl)).choose_spec.1.choose_spec
      have hEB : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank E x = 2 :=
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff E 2).mp hC x
      obtain ⟨U, hx, σ, hσ, hI⟩ := E.exists_generatingSections x
      have hσI : Nat.card σ.I = 2 := by
        rw [← E.rank_apply_eq_natCard hx σ]; exact hEB
      let e : SheafOfModules.free (R := G.ringCatSheaf.over U) σ.I ≅ E.obj.over U := {
        hom := σ.π
        inv := @CategoryTheory.inv _ _ _ _ σ.π hσ
        hom_inv_id := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ σ.π hσ
        inv_hom_id := @CategoryTheory.IsIso.inv_hom_id _ _ _ _ σ.π hσ }
      let _ : MonoidalCategory (SheafOfModules (G.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalCategory (G.sheaf.over U)
      let _ : MonoidalClosed (SheafOfModules (G.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalClosed (G.sheaf.over U)
      let h : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E).obj.over U ≅ SheafOfModules.free
          (R := G.ringCatSheaf.over U) σ.I :=
        (SheafOfModules.overDualIso G.sheaf U E.obj) ≪≫
          ((CategoryTheory.MonoidalClosed.internalHom).mapIso e.op).app
            (SheafOfModules.unit (G.ringCatSheaf.over U)) ≪≫
          TauCeti.SheafOfModules.dualFreeIso (R := G.sheaf.over U) σ.I
      let τ := SheafOfModules.GeneratingSections.equivOfIso h.symm
        (SheafOfModules.free.generatingSections (R := G.ringCatSheaf.over U) σ.I)
      have hτ : IsIso τ.π :=
        SheafOfModules.GeneratingSections.isIso_equivOfIso_π h.symm _
      have hdual : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E) x = 2 := by
        rw [(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E).rank_apply_eq_natCard hx τ,
          SheafOfModules.GeneratingSections.equivOfIso_apply_I,
          SheafOfModules.free.generatingSections_I]; exact hσI
      have hB : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨B.obj, B.property⟩ x =
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E).rank x).multichoose 3 :=
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_symmetricPower_apply 3 (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E) x
      rw [hB, hdual, Nat.multichoose_two]
    ∀ x : G,
      IsClosed ({x} : Set G) →
      (∀ (b : Module.Basis (Fin 4) (G.presheaf.stalk x) (B.obj.presheaf.stalk x)),
        ∀ i : Fin 4, IsLocalRing.residue (G.presheaf.stalk x)
          (b.repr (B.obj.presheaf.germ ⊤ x (by simp)
            ((Scheme.Modules.unitHomEquivTop B.obj) σ)) i) = 0) →
      ∃ (b : Module.Basis (Fin 4) (G.presheaf.stalk x) (B.obj.presheaf.stalk x)),
        ∃ h : ∀ i : Fin 4, b.repr (B.obj.presheaf.germ ⊤ x (by simp)
            ((Scheme.Modules.unitHomEquivTop B.obj) σ)) i ∈
              IsLocalRing.maximalIdeal (G.presheaf.stalk x),
        LinearIndependent (IsLocalRing.ResidueField (G.presheaf.stalk x))
          (fun i => (IsLocalRing.maximalIdeal (G.presheaf.stalk x)).toCotangent
            ⟨b.repr (B.obj.presheaf.germ ⊤ x (by simp)
              ((Scheme.Modules.unitHomEquivTop B.obj) σ)) i, h i⟩) := by
  intro G S hS E B structureMap inc σ rankFour x hx hzero
  classical
  let germ := B.obj.presheaf.germ ⊤ x (by simp)
    (Scheme.Modules.unitHomEquivTop B.obj σ)
  obtain ⟨e, a, frame, residueEquiv, hrestriction, hcoeff⟩ :=
    fano_graph_form_section_coefficients hV F hF b Fpoly hFpoly
      x (by simp) germ hx rfl hzero
  have hmem (i : Fin 4) : frame.repr germ i ∈
      IsLocalRing.maximalIdeal (G.presheaf.stalk x) :=
    (IsLocalRing.residue_eq_zero_iff _).mp (hzero frame i)
  refine ⟨frame, hmem, ?_⟩
  apply linear_independent_cotangent_of_dual_number_tests residueEquiv
    (fun i => frame.repr germ i) hmem
  have hhomF : Fpoly.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
  have hgradient (v : Fin 6 → ℂ) (hv : v ≠ 0) (hzeroF : MvPolynomial.eval v Fpoly = 0) :
      ∃ k, MvPolynomial.eval v (MvPolynomial.pderiv k Fpoly) ≠ 0 := by
    obtain ⟨j, hvj, chart, i, hi⟩ :=
      «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian»
        Fpoly hFpoly0 hhom hSmooth v hv hzeroF
    let g (k : Fin 6) : MvPolynomial (Fin 5) ℂ :=
      if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (chart.symm ⟨k, hk⟩)
    let a (k : Fin 5) : ℂ := v (chart k).1 / v j
    have hsub : (MvPolynomial.aeval a).comp (MvPolynomial.aeval g) =
        MvPolynomial.aeval (fun k => (v j)⁻¹ * v k) := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      by_cases hk : k = j
      · subst k
        simp [g, inv_mul_cancel₀ hvj]
      · simp [g, hk, a, div_eq_inv_mul]
    by_contra! hvanish
    have hderiv (k : Fin 6) : MvPolynomial.eval a
        (MvPolynomial.aeval g (MvPolynomial.pderiv k Fpoly)) = 0 := by
      change ((MvPolynomial.aeval a).comp (MvPolynomial.aeval g))
        (MvPolynomial.pderiv k Fpoly) = 0
      rw [hsub]
      change MvPolynomial.eval ((v j)⁻¹ • v) (MvPolynomial.pderiv k Fpoly) = 0
      have hd : (MvPolynomial.pderiv k Fpoly).IsHomogeneous 2 := hhomF.pderiv
      rw [hd.eval_smul, hvanish k, mul_zero]
    apply hi
    change MvPolynomial.eval a (MvPolynomial.pderiv i (MvPolynomial.aeval g Fpoly)) = 0
    rw [MvPolynomial.pderiv_aeval, map_sum]
    simp only [map_mul, hderiv, zero_mul, Finset.sum_const_zero]
  have hspan := fano_graph_first_order_cubic_span Fpoly hhomF hgradient e a hrestriction
  let d (j : Fin 4) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 (3 - j.val) + Finsupp.single 1 j.val
  have hd (j : Fin 4) : (d j).degree = 3 := by
    simp only [d, map_add, Finsupp.degree_single]
    omega
  have hd_inj : Function.Injective d := by
    intro i j hij
    apply Fin.ext
    simpa [d, Finsupp.add_apply, Finsupp.single_apply] using
      congrArg (fun m : Fin 2 →₀ ℕ => m 1) hij
  intro i
  obtain ⟨w, hw⟩ := hspan (MvPolynomial.monomial (d i) 1)
    (MvPolynomial.isHomogeneous_monomial 1 (hd i))
  obtain ⟨φ, hφ, hφcoeff⟩ := hcoeff w
  refine ⟨φ, hφ, fun j => ?_⟩
  rw [hφcoeff j, hw, MvPolynomial.coeff_monomial]
  by_cases hij : i = j
  · subst j
    simp [d]
  · have hne : d i ≠ d j := fun h => hij (hd_inj h)
    simpa only [d] using (show (if d i = d j then (1 : ℂ) else 0) =
      if i = j then 1 else 0 by simp [hne, hij])

end HodgeAtoms
