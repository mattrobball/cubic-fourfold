module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison.ordered_complex_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.Topology.Sheaves.Cohomology.Restriction
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.sheaf_naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison.ordered_scalar_action

@[expose] public section

noncomputable section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Let `R = ℂ[x_0,x_1,x_2,x_3,x_4,x_5]` be graded by total degree, let `P = Proj(R)`, and for every integer `k` let `O_P(k)` be the quasi-coherent `O_P`-module associated to the graded `R`-module `R(k)`, where `R(k)_n = R_{n+k}`. Let `U = (U_0,...,U_5)` be the standard open cover of `P` by the affine opens `U_i = D_+(x_i)`, and for every nonempty subset `I` of `{0,...,5}` put `U_I` = the intersection of the `U_i` with `i` in `I`. Let `C^•(U,O_P(k))` be the alternating Čech complex of `O_P(k)` for `U` (in degree `q` it is the product over `(q+1)`-element subsets `I` of `O_P(k)(U_I)`, and it is zero for `q > 5`), and let `H^q(P,O_P(k))` be sheaf cohomology, the right derived functors of global sections on sheaves of abelian groups on `P`. For every integer `k` and every integer `q >= 0`, the canonical Čech-to-cohomology map from the `q`-th cohomology of `C^•(U,O_P(k))` to `H^q(P,O_P(k))` is an isomorphism of complex vector spaces. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison"]
theorem algebraic_cech_comparison (k : ℤ) (q : ℕ) :
    let gradedC := fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n
    let P : Scheme.{0} := Proj gradedC
    let p : P ⟶ Spec (CommRingCat.of ℂ) :=
      Proj.toSpecZero gradedC ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (gradedC 0)))
    letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨p⟩
    let L : P.Modules := Proj.twistingSheaf gradedC k
    let F_sh : CategoryTheory.Sheaf (Opens.grothendieckTopology P.toTopCat) AddCommGrpCat.{0} :=
      (SheafOfModules.toSheaf P.ringCatSheaf).obj L
    let U : Fin 6 → Opens P.toTopCat := fun i => Proj.basicOpen gradedC (MvPolynomial.X i)
    let hU : TopologicalSpace.IsOpenCover U :=
      proj_mvPolynomial_iSup_basicOpen_X_eq_top
    letI : Module ℂ ↑(((strictMonoCechComplexFunctor U).obj F_sh.obj).homology q) :=
      Eq.mpr (congrArg (fun C : CochainComplex AddCommGrpCat ℕ =>
        Module ℂ ↑(C.homology q)) (ordered_complex_identification k))
        (orderedCechAlgebraicHomologyModule k q)
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L q) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ P L q
    let c_ord : ↑(((strictMonoCechComplexFunctor U).obj F_sh.obj).homology q) →+
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L q :=
      (HodgeAtoms.cechToSheafCohomologyComparison P.toTopCat (Fin 6) U hU F_sh q).comp
        (HomologicalComplex.homologyMap ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj) q).hom
    ∃ e : ↑(((strictMonoCechComplexFunctor U).obj F_sh.obj).homology q) ≃ₗ[ℂ]
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L q,
      e.toAddEquiv.toAddMonoidHom = c_ord := by
  intro gradedC P p L F_sh U hU c_ord
  have hInf : ∀ J : Finset (Fin 6), (⨅ j ∈ J, U j) =
      Proj.basicOpen gradedC (∏ j ∈ J, (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ)) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp [Proj.basicOpen_one]
    | insert a s ha ih =>
      rw [Finset.iInf_insert, ih, Finset.prod_insert ha, Proj.basicOpen_mul]
  have hAff : ∀ J : Finset (Fin 6), J.Nonempty → IsAffineOpen (⨅ j ∈ J, U j) := by
    intro J hJ
    rw [hInf J]
    refine Proj.isAffineOpen_basicOpen gradedC _ (m := J.card) ?_ hJ.card_pos
    have hhom : (∏ j ∈ J, (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ)).IsHomogeneous
        (∑ _j ∈ J, 1) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ => MvPolynomial.isHomogeneous_X ℂ j
    simpa [gradedC, MvPolynomial.mem_homogeneousSubmodule] using hhom
  have hAcyclic : ∀ J : Finset (Fin 6), J.Nonempty → ∀ n : ℕ, 0 < n →
      Subsingleton (CategoryTheory.Sheaf.H ((⨅ j ∈ J, U j).sheafRestrict.obj F_sh) n) := by
    intro J hJ n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hV : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOn L (m + 1)
        (⨅ j ∈ J, U j)) :=
      AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen
        L (hAff J hJ) m
    exact ((TopologicalSpace.Opens.cohomologyPresheafObjIsoSheafRestrictH
      (⨅ j ∈ J, U j) F_sh (m + 1)).symm.addCommGroupIsoToAddEquiv).toEquiv.subsingleton
  have hBij : Function.Bijective c_ord := by
    have hc := acyclic_cover_comparison_isomorphism P.toTopCat (Fin 6) U hU F_sh hAcyclic q
    have hIso : IsIso (HomologicalComplex.homologyMap
        ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj) q) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
    have hH : Function.Bijective (HomologicalComplex.homologyMap
        ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj) q).hom :=
      (ConcreteCategory.isIso_iff_bijective _).1 hIso
    exact hc.comp hH
  letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨p⟩
  letI mS : Module ℂ ↑(((strictMonoCechComplexFunctor U).obj F_sh.obj).homology q) :=
    Eq.mpr (congrArg (fun C : CochainComplex AddCommGrpCat ℕ =>
      Module ℂ ↑(C.homology q)) (ordered_complex_identification k))
      (orderedCechAlgebraicHomologyModule k q)
  letI mT : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L q) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ P L q
  have hLin : ∀ (r : ℂ) (x : ↑(((strictMonoCechComplexFunctor U).obj F_sh.obj).homology q)),
      c_ord (r • x) = r • c_ord x := by
    intro r x
    have hx := ordered_scalar_action k q r x
    let m := (SheafOfModules.toSheaf P.ringCatSheaf).map
      (L.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ P r))
    have hnat : HomologicalComplex.homologyMap ((strictMonoCechComplexFunctor U).map m.hom) q ≫
        HomologicalComplex.homologyMap
          ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj) q =
        HomologicalComplex.homologyMap
          ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj) q ≫
        HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor U).map m.hom) q := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        (TauCeti.CategoryTheory.fromStrictMonoCechComplex U).naturality]
    calc c_ord (r • x)
        = cechToSheafCohomologyComparison P.toTopCat (Fin 6) U hU F_sh q
            ((HomologicalComplex.homologyMap
              ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj) q).hom
              ((HomologicalComplex.homologyMap
                ((strictMonoCechComplexFunctor U).map m.hom) q).hom x)) := by
          simp only [c_ord, AddMonoidHom.comp_apply]
          exact congrArg _ (congrArg _ hx)
      _ = cechToSheafCohomologyComparison P.toTopCat (Fin 6) U hU F_sh q
            ((HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor U).map m.hom) q).hom
              ((HomologicalComplex.homologyMap
                ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj) q).hom x)) :=
          congrArg _ (ConcreteCategory.congr_hom hnat x)
      _ = CategoryTheory.Sheaf.H.map m q (c_ord x) :=
          (cechToSheafCohomologyComparison_sheaf_naturality P.toTopCat (Fin 6) U hU m q _).symm
      _ = r • c_ord x := by
          rw [AlgebraicGeometry.Scheme.Modules.base_smul_cohomology,
            AlgebraicGeometry.Scheme.Modules.cohomology_smul]
          rfl
  exact ⟨LinearEquiv.ofBijective
    { toFun := c_ord, map_add' := c_ord.map_add, map_smul' := hLin } hBij, by ext x; rfl⟩

end HodgeAtoms
end
