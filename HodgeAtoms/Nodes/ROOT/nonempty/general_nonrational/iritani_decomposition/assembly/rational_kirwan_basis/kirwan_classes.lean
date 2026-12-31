module

public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import Other.AlgebraicTopology.Singular.CohomologyZero

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.rational_kirwan_basis.degreewise_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.rational_kirwan_basis.complexified_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.rational_kirwan_basis.iso_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_link.component_formulas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_link.kirwan_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.total_q_bijection_from_degreewise
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeConjecture.Mathlib.Topology.KrullDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.HomologyZeroNaturality
import TauCeti.LinearAlgebra.Basis.Pi
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
import SymplecticGeometry.Algebra.GradedMonoid

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

set_option quotPrecheck false
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
local notation "Blowup[" X "," I "," r "," hr "," hcodim "]" =>
  smoothCenterBlowupVariety X I r hr hcodim
local notation "HRat[" Y "]" =>
  ⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) n

/-- For suitable bases of the cohomology of the base and of the center, the Kirwan classes of the
blowup are the complexifications of the members of a homogeneous rational basis, and one of them
is the unit. -/
theorem exists_rational_kirwanClasses_basis
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
      projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir) :
    ∃ (ιX ιZ : ℕ → Type)
      (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
      (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
      (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
        (TopCat.of (ComplexPoint X.over)))
      (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
        (TopCat.of (ComplexPoint Center[X.over,I])))
      (χ : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℚ (⨁ n : ℕ,
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint
          (smoothCenterBlowupVariety X I r hr hcodim).over)) n))
      (k₀ : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)),
      Finite (Σ q, ιX q) ∧ Finite (Σ q, ιZ q) ∧
      (∀ i, (eulerBettiComparison (smoothCenterBlowupVariety X I r hr hcodim)).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint
          (smoothCenterBlowupVariety X I r hr hcodim).over))).symm
            (finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ hOneX hOneZ i)) =
          1 ⊗ₜ[ℚ] χ i) ∧
      (∀ i, ∃ a, χ i = DirectSum.of _
        (Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) i) a) ∧
      χ k₀ = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))) := by
  classical
  let n : ℕ := TopologicalSpace.dim X.over.left
  haveI hn : SmoothOfRelativeDimension n X.over.hom := by
    dsimp only [n]
    exact SmoothOfRelativeDimension.of_isIntegral X.over.hom
  let dZ : ℕ := TopologicalSpace.dim I.subscheme
  haveI hZsm : SmoothOfRelativeDimension dZ (I.subschemeι ≫ X.over.hom) := by
    dsimp only [dZ]
    exact SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  have hdim_eq : n = dZ + r := by
    let : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.over.hom)
    obtain ⟨z0⟩ := (inferInstance : Nonempty I.subscheme)
    obtain ⟨z, hzClosed, -, -⟩ :=
      exists_isClosed_singleton_mem_specializes isClosed_univ (Set.mem_univ z0)
    have hzXClosed : IsClosed ({I.subschemeι z} : Set X.over.left) := by
      have hcm := I.subschemeι.isClosedMap _ hzClosed
      simpa [Set.image_singleton] using hcm
    have hcz : Order.coheight z = (dZ : ℕ∞) :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := I.subschemeι ≫ X.over.hom) (d := dZ) z hzClosed
    have hcX : Order.coheight (I.subschemeι z) = (n : ℕ∞) :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := X.over.hom) (d := n) (I.subschemeι z) hzXClosed
    obtain ⟨m, hm, hmr⟩ := hcodim z
    have hmdZ : m = dZ := by exact_mod_cast hm.trans hcz
    have hmdX : m + r = n := by exact_mod_cast hmr.trans hcX
    omega
  have hrn : r ≤ n := by omega
  have hdimZsub : n - r = dZ := by omega
  haveI hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom) := by
    rw [hdimZsub]
    exact hZsm
  let Z : SmoothProjectiveComplexVariety := (masterCenterNormalData X I r hr hcodim).1
  let eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom) :=
    (masterCenterNormalData X I r hr hcodim).2.1
  obtain ⟨ιX, βX, i0X, hβX0, hfinX⟩ := exists_degreewise_rational_basis X
  obtain ⟨bX, hOneX0, hβXcomplex⟩ :=
    exists_complexified_degreewise_basis X βX i0X hβX0
  obtain ⟨ιZ, βZ, i0Z, hβZ0, hfinZ⟩ := exists_degreewise_rational_basis Z
  obtain ⟨bZ0, hOneZ0, hβZcomplex⟩ :=
    exists_complexified_degreewise_basis Z βZ i0Z hβZ0
  obtain ⟨bZ, hOneZunit, hbZpul⟩ :=
    exists_degreewise_basis_pullback_iso eZ bZ0 i0Z hOneZ0
  have hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint X.over)) := ⟨i0X, hOneX0⟩
  have hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint Center[X.over,I])) := ⟨i0Z, hOneZunit⟩
  let TC : TopCat := TopCat.of (ComplexPoint Center[X.over,I])
  let TZ : TopCat := TopCat.of (ComplexPoint Z.over)
  let hInv : TC ⟶ TZ := TopCat.ofHom (Point.continuousMap eZ.inv)
  let hHom : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap eZ.hom)
  have hInvHom : hInv ≫ hHom = 𝟙 TC := by
    have hcont : (Point.continuousMap eZ.hom).comp (Point.continuousMap eZ.inv) =
        ContinuousMap.id (ComplexPoint Center[X.over,I]) := by
      ext z
      show Over.Hom.left ((z ≫ eZ.inv) ≫ eZ.hom) = Over.Hom.left z
      rw [Category.assoc, eZ.inv_hom_id, Category.comp_id]
    dsimp [hInv, hHom]
    rw [← TopCat.ofHom_comp, hcont, TopCat.ofHom_id]
    rfl
  have hHomInv : hHom ≫ hInv = 𝟙 TZ := by
    have hcont : (Point.continuousMap eZ.inv).comp (Point.continuousMap eZ.hom) =
        ContinuousMap.id (ComplexPoint Z.over) := by
      ext z
      show Over.Hom.left ((z ≫ eZ.hom) ≫ eZ.inv) = Over.Hom.left z
      rw [Category.assoc, eZ.hom_inv_id, Category.comp_id]
    dsimp [hHom, hInv]
    rw [← TopCat.ofHom_comp, hcont, TopCat.ofHom_id]
  let toZO : HRat[Z.over] →ₗ[ℚ] HRat[Center[X.over,I]] := DirectSum.lmap fun k =>
    Singular.cohomologyMap ℚ k hInv
  let back : HRat[Center[X.over,I]] →ₗ[ℚ] HRat[Z.over] := DirectSum.lmap fun k =>
    Singular.cohomologyMap ℚ k hHom
  have htoZO_back : toZO.comp back = LinearMap.id := by
    apply LinearMap.ext
    intro x
    refine DFinsupp.ext fun k => ?_
    change Singular.cohomologyMap ℚ k hInv (Singular.cohomologyMap ℚ k hHom (x k)) = x k
    have hc := Singular.cohomologyMap_comp ℚ k hInv hHom
    rw [hInvHom, Singular.cohomologyMap_id] at hc
    exact (LinearMap.congr_fun hc (x k)).symm
  have hback_toZO : back.comp toZO = LinearMap.id := by
    apply LinearMap.ext
    intro x
    refine DFinsupp.ext fun k => ?_
    change Singular.cohomologyMap ℚ k hHom (Singular.cohomologyMap ℚ k hInv (x k)) = x k
    have hc := Singular.cohomologyMap_comp ℚ k hHom hInv
    rw [hHomInv, Singular.cohomologyMap_id] at hc
    exact (LinearMap.congr_fun hc (x k)).symm
  let toZOEquiv : HRat[Z.over] ≃ₗ[ℚ] HRat[Center[X.over,I]] :=
    LinearEquiv.ofLinearMap toZO back htoZO_back hback_toZO
  haveI : Finite (Σ q, ιZ q) := hfinZ
  let bXsum : Module.Basis (Σ q, ιX q) ℚ HRat[X.over] := DFinsupp.basis βX
  let bZsum : Module.Basis (Σ q, ιZ q) ℚ HRat[Z.over] := DFinsupp.basis βZ
  have hbXsum : ∀ (q : ℕ) (a : ιX q),
      bXsum ⟨q, a⟩ =
        DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n) q (βX q a) := by
    intro q a
    change (DFinsupp.basis βX) ⟨q, a⟩ = _
    rw [DFinsupp.basis_apply (R := ℚ) βX ⟨q, a⟩]
    simpa only [DirectSum.lof_eq_of] using
      DirectSum.single_eq_lof ℚ
        (M := fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n) q (βX q a)
  have hbZsum : ∀ (q : ℕ) (a : ιZ q),
      bZsum ⟨q, a⟩ =
        DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a) := by
    intro q a
    change (DFinsupp.basis βZ) ⟨q, a⟩ = _
    rw [DFinsupp.basis_apply (R := ℚ) βZ ⟨q, a⟩]
    simpa only [DirectSum.lof_eq_of] using
      DirectSum.single_eq_lof ℚ
        (M := fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a)
  let bZcSum : Module.Basis (Σ q, ιZ q) ℚ HRat[Center[X.over,I]] := bZsum.map toZOEquiv
  have hbZcsum : ∀ (q : ℕ) (a : ιZ q),
      bZcSum ⟨q, a⟩ =
        toZO (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a)) := by
    intro q a
    change (bZsum.map toZOEquiv) ⟨q, a⟩ = _
    rw [Module.Basis.map_apply, hbZsum q a]
    rfl
  let bZcPi : Module.Basis (Fin (r - 1) × (Σ q, ιZ q)) ℚ
      (Fin (r - 1) → HRat[Center[X.over,I]]) :=
    Module.Basis.ofEquivFun (bZcSum.piEquivFun (Fin (r - 1)))
  let σZ : Fin (r - 1) × (Σ q, ιZ q) ≃ (Σ q, Fin (r - 1) × ιZ q) :=
    { toFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
      invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
      left_inv := fun p => by rcases p with ⟨l, ⟨d, i⟩⟩; rfl
      right_inv := fun p => by rcases p with ⟨d, l, i⟩; rfl }
  let bZcPi' : Module.Basis (Σ q, Fin (r - 1) × ιZ q) ℚ
      (Fin (r - 1) → HRat[Center[X.over,I]]) := bZcPi.reindex σZ
  have hbZcPi' : ∀ (q : ℕ) (l : Fin (r - 1)) (a : ιZ q),
      bZcPi' ⟨q, l, a⟩ = Pi.single l (bZcSum ⟨q, a⟩) := by
    intro q l a
    change (bZcPi.reindex σZ) ⟨q, l, a⟩ = _
    rw [Module.Basis.reindex_apply]
    have hsym : σZ.symm ⟨q, l, a⟩ = (l, ⟨q, a⟩) := rfl
    rw [hsym]
    funext l'
    change (Module.Basis.ofEquivFun (bZcSum.piEquivFun (Fin (r - 1))))
      (l, ⟨q, a⟩) l' = _
    rw [Module.Basis.coe_ofEquivFun]
    by_cases hl : l' = l
    · subst hl
      rw [Pi.single_eq_same]
      show (bZcSum.piEquivFun (Fin (r - 1))).symm (Pi.single (l', ⟨q, a⟩) 1) l' = bZcSum ⟨q, a⟩
      apply bZcSum.repr.injective
      apply Finsupp.ext
      intro j
      rw [Module.Basis.repr_piEquivFun_symm_apply, Module.Basis.repr_self_apply]
      simp [Pi.single_apply, eq_comm]
    · rw [Pi.single_eq_of_ne hl]
      show (bZcSum.piEquivFun (Fin (r - 1))).symm (Pi.single (l, ⟨q, a⟩) 1) l' = 0
      apply bZcSum.repr.injective
      rw [map_zero]
      apply Finsupp.ext
      intro j
      rw [Module.Basis.repr_piEquivFun_symm_apply]
      simp [Pi.single_apply, Prod.mk.injEq, hl]
  let bSrcD : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℚ
      (HRat[X.over] × (Fin (r - 1) → HRat[Center[X.over,I]])) := bXsum.prod bZcPi'
  have : AlgebraicGeometry.IsIntegral X.scheme := X.isIntegral
  have : IsProjective X.over.hom := X.projective
  have : IrreducibleSpace X.scheme :=
    ((isIntegral_iff_irreducibleSpace_and_isReduced X.scheme).mp X.isIntegral).1
  have : IrreducibleSpace I.subscheme :=
    ((isIntegral_iff_irreducibleSpace_and_isReduced I.subscheme).mp inferInstance).1
  have hx : topologicalKrullDim X.scheme = (n : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_krullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := X.over.hom) (d := n)
  have hz : topologicalKrullDim I.subscheme = ((n - r : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_krullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex
      (f := I.subschemeι ≫ X.over.hom) (d := n - r)
  have hcodimTop : topologicalKrullDim X.over.left = topologicalKrullDim I.subscheme + r := by
    change topologicalKrullDim X.scheme = _
    rw [hx, hz]
    exact_mod_cast (Nat.sub_add_cancel hrn).symm
  have hdecBij : Function.Bijective (blowupDecompositionMap X.over.hom n r I hr hrn) :=
    blowupDecompositionMap_bijective X.over.hom n r I hr hrn hcodimTop
  let dec := blowupDecompositionMap X.over.hom n r I hr hrn
  let decEquiv : (HRat[X.over] × (Fin (r - 1) → HRat[Center[X.over,I]])) ≃ₗ[ℚ]
      HRat[(Blowup[X, I, r, hr, hcodim]).over] :=
    LinearEquiv.ofBijective dec hdecBij
  let F := blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn
  let χ : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℚ
      HRat[(Blowup[X, I, r, hr, hcodim]).over] := bSrcD.map decEquiv
  have hχ_apply : ∀ i : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q),
      χ i = dec (bSrcD i) := by
    intro i
    change (bSrcD.map decEquiv) i = dec (bSrcD i)
    rw [Module.Basis.map_apply]
    exact LinearEquiv.ofBijective_apply (f := dec) (hf := hdecBij) (bSrcD i)
  have hχ_inl : ∀ (q : ℕ) (a : ιX q),
      χ (Sum.inl (⟨q, a⟩ : Σ q, ιX q)) =
        F.1 (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n) q (βX q a)) := by
    intro q a
    rw [hχ_apply]
    have hD : bSrcD (Sum.inl (⟨q, a⟩ : Σ q, ιX q)) =
        (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n) q (βX q a), 0) := by
      refine Prod.ext ?_ ?_
      · rw [Module.Basis.prod_apply_inl_fst, hbXsum q a]
      · rw [Module.Basis.prod_apply_inl_snd]
    rw [hD]
    have hFfst := blowupDecompositionComponents_fst_eq X Z I eZ r hr hcodim n hn hnZ hrn
    rw [hFfst]
    rfl
  have hDnr : ∀ (q : ℕ) (l : Fin (r - 1)) (a : ιZ q),
      bSrcD (Sum.inr (⟨q, l, a⟩ : Σ q, Fin (r - 1) × ιZ q)) =
        (0, Pi.single l (toZO (DirectSum.of
          (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a)))) := by
    intro q l a
    refine Prod.ext ?_ ?_
    · rw [Module.Basis.prod_apply_inr_fst]
    · rw [Module.Basis.prod_apply_inr_snd, hbZcPi' q l a, hbZcsum q a]
  have hχ_inr : ∀ (q : ℕ) (l : Fin (r - 1)) (a : ιZ q),
      χ (Sum.inr (⟨q, l, a⟩ : Σ q, Fin (r - 1) × ιZ q)) =
        F.2 l (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a)) := by
    intro q l a
    rw [hχ_apply, hDnr q l a]
    have hFsnd := blowupDecompositionComponents_snd_eq X Z I eZ r hr hcodim n hn hnZ hrn l
    rw [hFsnd]
    dsimp only [toZO, hInv]
    rfl
  let XObj : Over (Spec (CommRingCat.of ℂ)) := Over.mk X.over.hom
  let BObj : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ X.over.hom)
  let pullOver : BObj ⟶ XObj := Over.homMk I.blowUpπ rfl
  let blOver : (Blowup[X, I, r, hr, hcodim]).over ⟶ BObj :=
    eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim)
  let TX : TopCat := TopCat.of (ComplexPoint XObj)
  let TBO : TopCat := TopCat.of (ComplexPoint BObj)
  let TBl : TopCat := TopCat.of (ComplexPoint (Blowup[X, I, r, hr, hcodim]).over)
  let pullTop : TBO ⟶ TX := TopCat.ofHom (Point.continuousMap pullOver)
  let blTop : TBl ⟶ TBO := TopCat.ofHom (Point.continuousMap blOver)
  let blMap : TBl ⟶ TX := blTop ≫ pullTop
  let pullX' : HRat[X.over] →ₗ[ℚ] HRat[BObj] :=
    DirectSum.lmap fun k => Singular.cohomologyMap ℚ k pullTop
  let toXt : HRat[BObj] →ₗ[ℚ] HRat[(Blowup[X, I, r, hr, hcodim]).over] :=
    DirectSum.lmap fun k => Singular.cohomologyMap ℚ k blTop
  have hF1 : F.1 = toXt.comp pullX' := by
    change (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1 = _
    rw [blowupDecompositionComponents_eq_def X Z I eZ r hr hcodim n hn hnZ hrn]
    dsimp only
    rw [show (blowupDecompositionMapComponents X.over.hom n r I hr hrn).1 =
        DirectSum.lmap (fun k : ℕ => Singular.cohomologyMap ℚ k pullTop) from
      blowupDecompositionMapComponents_fst_eq_lmap X.over.hom n r I hr hrn]
  have hbase_apply : ∀ (q : ℕ) (x : Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) q),
      F.1 (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n) q x) =
        DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
          (Blowup[X, I, r, hr, hcodim]).over)) n) q
          (Singular.cohomologyMap ℚ q blMap x) := by
    intro q x
    rw [hF1]
    change toXt (pullX' (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n) q x)) = _
    have h1 := DirectSum.lmap_of (fun k : ℕ => Singular.cohomologyMap ℚ k pullTop) q x
    rw [show pullX' (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n) q x) =
        DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint BObj)) n) q
          (Singular.cohomologyMap ℚ q pullTop x) from h1]
    change toXt (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint BObj)) n) q
      (Singular.cohomologyMap ℚ q pullTop x)) = _
    have h2 := DirectSum.lmap_of (fun k : ℕ => Singular.cohomologyMap ℚ k blTop)
      q (Singular.cohomologyMap ℚ q pullTop x)
    rw [show toXt (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint BObj)) n) q
        (Singular.cohomologyMap ℚ q pullTop x)) =
        DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
          (Blowup[X, I, r, hr, hcodim]).over)) n) q
          (Singular.cohomologyMap ℚ q blTop (Singular.cohomologyMap ℚ q pullTop x)) from h2]
    congr 1
    have hcomp := Singular.cohomologyMap_comp ℚ q blTop pullTop
    exact (LinearMap.congr_fun hcomp x).symm
  have hKirwan : ∀ i : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q),
      (eulerBettiComparison (Blowup[X, I, r, hr, hcodim])).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint
          (Blowup[X, I, r, hr, hcodim]).over))).symm
          (finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ hOneX hOneZ i)) =
        1 ⊗ₜ[ℚ] χ i := by
    intro i
    cases i with
    | inl x =>
      rcases x with ⟨q, a⟩
      have hk := blowupDecompositionComponents_kirwan_base X Z I eZ r hr hcodim
        gKir hKir bX bZ hOneX hOneZ n hn hnZ hrn q a
      have harg : (eulerBettiComparison X).symm
          ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
            (DirectSum.of (fun n => HCat (TopCat.of (ComplexPoint X.over)) n) q (bX q a))) =
          1 ⊗ₜ[ℚ] DirectSum.of
            (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n) q (βX q a) :=
        hβXcomplex q a
      rw [harg] at hk
      rw [LinearMap.baseChange_tmul, ← hχ_inl q a] at hk
      exact hk.symm
    | inr x =>
      rcases x with ⟨q, p⟩
      rcases p with ⟨l, a⟩
      have hk := blowupDecompositionComponents_kirwan_center X Z I eZ r hr hcodim
        gKir hKir bX bZ hOneX hOneZ n hn hnZ hrn q l a
      have harg : (eulerBettiComparison Z).symm
          ((complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
            (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom)
              (DirectSum.of (fun q => HCat (TopCat.of (ComplexPoint Center[X.over,I])) q) q (bZ q a)))) =
          1 ⊗ₜ[ℚ] DirectSum.of
            (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a) := by
        rw [hbZpul q a]
        exact hβZcomplex q a
      rw [harg] at hk
      rw [LinearMap.baseChange_tmul, ← hχ_inr q l a] at hk
      exact hk.symm
  have hsnd_deg : ∀ (q : ℕ) (l : Fin (r - 1)) (a : ιZ q),
      F.2 l (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a)) =
        DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
          (Blowup[X, I, r, hr, hcodim]).over)) n)
          (q + 2 * l.val + 2)
          (Singular.cohomologyMap ℚ (q + 2 * l.val + 2) blTop
            (blowupDecompositionExceptional X.over.hom n r I hr hrn l.val (q + 2 * l.val + 2) (by omega)
              ((eqToIso (congrArg (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Center[X.over,I])))
                (show q = q + 2 * l.val + 2 - 2 * l.val - 2 by omega))).toLinearEquiv.toLinearMap
                (Singular.cohomologyMap ℚ q hInv (βZ q a))))) := by
    intro q l a
    change (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 l
      (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a)) = _
    rw [blowupDecompositionComponents_eq_def X Z I eZ r hr hcodim n hn hnZ hrn]
    dsimp only
    have hto : toZO (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a)) =
        DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Center[X.over,I])) n) q
          (Singular.cohomologyMap ℚ q hInv (βZ q a)) :=
      DirectSum.lmap_of (fun k : ℕ => Singular.cohomologyMap ℚ k hInv) q (βZ q a)
    change toXt ((blowupDecompositionMapComponents X.over.hom n r I hr hrn).2 l
      (toZO (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a)))) = _
    rw [hto]
    have hcomp := LinearMap.congr_fun
      (blowupDecompositionMapComponents_snd_lof X.over.hom n r I hr hrn l q)
      (Singular.cohomologyMap ℚ q hInv (βZ q a))
    have h1 := congrArg toXt hcomp
    have h2 := DirectSum.lmap_of (fun k : ℕ => Singular.cohomologyMap ℚ k blTop)
      (q + 2 * l.val + 2)
      (blowupDecompositionExceptional X.over.hom n r I hr hrn l.val (q + 2 * l.val + 2) (by omega)
        ((eqToIso (congrArg (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Center[X.over,I])))
          (show q = q + 2 * l.val + 2 - 2 * l.val - 2 by omega))).toLinearEquiv.toLinearMap
          (Singular.cohomologyMap ℚ q hInv (βZ q a))))
    simpa only [DirectSum.lof_eq_of, LinearMap.comp_apply] using h1.trans h2
  have hdeg : ∀ i : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q),
      ∃ a, χ i = DirectSum.of _
        (Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) i) a := by
    intro i
    cases i with
    | inl x =>
      rcases x with ⟨q, a⟩
      refine ⟨Singular.cohomologyMap ℚ q blMap (βX q a), ?_⟩
      rw [hχ_inl q a, hbase_apply q (βX q a)]
      rfl
    | inr x =>
      rcases x with ⟨q, p⟩
      rcases p with ⟨l, a⟩
      have h := hsnd_deg q l a
      have e : q + 2 * l.val + 2 = 2 * l.val + q + 2 := by omega
      let b : (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
          (Blowup[X, I, r, hr, hcodim]).over)) n) (q + 2 * l.val + 2) :=
        Singular.cohomologyMap ℚ (q + 2 * l.val + 2) blTop
          (blowupDecompositionExceptional X.over.hom n r I hr hrn l.val (q + 2 * l.val + 2) (by omega)
            ((eqToIso (congrArg (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Center[X.over,I])))
              (show q = q + 2 * l.val + 2 - 2 * l.val - 2 by omega))).toLinearEquiv.toLinearMap
              (Singular.cohomologyMap ℚ q hInv (βZ q a))))
      have hcast :
          DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
            (Blowup[X, I, r, hr, hcodim]).over)) n) (q + 2 * l.val + 2) b =
          DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
            (Blowup[X, I, r, hr, hcodim]).over)) n) (2 * l.val + q + 2)
            (LinearEquiv.cast (R := ℚ)
              (M := fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
                (Blowup[X, I, r, hr, hcodim]).over)) n) e b) :=
        (DirectSum.of_linearEquivCast (R := ℚ)
          (A := fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
            (Blowup[X, I, r, hr, hcodim]).over)) n) e b).symm
      exact ⟨LinearEquiv.cast (R := ℚ)
          (M := fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
            (Blowup[X, I, r, hr, hcodim]).over)) n) e b, by
        calc χ (Sum.inr (⟨q, l, a⟩ : Σ q, Fin (r - 1) × ιZ q))
            = F.2 l (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) q (βZ q a)) :=
              hχ_inr q l a
          _ = DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
                (Blowup[X, I, r, hr, hcodim]).over)) n) (q + 2 * l.val + 2) b := h
          _ = DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
                (Blowup[X, I, r, hr, hcodim]).over)) n) (2 * l.val + q + 2)
                (LinearEquiv.cast (R := ℚ)
                  (M := fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
                    (Blowup[X, I, r, hr, hcodim]).over)) n) e b) := hcast⟩
  have hmap_unit : ∀ {A B : TopCat.{0}} (f : A ⟶ B),
      Singular.cohomologyMap ℚ 0 f (Singular.cohomologyUnitZero ℚ B) =
        Singular.cohomologyUnitZero ℚ A := by
    intro A B f
    apply (Singular.cohomologyEquivDualHomology ℚ A 0).injective
    ext z
    rw [Singular.cohomologyEquivDualHomology_cohomologyMap,
      Singular.cohomologyEquivDualHomology_cohomologyUnitZero,
      Singular.cohomologyEquivDualHomology_cohomologyUnitZero]
    have hnat := TopCat.singularHomology₀ε_naturality (C := ModuleCat ℚ) f (ModuleCat.of ℚ ℚ)
    change (B.singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom
      ((((singularHomologyFunctor (ModuleCat ℚ) 0).obj (ModuleCat.of ℚ ℚ)).map f).hom z) =
      (A.singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom z
    exact congrArg (fun φ => (ModuleCat.Hom.hom φ) z) hnat
  have hunit : χ (Sum.inl (⟨0, i0X⟩ : Σ q, ιX q)) =
      DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint
        (Blowup[X, I, r, hr, hcodim]).over)) n) 0
        (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint
          (Blowup[X, I, r, hr, hcodim]).over))) := by
    rw [hχ_inl 0 i0X, hβX0,
      hbase_apply 0 (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint X.over)))]
    congr 1
    exact hmap_unit blMap
  refine ⟨ιX, ιZ, bX, bZ, hOneX, hOneZ, χ, Sum.inl (⟨0, i0X⟩ : Σ q, ιX q),
    hfinX, hfinZ, hKirwan, hdeg, hunit⟩

end HodgeAtoms
