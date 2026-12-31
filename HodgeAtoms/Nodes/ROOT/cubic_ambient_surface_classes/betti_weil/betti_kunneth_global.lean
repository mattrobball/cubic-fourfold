module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_axioms_basic
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.WeilThreeAxioms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.smooth_finite_type_clopen_constant_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.child2.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.complex_point_disjoint_open_cover_homeomorph
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.AlgebraicTopology.Cohomology.Kunneth
import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Singular.Additivity
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Topology.Connected.LocallyPathConnected
import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedIrreducible
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ProdTensorBridge
import StacksFrontier.AlgebraicGeometry.WeilDeRham.TraceAxiomAlgClosed

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum MonoidalCategory
open TensorProduct
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme

namespace HodgeAtoms.BettiWeil

/-- The complex points of `SmoothProjectiveScheme.prod X Y` are canonically homeomorphic to
`ComplexPoint X × ComplexPoint Y`, commuting with the two projections. -/
theorem bettiProdHomeo (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory) :
    ∃ e : ComplexPoint (SmoothProjectiveScheme.prod X Y).obj ≃ₜ
        ComplexPoint X.obj × ComplexPoint Y.obj,
      (∀ z, (e z).1 = Point.map (SmoothProjectiveScheme.fst X Y).hom z) ∧
      (∀ z, (e z).2 = Point.map (SmoothProjectiveScheme.snd X Y).hom z) := by
  have : AlgebraicGeometry.IsProjective (SmoothProjectiveScheme.prod X Y).obj.hom :=
    bettiIsProjective (SmoothProjectiveScheme.prod X Y)
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : AlgebraicGeometry.IsProjective Y.obj.hom := bettiIsProjective Y
  have : CompactSpace (ComplexPoint (SmoothProjectiveScheme.prod X Y).obj) :=
    IsProjective.complexPoint_compactSpace
  have : T2Space (ComplexPoint X.obj) := IsProjective.complexPoint_t2Space
  have : T2Space (ComplexPoint Y.obj) := IsProjective.complexPoint_t2Space
  let toFun : ComplexPoint (SmoothProjectiveScheme.prod X Y).obj →
      ComplexPoint X.obj × ComplexPoint Y.obj :=
    fun z => (Point.map (SmoothProjectiveScheme.fst X Y).hom z,
      Point.map (SmoothProjectiveScheme.snd X Y).hom z)
  let invFun : ComplexPoint X.obj × ComplexPoint Y.obj →
      ComplexPoint (SmoothProjectiveScheme.prod X Y).obj :=
    fun p =>
      Over.homMk (pullback.lift p.1.left p.2.left (by rw [Over.w p.1, Over.w p.2])) (by
        change pullback.lift p.1.left p.2.left _ ≫
          pullback.fst X.obj.hom Y.obj.hom ≫ X.obj.hom = (Over.mk (𝟙 (Spec ↧ℂ))).hom
        rw [pullback.lift_fst_assoc, Over.w p.1])
  let equiv : ComplexPoint (SmoothProjectiveScheme.prod X Y).obj ≃
      ComplexPoint X.obj × ComplexPoint Y.obj :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun z => by
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
          rw [pullback.lift_fst]; rfl
        · change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
          rw [pullback.lift_snd]; rfl
      right_inv := fun ⟨x, y⟩ => Prod.ext
        (Over.OverMorphism.ext (by change pullback.lift _ _ _ ≫ pullback.fst _ _ = _; exact pullback.lift_fst _ _ _))
        (Over.OverMorphism.ext (by change pullback.lift _ _ _ ≫ pullback.snd _ _ = _; exact pullback.lift_snd _ _ _)) }
  have hcont : Continuous equiv :=
    (Point.continuousMap (SmoothProjectiveScheme.fst X Y).hom).continuous.prodMk
      (Point.continuousMap (SmoothProjectiveScheme.snd X Y).hom).continuous
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := equiv) hcont, fun _ => rfl, fun _ => rfl⟩

/-- Explicit colimit cofan for a finite family of `ℚ`-modules using the finite product. -/
private def moduleCatFinCofanIsColimit {m : ℕ} (F : Fin m → ModuleCat.{0} ℚ) :
    IsColimit (Cofan.mk (ModuleCat.of ℚ (∀ i : Fin m, F i))
      (fun i => ModuleCat.ofHom (LinearMap.single ℚ (fun j : Fin m => (F j : Type 0)) i))) :=
  Cofan.IsColimit.mk _
    (fun s => ModuleCat.ofHom
      ((LinearMap.lsum ℚ (fun i : Fin m => (F i : Type 0)) ℚ) (fun i => (s.inj i).hom)))
    (fun s i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        LinearMap.lsum_apply, LinearMap.sum_apply]
      rw [Finset.sum_eq_single i
        (fun j _ hji => by
          change (s.inj j).hom (Pi.single (M := fun k : Fin m => (F k : Type 0)) i x j) = 0
          rw [Pi.single_eq_of_ne hji, map_zero])
        (fun h => (h (Finset.mem_univ i)).elim)]
      change (s.inj i).hom (Pi.single (M := fun k : Fin m => (F k : Type 0)) i x i) = (s.inj i).hom x
      rw [Pi.single_eq_same])
    (fun s f hf => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      have hv : v = ∑ i : Fin m, Pi.single (M := fun j : Fin m => (F j : Type 0)) i (v i) :=
        (Finset.univ_sum_single v).symm
      conv_lhs => rw [hv]
      rw [map_sum]
      rw [ModuleCat.hom_ofHom, LinearMap.lsum_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact ConcreteCategory.congr_hom (hf i) (v i))

/-- The rational singular homology of `ComplexPoint X` is finite-dimensional in every degree for
any smooth projective `ℂ`-scheme `X`. -/
theorem moduleFinite_bettiHomology (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (p : ℕ) :
    Module.Finite ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj
      (𝟙_ (ModuleCat.{0} ℚ))).obj (bettiSpace X)) := by
  have : Smooth X.obj.hom := X.property.1
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : IsProper X.obj.hom := inferInstance
  obtain ⟨m, U, d, _hclopen, hpair, hcover, hrel⟩ :=
    generalAnalyticLineBundle_smoothFiniteTypeClopenConstantRelativeDimension X.obj.left X.obj.hom
  let S : Fin m → TopCat.{0} := fun i =>
    TopCat.of (ComplexPoint (ComplexPoint.openScheme X.obj (U i)))
  obtain ⟨eHomeo, _⟩ := complexPoint_disjointOpenCover_homeomorph X.obj U hpair hcover
  let eTop : TopCat.of (Σ i : Fin m, S i) ≅ bettiSpace X := TopCat.isoOfHomeo eHomeo
  let eHom := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj
    (𝟙_ (ModuleCat.{0} ℚ))).mapIso eTop
  suffices hsum : Module.Finite ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj
      (𝟙_ (ModuleCat.{0} ℚ))).obj (TopCat.of (Σ i : Fin m, S i))) from
    Module.Finite.equiv eHom.toLinearEquiv
  have : CompactSpace (ComplexPoint X.obj) := IsProjective.complexPoint_compactSpace
  have : T2Space (ComplexPoint X.obj) := IsProjective.complexPoint_t2Space
  have hCompSig : CompactSpace (Σ i : Fin m, S i) := eHomeo.symm.compactSpace
  have hT2Sig : T2Space (Σ i : Fin m, S i) := eHomeo.isEmbedding.t2Space
  have hpiece : ∀ i : Fin m, Module.Finite ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj
        (𝟙_ (ModuleCat.{0} ℚ))).obj (S i)) := by
    intro i
    let Xi := ComplexPoint.openScheme X.obj (U i)
    have : SmoothOfRelativeDimension (d i) Xi.hom := hrel i
    have hC : IsManifold (modelWithCornersSelf ℂ (Fin (d i) → ℂ)) ⊤ (ComplexPoint Xi) :=
      ComplexPoint.isManifold_omega Xi (d i)
    have hR : IsManifold (modelWithCornersSelf ℝ (Fin (d i) → ℂ)) ⊤ (ComplexPoint Xi) :=
      IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hC
    have hEmb : Topology.IsClosedEmbedding
        (Sigma.mk (β := fun j : Fin m => (S j : Type 0)) i) :=
      Topology.IsClosedEmbedding.sigmaMk
    have : CompactSpace (ComplexPoint Xi) :=
      isCompact_univ_iff.mp (hEmb.isEmbedding.isCompact_iff.mpr
        (by rw [Set.image_univ]; exact hEmb.isClosed_range.isCompact))
    have : T2Space (ComplexPoint Xi) := hEmb.isEmbedding.t2Space
    have : TauCeti.FiniteCWType (ComplexPoint Xi) :=
      TauCeti.FiniteCWType.of_isManifold (ComplexPoint Xi)
        (modelWithCornersSelf ℝ (Fin (d i) → ℂ))
    show FiniteDimensional ℚ (((TauCeti.singularChains ℚ).obj (S i)).homology p)
    infer_instance
  let F : Fin m → ModuleCat.{0} ℚ := fun i =>
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj
      (𝟙_ (ModuleCat.{0} ℚ))).obj (S i)
  let hc := TauCeti.isColimitCofanSingularHomology S (ModuleCat.{0} ℚ) (𝟙_ (ModuleCat.{0} ℚ)) p
  let b := moduleCatFinCofanIsColimit F
  let eCoprod := hc.coconePointUniqueUpToIso b
  have : ∀ i : Fin m, Module.Finite ℚ (F i) := hpiece
  have hfinPi : Module.Finite ℚ (∀ i : Fin m, F i) := inferInstance
  exact Module.Finite.equiv (M := ∀ i : Fin m, F i) eCoprod.symm.toLinearEquiv

/-- Abstract isomorphism between the direct sum over `{p+q=n}` and `GradedObject.Monoidal.tensorObj`. -/
private def abstractKunnethToTensor (F G : ℕ → ModuleCat.{0} ℚ) (n : ℕ) :
    ModuleCat.of ℚ (⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n},
        (F pq.1.1 : Type 0) ⊗[ℚ] (G pq.1.2 : Type 0)) ⟶
      GradedObject.Monoidal.tensorObj F G n :=
  ModuleCat.ofHom (DirectSum.toModule ℚ _ _ fun pq =>
    (GradedObject.Monoidal.ιTensorObj F G pq.1.1 pq.1.2 n pq.2).hom)

private theorem abstractKunnethToTensor_lof (F G : ℕ → ModuleCat.{0} ℚ) (n p q : ℕ)
    (h : p + q = n) (x : (F p : Type 0) ⊗[ℚ] (G q : Type 0)) :
    (abstractKunnethToTensor F G n).hom
      (DirectSum.lof ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = n}
        (fun pq => (F pq.1.1 : Type 0) ⊗[ℚ] (G pq.1.2 : Type 0)) ⟨(p, q), h⟩ x) =
      (GradedObject.Monoidal.ιTensorObj F G p q n h).hom x := by
  change (DirectSum.toModule ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = n} _ fun pq =>
      (GradedObject.Monoidal.ιTensorObj F G pq.1.1 pq.1.2 n pq.2).hom)
    (DirectSum.lof ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = n}
      (fun pq => (F pq.1.1 : Type 0) ⊗[ℚ] (G pq.1.2 : Type 0)) ⟨(p, q), h⟩ x) = _
  exact DirectSum.toModule_lof ℚ
    (M := fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} => (F pq.1.1 : Type 0) ⊗[ℚ] (G pq.1.2 : Type 0))
    (⟨(p, q), h⟩ : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) x

private theorem abstractKunnethToTensor_isIso (F G : ℕ → ModuleCat.{0} ℚ) (n : ℕ) :
    IsIso (abstractKunnethToTensor F G n) := by
  let fromTensor : GradedObject.Monoidal.tensorObj F G n ⟶
      ModuleCat.of ℚ (⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n},
        (F pq.1.1 : Type 0) ⊗[ℚ] (G pq.1.2 : Type 0)) :=
    GradedObject.Monoidal.tensorObjDesc fun p q h =>
      ModuleCat.ofHom (DirectSum.lof ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = n}
        (fun pq => (F pq.1.1 : Type 0) ⊗[ℚ] (G pq.1.2 : Type 0)) ⟨(p, q), h⟩)
  refine ⟨fromTensor, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext ℚ
    intro ⟨⟨p, q⟩, h⟩
    apply LinearMap.ext
    intro x
    change fromTensor.hom ((abstractKunnethToTensor F G n).hom
      (DirectSum.lof ℚ _ _ ⟨(p, q), h⟩ x)) = DirectSum.lof ℚ _ _ ⟨(p, q), h⟩ x
    rw [abstractKunnethToTensor_lof]
    exact ConcreteCategory.congr_hom
      (GradedObject.Monoidal.ι_tensorObjDesc (X₁ := F) (X₂ := G) _ p q h) x
  · apply GradedObject.Monoidal.tensorObj_ext
    intro p q h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (abstractKunnethToTensor F G n).hom (fromTensor.hom
      ((GradedObject.Monoidal.ιTensorObj F G p q n h).hom x)) =
      (GradedObject.Monoidal.ιTensorObj F G p q n h).hom x
    have hdesc : fromTensor.hom ((GradedObject.Monoidal.ιTensorObj F G p q n h).hom x) =
        DirectSum.lof ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = n}
          (fun pq => (F pq.1.1 : Type 0) ⊗[ℚ] (G pq.1.2 : Type 0)) ⟨(p, q), h⟩ x :=
      ConcreteCategory.congr_hom
        (GradedObject.Monoidal.ι_tensorObjDesc (X₁ := F) (X₂ := G) _ p q h) x
    rw [hdesc, abstractKunnethToTensor_lof]

private theorem abstractDirectSumTensor_ext (F G : ℕ → ModuleCat.{0} ℚ) (M : Type 0)
    [AddCommGroup M] [Module ℚ M] (n : ℕ)
    (f g : (⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n},
        (F pq.1.1 : Type 0) ⊗[ℚ] (G pq.1.2 : Type 0)) →ₗ[ℚ] M)
    (h : ∀ (p q : ℕ) (hpq : p + q = n) (a : F p) (b : G q),
      f (DirectSum.lof ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = n}
          (fun pq => (F pq.1.1 : Type 0) ⊗[ℚ] (G pq.1.2 : Type 0)) ⟨(p, q), hpq⟩ (a ⊗ₜ[ℚ] b)) =
        g (DirectSum.lof ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = n}
          (fun pq => (F pq.1.1 : Type 0) ⊗[ℚ] (G pq.1.2 : Type 0)) ⟨(p, q), hpq⟩ (a ⊗ₜ[ℚ] b))) :
    f = g := by
  apply DirectSum.linearMap_ext ℚ
  intro ⟨⟨p, q⟩, hpq⟩
  apply TensorProduct.ext'
  intro a b
  exact h p q hpq a b

/-- Abstract regrouping equivalence `⨁_n ⨁_{p+q=n} A p ⊗ B q ≃ₗ[ℚ] (⨁_p A p) ⊗ (⨁_q B q)`. -/
private def abstractKunnethRegroup (A B : ℕ → Type 0)
    [∀ p, AddCommGroup (A p)] [∀ p, Module ℚ (A p)]
    [∀ q, AddCommGroup (B q)] [∀ q, Module ℚ (B q)] :
    (⨁ n : ℕ, ⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, A pq.1.1 ⊗[ℚ] B pq.1.2) ≃ₗ[ℚ]
      (⨁ p : ℕ, A p) ⊗[ℚ] (⨁ q : ℕ, B q) :=
  (DirectSum.sigmaLcurryEquiv ℚ).symm ≪≫ₗ
    DirectSum.lequivCongrLeft ℚ (Equiv.sigmaFiberEquiv fun p : ℕ × ℕ => p.1 + p.2) ≪≫ₗ
    (TensorProduct.directSum ℚ ℚ A B).symm

/-- Abstract criterion: a graded-tensor map matching degreewise bijections on pure homogeneous
tensors is bijective. -/
private theorem abstractKunneth_bijective (A B C : ℕ → Type 0)
    [∀ p, AddCommGroup (A p)] [∀ p, Module ℚ (A p)]
    [∀ q, AddCommGroup (B q)] [∀ q, Module ℚ (B q)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module ℚ (C n)]
    (f : (⨁ p : ℕ, A p) ⊗[ℚ] (⨁ q : ℕ, B q) →ₗ[ℚ] ⨁ n : ℕ, C n)
    (g : ∀ n : ℕ, (⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, A pq.1.1 ⊗[ℚ] B pq.1.2) →ₗ[ℚ] C n)
    (hg : ∀ n, Function.Bijective (g n))
    (hmatch : ∀ (p q : ℕ) (a : A p) (b : B q),
      f (DirectSum.of A p a ⊗ₜ[ℚ] DirectSum.of B q b) =
        DirectSum.of C (p + q) (g (p + q)
          (DirectSum.lof ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = p + q}
            (fun pq => A pq.1.1 ⊗[ℚ] B pq.1.2) ⟨(p, q), rfl⟩ (a ⊗ₜ[ℚ] b)))) :
    Function.Bijective f := by
  let e : (⨁ n : ℕ, ⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, A pq.1.1 ⊗[ℚ] B pq.1.2) ≃ₗ[ℚ]
      ⨁ n : ℕ, C n :=
    DFinsupp.mapRange.linearEquiv fun n => LinearEquiv.ofBijective (g n) (hg n)
  have hcomp : f ∘ₗ (abstractKunnethRegroup A B).toLinearMap = e.toLinearMap := by
    apply DirectSum.linearMap_ext ℚ
    intro n
    apply DirectSum.linearMap_ext ℚ
    intro ⟨⟨p, q⟩, h⟩
    apply TensorProduct.ext'
    intro a b
    subst h
    have h₁ : (DirectSum.sigmaLcurryEquiv ℚ (δ := fun n (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) =>
          A pq.1.1 ⊗[ℚ] B pq.1.2)).symm
        (DirectSum.lof ℚ ℕ _ (p + q) (DirectSum.lof ℚ _ _ ⟨(p, q), rfl⟩ (a ⊗ₜ[ℚ] b))) =
        DirectSum.lof ℚ (Σ n : ℕ, {pq : ℕ × ℕ // pq.1 + pq.2 = n})
          (fun s => A s.2.1.1 ⊗[ℚ] B s.2.1.2) ⟨p + q, ⟨(p, q), rfl⟩⟩ (a ⊗ₜ[ℚ] b) := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DFinsupp.sigmaCurry_single
        (δ := fun n (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) => A pq.1.1 ⊗[ℚ] B pq.1.2)
        ⟨p + q, ⟨(p, q), rfl⟩⟩ (a ⊗ₜ[ℚ] b)).symm
    have hreg : abstractKunnethRegroup A B (DirectSum.lof ℚ ℕ _ (p + q)
        (DirectSum.lof ℚ _ _ ⟨(p, q), rfl⟩ (a ⊗ₜ[ℚ] b))) =
        DirectSum.of A p a ⊗ₜ[ℚ] DirectSum.of B q b := by
      refine (LinearEquiv.trans_apply _).trans ?_
      refine (congrArg _ (LinearEquiv.trans_apply _)).trans ?_
      rw [h₁]
      have h₂ : DirectSum.lequivCongrLeft ℚ (Equiv.sigmaFiberEquiv fun s : ℕ × ℕ => s.1 + s.2)
          (DirectSum.lof ℚ (Σ n : ℕ, {pq : ℕ × ℕ // pq.1 + pq.2 = n})
            (fun s => A s.2.1.1 ⊗[ℚ] B s.2.1.2) ⟨p + q, ⟨(p, q), rfl⟩⟩ (a ⊗ₜ[ℚ] b)) =
          DirectSum.lof ℚ (ℕ × ℕ) (fun i => A i.1 ⊗[ℚ] B i.2) (p, q) (a ⊗ₜ[ℚ] b) :=
        DirectSum.lequivCongrLeft_lof ℚ
          (M := fun s : (Σ n : ℕ, {pq : ℕ × ℕ // pq.1 + pq.2 = n}) => A s.2.1.1 ⊗[ℚ] B s.2.1.2)
          (e := Equiv.sigmaFiberEquiv fun s : ℕ × ℕ => s.1 + s.2)
          (i := ⟨p + q, ⟨(p, q), rfl⟩⟩) (k := (p, q)) rfl (a ⊗ₜ[ℚ] b) (a ⊗ₜ[ℚ] b) rfl
      rw [h₂]
      exact TensorProduct.directSum_symm_lof_tmul ℚ ℚ p a q b
    change f (abstractKunnethRegroup A B (DirectSum.lof ℚ ℕ _ (p + q)
        (DirectSum.lof ℚ _ _ ⟨(p, q), rfl⟩ (a ⊗ₜ[ℚ] b)))) =
      e (DirectSum.lof ℚ ℕ _ (p + q) (DirectSum.lof ℚ _ _ ⟨(p, q), rfl⟩ (a ⊗ₜ[ℚ] b)))
    rw [hreg, hmatch p q a b]
    have hmap := (DFinsupp.mapRange_single
      (f := fun n => ⇑(LinearEquiv.ofBijective (g n) (hg n)))
      (hf := fun _ => map_zero _)
      (i := p + q)
      (b := DirectSum.lof ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = p + q}
        (fun pq => A pq.1.1 ⊗[ℚ] B pq.1.2) ⟨(p, q), rfl⟩ (a ⊗ₜ[ℚ] b))).symm
    exact hmap
  have hcoe : ⇑f ∘ ⇑(abstractKunnethRegroup A B) = ⇑e := congrArg DFunLike.coe hcomp
  exact (Function.Bijective.of_comp_iff _ (abstractKunnethRegroup A B).bijective).1
    ((congrArg Function.Bijective hcoe).mpr e.bijective)

/-- Degree-`n` Betti Künneth map `⨁_{p+q=n} H^p(X) ⊗ H^q(Y) →ₗ[ℚ] H^n(X × Y)`. -/
def bettiKunnethDegree (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory) (n : ℕ) :
    (⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n},
        bettiNatPiece X pq.1.1 ⊗[ℚ] bettiNatPiece Y pq.1.2) →ₗ[ℚ]
      bettiNatPiece (SmoothProjectiveScheme.prod X Y) n :=
  DirectSum.toModule ℚ _ _ fun pq =>
    TensorProduct.lift (LinearMap.mk₂ ℚ
      (fun a b =>
        (bettiSpace (SmoothProjectiveScheme.prod X Y)).singularCup ℚ (λ_ _).inv (λ_ _).hom
          pq.1.1 pq.1.2 n pq.2
          ((TopCat.singularCohomologyMap (bettiMap (SmoothProjectiveScheme.fst X Y)) pq.1.1).hom a)
          ((TopCat.singularCohomologyMap (bettiMap (SmoothProjectiveScheme.snd X Y)) pq.1.2).hom b))
      (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul])
      (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul]))

/-- Evaluation of `bettiKunnethDegree` on a pure tensor in degree `(p, q)`. -/
private theorem bettiKunnethDegree_lof (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (n p q : ℕ) (h : p + q = n) (a : bettiNatPiece X p) (b : bettiNatPiece Y q) :
    bettiKunnethDegree X Y n
      (DirectSum.lof ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = n}
        (fun pq => bettiNatPiece X pq.1.1 ⊗[ℚ] bettiNatPiece Y pq.1.2)
        ⟨(p, q), h⟩ (a ⊗ₜ[ℚ] b)) =
      (bettiSpace (SmoothProjectiveScheme.prod X Y)).singularCup ℚ (λ_ _).inv (λ_ _).hom
        p q n h
        ((TopCat.singularCohomologyMap (bettiMap (SmoothProjectiveScheme.fst X Y)) p).hom a)
        ((TopCat.singularCohomologyMap (bettiMap (SmoothProjectiveScheme.snd X Y)) q).hom b) := by
  unfold bettiKunnethDegree
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- The degree-`n` Betti Künneth map is bijective, by `TopCat.singularCohomologyKunneth_bijective`. -/
theorem bettiKunnethDegree_bijective (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory) (n : ℕ) :
    Function.Bijective (bettiKunnethDegree X Y n) := by
  obtain ⟨eHomeo, hfst, hsnd⟩ := bettiProdHomeo X Y
  let eTop : bettiSpace (SmoothProjectiveScheme.prod X Y) ≅
      bettiSpace X ⊗ bettiSpace Y := TopCat.isoOfHomeo eHomeo
  have heFst : eTop.hom ≫ SemiCartesianMonoidalCategory.fst (bettiSpace X) (bettiSpace Y) =
      bettiMap (SmoothProjectiveScheme.fst X Y) := by
    ext z; exact congrArg Over.Hom.left (hfst z)
  have heSnd : eTop.hom ≫ SemiCartesianMonoidalCategory.snd (bettiSpace X) (bettiSpace Y) =
      bettiMap (SmoothProjectiveScheme.snd X Y) := by
    ext z; exact congrArg Over.Hom.left (hsnd z)
  let Q1 : ModuleCat.{0} ℚ := 𝟙_ (ModuleCat.{0} ℚ)
  let Q11 : ModuleCat.{0} ℚ := MonoidalCategory.tensorObj Q1 Q1
  let FX : ℕ → ModuleCat.{0} ℚ := fun p => (bettiSpace X).singularCohomology Q1 ℚ Q1 p
  let FY : ℕ → ModuleCat.{0} ℚ := fun q => (bettiSpace Y).singularCohomology Q1 ℚ Q1 q
  let K : GradedObject.Monoidal.tensorObj FX FY n ⟶
      (bettiSpace X ⊗ bettiSpace Y).singularCohomology Q11 ℚ Q1 n :=
    (bettiSpace X).singularCohomologyKunneth (bettiSpace Y) Q1 Q1 ℚ (λ_ Q1).hom n
  have hKbij : Function.Bijective K.hom :=
    (bettiSpace X).singularCohomologyKunneth_bijective (bettiSpace Y) n
      (fun p _ => moduleFinite_bettiHomology X p)
  let eCoeff : (bettiSpace X ⊗ bettiSpace Y).singularCohomology Q11 ℚ Q1 n ≅
      (bettiSpace X ⊗ bettiSpace Y).singularCohomology Q1 ℚ Q1 n :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) _ n).mapIso
      ((TauCeti.ChainComplex.linearYonedaFunctor ℚ Q1).mapIso
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso
          (λ_ Q1).symm).app (TopCat.toSSet.obj (bettiSpace X ⊗ bettiSpace Y))).op)
  let ePull : (bettiSpace X ⊗ bettiSpace Y).singularCohomology Q1 ℚ Q1 n ≅
      (bettiSpace (SmoothProjectiveScheme.prod X Y)).singularCohomology Q1 ℚ Q1 n :=
    (TauCeti.singularCohomologyFunctor Q1 ℚ Q1 n).mapIso eTop.op
  let toTensor := abstractKunnethToTensor FX FY n
  have hIsoTensor : IsIso toTensor := abstractKunnethToTensor_isIso FX FY n
  have hfac : bettiKunnethDegree X Y n =
      (toTensor ≫ K ≫ eCoeff.hom ≫ ePull.hom).hom := by
    refine abstractDirectSumTensor_ext FX FY (bettiNatPiece (SmoothProjectiveScheme.prod X Y) n) n
      (bettiKunnethDegree X Y n) (toTensor ≫ K ≫ eCoeff.hom ≫ ePull.hom).hom ?_
    intro p q h a b
    have hto := abstractKunnethToTensor_lof FX FY n p q h (a ⊗ₜ[ℚ] b)
    have hrhs : (toTensor ≫ K ≫ eCoeff.hom ≫ ePull.hom).hom
        (DirectSum.lof ℚ {pq : ℕ × ℕ // pq.1 + pq.2 = n}
          (fun pq => (FX pq.1.1 : Type 0) ⊗[ℚ] (FY pq.1.2 : Type 0)) ⟨(p, q), h⟩ (a ⊗ₜ[ℚ] b)) =
        ePull.hom.hom (eCoeff.hom.hom (K.hom
          ((GradedObject.Monoidal.ιTensorObj FX FY p q n h).hom (a ⊗ₜ[ℚ] b)))) := by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, toTensor]
      rw [hto]
    have hcoeff : eCoeff.hom =
        HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor ℚ Q1).map
            (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ Q1).inv).app
              (TopCat.toSSet.obj (bettiSpace X ⊗ bettiSpace Y))).op) n := rfl
    rw [hrhs, bettiKunnethDegree_lof X Y n p q h a b, hcoeff]
    dsimp only [K, ePull]
    rw [TopCat.singularCohomologyKunneth_ιTensorObj_tmul]
    have hcross := (TauCeti.singularCup_fst_snd_eq_homologyMap_singularCross
      (X := bettiSpace X) (Y := bettiSpace Y) (k := ℚ)
      (u := (λ_ Q1).inv) (μ := (λ_ Q1).hom) p q n h a b).symm
    change _ = (TopCat.singularCohomologyMap eTop.hom n).hom _
    refine Eq.trans ?_ (congrArg (TopCat.singularCohomologyMap eTop.hom n).hom hcross).symm
    have hnat := TopCat.singularCup_naturality (k := ℚ) (u := (λ_ Q1).inv) (μ := (λ_ Q1).hom)
      eTop.hom p q n h
      ((TopCat.singularCohomologyMap (SemiCartesianMonoidalCategory.fst (bettiSpace X) (bettiSpace Y)) p).hom a)
      ((TopCat.singularCohomologyMap (SemiCartesianMonoidalCategory.snd (bettiSpace X) (bettiSpace Y)) q).hom b)
    refine Eq.trans ?_ hnat
    rw [← heFst, ← heSnd, TopCat.singularCohomologyMap_comp,
      TopCat.singularCohomologyMap_comp]
    rfl
  rw [hfac]
  exact ((ConcreteCategory.bijective_of_isIso ePull.hom).comp
    ((ConcreteCategory.bijective_of_isIso eCoeff.hom).comp
      (hKbij.comp (ConcreteCategory.bijective_of_isIso toTensor))))

/-- **Axiom (A5)**: rational Betti cohomology satisfies the Künneth formula. -/
theorem betti_kunnethAxiom : bettiFirstChernClassData.KunnethAxiom := by
  constructor
  · let pt := SmoothProjectiveScheme.point ℂ
    have huniq : Unique (ComplexPoint pt.obj) :=
      { default := Over.homMk (𝟙 _) (Category.id_comp _)
        uniq := fun x => Over.OverMorphism.ext (by
          have hw := Over.w x
          simpa [pt, SmoothProjectiveScheme.point] using hw) }
    have : Unique (bettiSpace pt) := huniq
    have hzero : ∀ n : ℕ, n ≠ 0 → Subsingleton (bettiNatPiece pt n) := fun n hn =>
      ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_point (X := bettiSpace pt)
          (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ) (M := 𝟙_ (ModuleCat.{0} ℚ)) hn)
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · have h0 := congrArg (fun x : bettiCohomology pt => x 0) hab
      simp only [Algebra.linearMap_apply, TopCat.algebraMap_singularCohomology,
        DirectSum.of_eq_same] at h0
      have hev := congrArg (TauCeti.singularCohomologyZeroEval (default : bettiSpace pt)) h0
      rw [map_smul, map_smul, TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hev
      exact hev
    · refine ⟨TauCeti.singularCohomologyZeroEval (default : bettiSpace pt) (c 0), ?_⟩
      apply DirectSum.ext
      intro n
      cases n with
      | zero =>
        simp only [Algebra.linearMap_apply, TopCat.algebraMap_singularCohomology,
          DirectSum.of_eq_same]
        exact (TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
          (default : bettiSpace pt) (c 0)).symm
      | succ n =>
        exact (hzero (n + 1) (Nat.succ_ne_zero n)).elim _ _
  · intro X Y
    refine abstractKunneth_bijective (bettiNatPiece X) (bettiNatPiece Y)
      (bettiNatPiece (SmoothProjectiveScheme.prod X Y))
      (bettiFirstChernClassData.kunnethMap X Y) (bettiKunnethDegree X Y)
      (bettiKunnethDegree_bijective X Y) fun p q a b => ?_
    change bettiPull (SmoothProjectiveScheme.fst X Y) (DirectSum.of (bettiNatPiece X) p a) *
        bettiPull (SmoothProjectiveScheme.snd X Y) (DirectSum.of (bettiNatPiece Y) q b) = _
    rw [bettiPull_of, bettiPull_of, TopCat.of_mul_of_singularCohomology]
    simp only [bettiKunnethDegree, DirectSum.toModule_lof, TensorProduct.lift.tmul,
      LinearMap.mk₂_apply]

end HodgeAtoms.BettiWeil
