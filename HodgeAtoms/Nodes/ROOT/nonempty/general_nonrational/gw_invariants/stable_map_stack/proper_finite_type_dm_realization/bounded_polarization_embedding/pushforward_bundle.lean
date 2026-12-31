module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.acyclic_flat_pushforward_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.Topology.KrullDimension.ClosedCover

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The stable-map polarization in the degree range of the bounded embedding
has direct image of rank `e + 1`, with the canonical comparison invertible after
every base change. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.pushforward_bundle"]
theorem stableMapPolarization_pushforward
    (n d e : ℕ) (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (S : Over (Spec (.of ℂ))) (ξ : Stack.MarkedMapObject Y.structureMap S.hom n)
    (hStable : PrestableMap.IsStableMap ξ.of.obj)
    (hGenus : Stack.GenusZero ξ.of.obj.curve.toBase)
    (hDeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let p := pullback.fst ξ.of.obj.curve.toBase s
      let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap S.hom
      let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
      letI : (pullback ξ.of.obj.curve.toBase s).Over (Spec (.of K)) :=
        ⟨pullback.snd ξ.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (p ≫ f)).obj H) = (d : ℤ))
    (hFormula : e + 2 = 3 * d + n) (he : 1 ≤ e) :
    let π := ξ.of.obj.curve.toBase
    let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap S.hom
    let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
    let A := (stableMapPolarization ξ.of.obj.curve f H).obj
    let F := (Scheme.Modules.pushforward π).obj A
    (∃ hF : Scheme.Modules.isFiniteLocallyFree _ F,
      FiniteLocallyFreeSheaf.isConstantRank S.left (e + 1) ⟨F, hF⟩) ∧
      ∀ (T : Scheme) (g : T ⟶ S.left),
        IsIso ((Scheme.Modules.pushforwardBaseChange
          (CommSq.mk (pullback.condition (f := π) (g := g)))).app A) := by
  intro π f H A F
  have _ := he
  have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  have hA : Scheme.Modules.isFiniteLocallyFree _ A :=
    ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (stableMapPolarization ξ.of.obj.curve f H)).property
  have hGeom : ∀ (K : Type) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S.left),
      let C_K := pullback π g
      let p := pullback.fst π g
      letI : C_K.Over (Spec (.of K)) := ⟨pullback.snd π g⟩
      let A_K := (InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H)
      (∀ i : ℕ, 1 ≤ i → Subsingleton (Scheme.Modules.Cohomology A_K.obj i)) ∧
        Module.finrank K (Scheme.Modules.Cohomology A_K.obj 0) = e + 1 := by
    intro K _ _ g C_K p
    let : C_K.Over (Spec (.of K)) := ⟨pullback.snd π g⟩
    intro A_K
    have hNe : Nonempty S.left := ⟨g (IsLocalRing.closedPoint K)⟩
    have hAll := stableMapPolarization_fiberDegree n (d : ℤ) Y N i S ξ hStable hGenus hDeg
    have hDegS := hAll.2.2 K g
    have hGen : Stack.GenusZero (C_K ↘ Spec (.of K)) :=
      Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π g) hGenus
    have : PrestableFamily (C_K ↘ Spec (.of K)) := (ξ.of.obj.pullback g).curve.prestableFamily
    have hCoh := genusZeroCurve_cohomology_of_componentDegree_pos (K := K) (X := C_K) hGen A_K
      (fun v hv ↦ (hDegS.2.2 v hv).2.2.2)
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact hCoh.1
      · have hnoeth : TopologicalSpace.NoetherianSpace C_K := by
          have : IsLocallyNoetherian C_K :=
            LocallyOfFiniteType.isLocallyNoetherian (C_K ↘ Spec (.of K))
          have : CompactSpace C_K :=
            QuasiCompact.compactSpace_of_compactSpace (C_K ↘ Spec (.of K))
          have : IsNoetherian C_K := {}
          infer_instance
        have hnodal :=
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
            π K g
        have hdim : topologicalKrullDim C_K ≤ 1 := by
          rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
          refine iSup_le fun Z ↦ ?_
          exact le_of_eq (hnodal.2.1 Z.1 Z.2)
        exact HodgeAtoms.noetherian_dim_one_cohomology_vanishes C_K hdim
          ((SheafOfModules.toSheaf C_K.ringCatSheaf).obj A_K.obj) j (by omega)
    · have hDegE : InvertibleSheaf.eulerDegree K A_K = (e : ℤ) := by
        have h1 : InvertibleSheaf.eulerDegree K A_K = 3 * (d : ℤ) + (n : ℤ) - 2 := hDegS.2.1
        omega
      have hfin := hCoh.2
      omega
  have hFibre : ∀ (s : S.left) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (π.fiberι s)).obj A) i) := by
    intro s j hj
    let K := AlgebraicClosure (S.left.residueField s)
    let φ : Spec (.of K) ⟶ Spec (S.left.residueField s) :=
      Spec.map (CommRingCat.ofHom (algebraMap (S.left.residueField s) K))
    let g : Spec (.of K) ⟶ S.left := φ ≫ S.left.fromSpecResidueField s
    let C_K := pullback π g
    let p : C_K ⟶ ξ.of.obj.curve.total := pullback.fst π g
    let π_K : C_K ⟶ Spec (.of K) := pullback.snd π g
    let : C_K.Over (Spec (.of K)) := ⟨π_K⟩
    let := π.fiberOverSpecResidueField s
    have hFibPB : IsPullback (π.fiberι s) (π.fiberToSpecResidueField s) π
        (S.left.fromSpecResidueField s) :=
      IsPullback.of_hasPullback π (S.left.fromSpecResidueField s)
    have hTotPB : IsPullback p π_K π (φ ≫ S.left.fromSpecResidueField s) :=
      IsPullback.of_hasPullback π g
    let q : C_K ⟶ π.fiber s :=
      hFibPB.lift p (π_K ≫ φ) (by simpa [Category.assoc] using hTotPB.w)
    have hq_fst : q ≫ π.fiberι s = p := hFibPB.lift_fst _ _ _
    have hq_snd : q ≫ π.fiberToSpecResidueField s = π_K ≫ φ := hFibPB.lift_snd _ _ _
    have hPB : IsPullback q π_K (π.fiberToSpecResidueField s) φ :=
      IsPullback.of_right (by simpa [hq_fst] using hTotPB) hq_snd hFibPB
    have : ((Scheme.Modules.pullback (π.fiberι s)).obj A).IsQuasicoherent := by
      have : A.IsQuasicoherent :=
        InvertibleSheaf.isQuasicoherent_obj (stableMapPolarization ξ.of.obj.curve f H)
      infer_instance
    have : CompactSpace (π.fiber s) :=
      QuasiCompact.compactSpace_of_compactSpace (π.fiberToSpecResidueField s)
    have : QuasiSeparatedSpace (π.fiber s) :=
      quasiSeparatedSpace_of_quasiSeparated (π.fiberToSpecResidueField s)
    have eBC := cohomologyBaseChangeLinearEquiv (R := S.left.residueField s) (R' := K) hPB
      ((Scheme.Modules.pullback (π.fiberι s)).obj A) j
    have eCoeff :
        (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback (π.fiberι s)).obj A) ≅
          ((InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H)).obj :=
      (Scheme.Modules.pullbackComp q (π.fiberι s)).app A ≪≫
        (Scheme.Modules.pullbackCongr hq_fst).app A ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj p _).symm
    have hSubK : Subsingleton (Scheme.Modules.Cohomology
        ((InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H)).obj j) :=
      (hGeom K g).1 j hj
    have hSubT : Subsingleton (TensorProduct (S.left.residueField s) K
        (Scheme.Modules.Cohomology ((Scheme.Modules.pullback (π.fiberι s)).obj A) j)) := by
      have eIso := Scheme.Modules.cohomologyBaseLinearEquivOfIso K eCoeff j
      exact (eBC.trans eIso).toEquiv.subsingleton_congr.mpr hSubK
    exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right _ _).mp hSubT
  obtain ⟨hF, hAcyclic, _⟩ := acyclicPushforwardBaseChange π A hA hFibre
  haveI : A.IsQuasicoherent :=
    InvertibleSheaf.isQuasicoherent_obj (stableMapPolarization ξ.of.obj.curve f H)
  have hDiag : IsAffineHom (pullback.diagonal π) := by
    have hSeparated : IsSeparated π := inferInstance
    letI : IsClosedImmersion (pullback.diagonal π) :=
      hSeparated.isClosedImmersion_diagonal
    infer_instance
  have hRelativeFlat : ∀ (U : S.left.Opens) (hU : IsAffineOpen U)
      (V : ξ.of.obj.curve.total.Opens) (hV : IsAffineOpen V) (hVU : V ≤ π ⁻¹ᵁ U),
      letI : Module Γ(S.left, U) Γ(A, V) :=
        Module.compHom _ (π.appLE U V hVU).hom
      Module.Flat Γ(S.left, U) Γ(A, V) := by
    intro U hU V hV hVU
    letI : Algebra Γ(S.left, U) Γ(ξ.of.obj.curve.total, V) :=
      (π.appLE U V hVU).hom.toAlgebra
    letI : Module Γ(S.left, U) Γ(A, V) :=
      Module.compHom _ (π.appLE U V hVU).hom
    have hScalar : IsScalarTower Γ(S.left, U) Γ(ξ.of.obj.curve.total, V) Γ(A, V) :=
      IsScalarTower.of_compHom _ _ _
    have hBase : Module.Flat Γ(S.left, U) Γ(ξ.of.obj.curve.total, V) :=
      π.flat_appLE hU hV hVU
    have hSections : Module.Finite Γ(ξ.of.obj.curve.total, V) Γ(A, V) ∧
        Module.Projective Γ(ξ.of.obj.curve.total, V) Γ(A, V) :=
      (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen A).mp hA V hV
    letI : Module.Projective Γ(ξ.of.obj.curve.total, V) Γ(A, V) := hSections.2
    have hCoefficients : Module.Flat Γ(ξ.of.obj.curve.total, V) Γ(A, V) := inferInstance
    exact Module.Flat.trans Γ(S.left, U) Γ(ξ.of.obj.curve.total, V) Γ(A, V)
  refine ⟨⟨hF, ?_⟩, fun T g ↦ ?_⟩
  · rw [FiniteLocallyFreeSheaf.isConstantRank_iff]
    intro s
    let K := AlgebraicClosure (S.left.residueField s)
    let φ : Spec (.of K) ⟶ Spec (S.left.residueField s) :=
      Spec.map (CommRingCat.ofHom (algebraMap (S.left.residueField s) K))
    let g : Spec (.of K) ⟶ S.left := φ ≫ S.left.fromSpecResidueField s
    let x₀ : Spec (.of K) := IsLocalRing.closedPoint K
    have hg_apply : g x₀ = s := by
      dsimp only [g]
      rw [Scheme.Hom.comp_apply]
      exact S.left.fromSpecResidueField_apply s _
    let C_K := pullback π g
    let p : C_K ⟶ ξ.of.obj.curve.total := pullback.fst π g
    let π_K : C_K ⟶ Spec (.of K) := pullback.snd π g
    let : C_K.Over (Spec (.of K)) := ⟨π_K⟩
    let A_K := (InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H)
    have hBC : IsIso ((Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := π) (g := g)))).app A) :=
      (acyclicFlatPushforwardComparison (IsPullback.of_hasPullback π g) hDiag A
        hRelativeFlat hAcyclic).1
    let eBC : (Scheme.Modules.pullback g).obj F ≅
        (Scheme.Modules.pushforward π_K).obj A_K.obj :=
      asIso ((Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := π) (g := g)))).app A) ≪≫
        (Scheme.Modules.pushforward π_K).mapIso
          (eqToIso (InvertibleSheaf.pullback_obj_obj p _).symm)
    have hRankPull : FiniteLocallyFreeSheaf.rank (⟨F, hF⟩ : FiniteLocallyFreeSheaf S.left) s =
        FiniteLocallyFreeSheaf.rank ((FiniteLocallyFreeSheaf.pullback g).obj ⟨F, hF⟩) x₀ := by
      rw [FiniteLocallyFreeSheaf.rank_pullback_apply, hg_apply]
    rw [hRankPull, ← FiniteLocallyFreeSheaf.finrank_moduleSpecΓ
      ((FiniteLocallyFreeSheaf.pullback g).obj ⟨F, hF⟩) x₀]
    let eMod : moduleSpecΓFunctor.obj ((FiniteLocallyFreeSheaf.pullback g).obj ⟨F, hF⟩).obj ≅
        moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward π_K).obj A_K.obj) :=
      moduleSpecΓFunctor.mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g ⟨F, hF⟩) ≪≫ eBC)
    let eSec :
        (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward π_K).obj A_K.obj) : Type) ≃ₗ[K]
          Γ(A_K.obj, ⊤) :=
      { toFun := fun x ↦ x
        invFun := fun x ↦ x
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections K C_K A_K.obj r x,
            Scheme.Modules.baseRingToGlobalSections_apply]
          have htop : (Limits.initialOpOfTerminal Limits.isTerminalTop).to
              (Opposite.op (⊤ : (Spec (.of K)).Opens)) = 𝟙 _ := Subsingleton.elim _ _
          change π_K.appTop ((Spec (.of K)).presheaf.map
              ((Limits.initialOpOfTerminal Limits.isTerminalTop).to
                (Opposite.op (⊤ : (Spec (.of K)).Opens)))
              ((Scheme.ΓSpecIso (.of K)).inv r)) • (show Γ(A_K.obj, ⊤) from x) = _
          rw [htop, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
          rfl }
    let eH0 :
        (moduleSpecΓFunctor.obj ((FiniteLocallyFreeSheaf.pullback g).obj ⟨F, hF⟩).obj : Type) ≃ₗ[K]
          Scheme.Modules.Cohomology A_K.obj 0 :=
      (eMod.toLinearEquiv.trans eSec).trans
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv K C_K A_K.obj).symm
    rw [eH0.finrank_eq]
    exact (hGeom K g).2
  · exact (acyclicFlatPushforwardComparison (IsPullback.of_hasPullback π g) hDiag A
      hRelativeFlat hAcyclic).1

end HodgeAtoms
