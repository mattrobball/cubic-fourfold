module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.invertibleSheaf_iso_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.fiber_rank_and_very_ampleness.very_ample_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "Poly(" K "," n ")" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
local notation "PSpace(" K "," n ")" => Proj (Poly(K, n))

/-- The polarization obtained by base-changing a family stable-map polarization is isomorphic to
the polarization of the geometric-fibre map; it therefore has the predicted space of sections and
is very ample. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.fiber_rank_and_very_ampleness"]
theorem stableMapPolarization_fiberRankAndVeryAmple
    (Y : SmoothProjectiveComplexVariety) {N : ℕ}
    (ι : Y.scheme ⟶ PSpace(ℂ, N)) [IsClosedImmersion ι]
    (hι : ι ≫ Proj.toSpecZero (Poly(ℂ, N)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly(ℂ, N) 0))) = Y.structureMap)
    {S : Scheme} (sS : S ⟶ Spec (.of ℂ)) {n : ℕ}
    (ξ : Stack.MarkedMapObject Y.structureMap sS n)
    (hStable : PrestableMap.IsStableMap ξ.of.obj) (d : ℤ) (hd : 0 ≤ d)
    (he : 1 ≤ 3 * d + (n : ℤ) - 2) :
    let e := (3 * d + (n : ℤ) - 2).toNat
    let H : InvertibleSheaf Y.scheme :=
      (InvertibleSheaf.pullback ι).obj
        ⟨Proj.twistingSheaf (Poly(ℂ, N)) 1, standardProjectiveO1_isInvertible N⟩
    let π := ξ.of.obj.curve.toBase
    let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap sS
    (∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (pullback.fst π s ≫ f)).obj H) = d) →
    ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
    let C := pullback π s
    letI : C.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
    let A := (InvertibleSheaf.pullback (pullback.fst π s)).obj
      (stableMapPolarization ξ.of.obj.curve f H)
    Nonempty (stableMapPolarization (ξ.of.obj.pullback s).curve (ξ.of.obj.pullback s).map
      ((InvertibleSheaf.pullback
        (pullback.fst (pullback.snd Y.structureMap sS) s ≫
          pullback.fst Y.structureMap sS)).obj H) ≅ A) ∧
      Module.finrank K Γ(A.obj, ⊤) = e + 1 ∧ IsVeryAmple K C A := by
  intro e H π f hDegree K hK hAlg s
  let p := pullback.fst π s
  let C := pullback π s
  letI : C.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
  let Yₛ := pullback (pullback.snd Y.structureMap sS) s
  letI : Yₛ.Over (Spec (.of K)) :=
    ⟨pullback.snd (pullback.snd Y.structureMap sS) s⟩
  let p_Y : Yₛ ⟶ Y.scheme :=
    pullback.fst (pullback.snd Y.structureMap sS) s ≫ pullback.fst Y.structureMap sS
  have hp_Y : IsPullback p_Y (Yₛ ↘ Spec (.of K)) Y.structureMap (s ≫ sS) :=
    (IsPullback.of_hasPullback (pullback.snd Y.structureMap sS) s).paste_horiz
      (IsPullback.of_hasPullback Y.structureMap sS)
  have hNonemptyYₛ : Nonempty Yₛ := by
    have hY : Nonempty Y.scheme := inferInstance
    have hK' : Nonempty (Spec (.of K)) := inferInstance
    obtain ⟨y⟩ := hY
    obtain ⟨k⟩ := hK'
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := Y.structureMap) (g := s ≫ sS) y k (Subsingleton.elim _ _)
    exact ⟨hp_Y.isoPullback.inv z⟩
  have hi_hom : ι ≫ Proj.toSpecZero (Poly(ℂ, N)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly(ℂ, N) 0))) = Y.structureMap := hι
  let Hₛ : InvertibleSheaf Yₛ := (InvertibleSheaf.pullback p_Y).obj H
  have hHₛ : IsVeryAmple K Yₛ Hₛ := by
    let : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
    exact @closedImmersion_proj_baseChange_isVeryAmple ℂ K _ _ (s ≫ sS) N
      Y.scheme Yₛ _ _ hNonemptyYₛ ι ‹IsClosedImmersion ι› hi_hom p_Y hp_Y Hₛ
      ⟨(Scheme.Modules.pullbackComp p_Y ι).app (Proj.twistingSheaf (Poly(ℂ, N)) 1)⟩
  let ξₛ := ξ.of.obj.pullback s
  have hStableₛ : PrestableMap.IsStableMap ξₛ := hStable.pullback s
  have hGenusₛ : Stack.GenusZero ξₛ.curve.toBase :=
    ξ.of.property.of_isPullback (IsPullback.of_hasPullback π s)
  have hfₛ_eq : ξₛ.map ≫ p_Y = p ≫ f :=
    (PrestableMap.pullback_map_fst_assoc ξ.of.obj s _).trans (Category.assoc _ _ _)
  have hDegₛ : PrestableMap.degree K ξₛ (LineBundleClass.mk Hₛ) = d := by
    have h1 := hDegree K s
    rw [PrestableMap.degree_def, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
    have hiso : ((InvertibleSheaf.pullback ξₛ.map).obj Hₛ).obj ≅
        ((InvertibleSheaf.pullback (p ≫ f)).obj H).obj :=
      (Scheme.Modules.pullbackComp ξₛ.map p_Y).app H.obj ≪≫
        (Scheme.Modules.pullbackCongr hfₛ_eq).app H.obj
    rw [InvertibleSheaf.eulerDegree_congr K hiso]
    exact h1
  have hdNat : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
  have hDegₛ' : PrestableMap.degree K ξₛ (LineBundleClass.mk Hₛ) = (d.toNat : ℤ) := by
    simpa [hdNat] using hDegₛ
  have he1 : 1 ≤ e := by omega
  have hFormula : e + 2 = 3 * d.toNat + n := by
    dsimp only [e]
    have hNat : ((3 * d + (n : ℤ) - 2).toNat : ℤ) = 3 * d + (n : ℤ) - 2 :=
      Int.toNat_of_nonneg (by omega)
    omega
  have hCoh := fiberCohomology (K := K) (Y := Yₛ) n d.toNat e ξₛ.curve ξₛ.map ξₛ.w
    Hₛ hHₛ hDegₛ' hFormula he1 hGenusₛ hStableₛ
  let A := (InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H)
  have hPolIso : stableMapPolarization ξₛ.curve ξₛ.map Hₛ ≅ A := by
    have h1 : A ≅ stableMapPolarization ξₛ.curve (p ≫ f) H :=
      Stack.stableMapPolarizationPullbackIso ξ.of.obj.curve ξₛ.curve
        (IsPullback.of_hasPullback π s)
        (fun idx => PointedPrestableFamily.pullback_marking_fst ξ.of.obj.curve s idx)
        rfl H
    have h2 : stableMapPolarization ξₛ.curve ξₛ.map Hₛ ≅
        stableMapPolarization ξₛ.curve (p ≫ f) H := by
      dsimp only [stableMapPolarization]
      refine InvertibleSheaf.tensorProductCongrRight ?_
      let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
      have hHₛ3 : InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct Hₛ Hₛ) Hₛ ≅
          (InvertibleSheaf.pullback p_Y).obj H₃ :=
        (InvertibleSheaf.tensorProductCongrLeft
          (InvertibleSheaf.pullbackTensorProductIso p_Y H H).symm) ≪≫
          (InvertibleSheaf.pullbackTensorProductIso p_Y
            (InvertibleSheaf.tensorProduct H H) H).symm
      have hPull3 : ((InvertibleSheaf.pullback ξₛ.map).obj
          ((InvertibleSheaf.pullback p_Y).obj H₃)).obj ≅
          ((InvertibleSheaf.pullback (p ≫ f)).obj H₃).obj :=
        (Scheme.Modules.pullbackComp ξₛ.map p_Y).app H₃.obj ≪≫
          (Scheme.Modules.pullbackCongr hfₛ_eq).app H₃.obj
      let ePull3 : (InvertibleSheaf.pullback ξₛ.map).obj
          ((InvertibleSheaf.pullback p_Y).obj H₃) ≅
          (InvertibleSheaf.pullback (p ≫ f)).obj H₃ :=
        { hom := ObjectProperty.homMk hPull3.hom
          inv := ObjectProperty.homMk hPull3.inv
          hom_inv_id := by apply ObjectProperty.hom_ext; exact hPull3.hom_inv_id
          inv_hom_id := by apply ObjectProperty.hom_ext; exact hPull3.inv_hom_id }
      exact ((InvertibleSheaf.pullback ξₛ.map).mapIso hHₛ3) ≪≫ ePull3
    exact h2 ≪≫ h1.symm
  have hRank : Module.finrank K Γ(A.obj, ⊤) = e + 1 := by
    obtain ⟨hObj⟩ := invertibleSheaf_iso_obj
      (stableMapPolarization ξₛ.curve ξₛ.map Hₛ) A hPolIso
    rw [← Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections K A.obj]
    calc
      Module.finrank K (Scheme.Modules.Cohomology A.obj 0) =
          Module.finrank K (Scheme.Modules.Cohomology
            (stableMapPolarization ξₛ.curve ξₛ.map Hₛ).obj 0) :=
        (LinearEquiv.finrank_eq
          (Scheme.Modules.cohomologyBaseLinearEquivOfIso K hObj 0)).symm
      _ = e + 1 := hCoh.2.1
  have hOver : (inferInstance : C.Over (Spec (.of K))) = ξₛ.curve.instOverTotal := by
    rfl
  have hVeryₛ : @IsVeryAmple K hK C ξₛ.curve.instOverTotal
      (stableMapPolarization ξₛ.curve ξₛ.map Hₛ) := by
    change @IsVeryAmple K hK ξₛ.curve.total ξₛ.curve.instOverTotal
      (stableMapPolarization ξₛ.curve ξₛ.map Hₛ)
    exact hCoh.2.2
  have hVery : IsVeryAmple K C A :=
    isVeryAmple_of_iso (inferInstance : C.Over (Spec (.of K)))
      ξₛ.curve.instOverTotal hPolIso hOver hVeryₛ
  exact ⟨⟨hPolIso⟩, hRank, hVery⟩

end HodgeAtoms
