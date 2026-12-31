module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Pi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece

import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import TauCeti.AlgebraicTopology.TopologicalSimplex
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Separation.Sigma

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open AlgebraicGeometry.ComplexPoint
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- Restriction to the finitely many integral open-and-closed components identifies the
componentwise Hodge pieces with the coordinatewise pieces. -/
@[blueprint "componentwise_betti_pieces_span_clopen_components"]
theorem componentwiseBettiPiecesSpanClopenComponents
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom] :
    ∃ n : ℕ, ∃ Y : Fin n → Over (Spec (CommRingCat.of ℂ)),
      ∃ j : ∀ i, Y i ⟶ X,
      ∃ e :
          (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))) ≃ₗ[ℂ]
            (∀ i, ℂ ⊗[ℚ]
              (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Y i))) k : Type))),
        (∀ i, IsOpenImmersion (j i).left ∧ IsClosedImmersion (j i).left ∧
          AlgebraicGeometry.IsIntegral (Y i).left ∧ Smooth (Y i).hom ∧ IsProjective (Y i).hom) ∧
        (∀ (i : Fin n) (x : ℂ ⊗[ℚ]
            (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))),
          e x i =
            ((DirectSum.lmap (fun k : ℕ =>
              cohomologyMap ℚ k
                (TopCat.ofHom (Point.continuousMap (j i))))).baseChange ℂ) x) ∧
        (∀ pq : ℤ × ℤ,
          Submodule.map e.toLinearMap (componentwiseBettiHodgePiece X pq) =
            Submodule.pi Set.univ (fun i => componentwiseBettiHodgePiece (Y i) pq)) := by
  classical
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  have hopen : ∀ x : X.left, IsOpen (connectedComponent x) := by
    intro x
    rw [← isClosed_compl_iff]
    have hc : (connectedComponent x)ᶜ =
        ⋃₀ {Z ∈ irreducibleComponents X.left | Disjoint Z (connectedComponent x)} := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_sUnion, Set.mem_ofPred_eq]
      constructor
      · intro hy
        refine ⟨irreducibleComponent y,
          ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩, mem_irreducibleComponent⟩
        have h1 : irreducibleComponent y ⊆ connectedComponent y :=
          isIrreducible_irreducibleComponent.2.isPreconnected.subset_connectedComponent
            mem_irreducibleComponent
        have h2 : Disjoint (connectedComponent y) (connectedComponent x) :=
          connectedComponent_disjoint fun h => hy (h ▸ mem_connectedComponent)
        exact h2.mono_left h1
      · rintro ⟨Z, ⟨-, hZ⟩, hyZ⟩ hy
        exact Set.disjoint_left.mp hZ hyZ hy
    rw [hc, Set.sUnion_eq_biUnion]
    have hfin : {Z | Z ∈ irreducibleComponents X.left ∧ Disjoint Z (connectedComponent x)}.Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset fun Z hZ => hZ.1
    exact hfin.isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
  have : DiscreteTopology (ConnectedComponents X.left) :=
    ConnectedComponents.discreteTopology_iff.mpr hopen
  have : Finite (ConnectedComponents X.left) := finite_of_compact_of_discrete
  let U : ConnectedComponents X.left → X.left.Opens := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have hUset : ∀ x : X.left,
      (U (ConnectedComponents.mk x) : Set X.left) = connectedComponent x :=
    fun x => connectedComponents_preimage_singleton
  have hY : ∀ c,
      IsOpenImmersion (openInclusion X (U c)).left ∧
      IsClosedImmersion (openInclusion X (U c)).left ∧
      AlgebraicGeometry.IsIntegral (openScheme X (U c)).left ∧
      Smooth (openScheme X (U c)).hom ∧
      IsProjective (openScheme X (U c)).hom := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hVset := hUset x
    generalize U (ConnectedComponents.mk x) = V at hVset ⊢
    have hrange : Set.range V.ι = connectedComponent x := by
      rw [Scheme.Opens.range_ι, hVset]
    have hS : Smooth (V.ι ≫ X.hom) := inferInstance
    have hne : Nonempty V.toScheme :=
      ⟨⟨x, by rw [← SetLike.mem_coe, hVset]; exact mem_connectedComponent⟩⟩
    have : ConnectedSpace V.toScheme := by
      have hpre : _root_.IsPreconnected (Set.univ : Set V.toScheme) := by
        have := isPreconnected_connectedComponent (x := x)
        rw [← hrange, ← Set.image_univ] at this
        exact V.isOpenEmbedding.isInducing.isPreconnected_image.mp this
      exact { isPreconnected_univ := hpre, toNonempty := hne }
    have : IrreducibleSpace V.toScheme :=
      irreducibleSpace_of_smooth_connectedSpace (K := ℂ) (X := V.toScheme) (V.ι ≫ X.hom)
    have : AlgebraicGeometry.IsReduced V.toScheme := isReduced_of_smooth (V.ι ≫ X.hom)
    have hint : AlgebraicGeometry.IsIntegral V.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
    have hcl : IsClosedImmersion V.ι :=
      IsClosedImmersion.of_isPreimmersion V.ι (by rw [hrange]; exact isClosed_connectedComponent)
    obtain ⟨P⟩ := (inferInstance : IsProjective X.hom).nonempty_presentation
    have := P.isClosedImmersion
    refine ⟨(inferInstance : IsOpenImmersion V.ι), hcl, hint, hS, ?_⟩
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := V.ι ≫ P.immersion
              immersion_toBase := by simp [P.immersion_toBase] }⟩⟩
  let n : ℕ := Nat.card (ConnectedComponents X.left)
  let eIdx : Fin n ≃ ConnectedComponents X.left := (Finite.equivFin _).symm
  let Y : Fin n → Over (Spec (CommRingCat.of ℂ)) := fun i => openScheme X (U (eIdx i))
  let j : ∀ i, Y i ⟶ X := fun i => openInclusion X (U (eIdx i))
  let restr : ∀ i,
      (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))) →ₗ[ℂ]
        (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Y i))) k : Type))) :=
    fun i =>
      (DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (j i))))).baseChange ℂ
  have hbij : Function.Bijective (LinearMap.pi restr) := by
    let S : Fin n → TopCat.{0} := fun i => TopCat.of (ComplexPoint (Y i))
    let inc : ∀ i : Fin n, S i ⟶ TopCat.of (ComplexPoint X) := fun i =>
      TopCat.ofHom (Point.continuousMap (j i))
    have hpair : Pairwise fun i₁ i₂ : Fin n =>
        Disjoint (U (eIdx i₁)).carrier (U (eIdx i₂)).carrier := by
      intro i₁ i₂ hne
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      have h1 : ConnectedComponents.mk z = eIdx i₁ := hz₁
      have h2 : ConnectedComponents.mk z = eIdx i₂ := hz₂
      exact hne (eIdx.injective (h1.symm.trans h2))
    have hcoverPt : ∀ z : ComplexPoint X, ∃ i : Fin n, z ∈ Point.overOpen (U (eIdx i)) := by
      intro z
      refine ⟨eIdx.symm (ConnectedComponents.mk z.underlying), ?_⟩
      change ConnectedComponents.mk z.underlying ∈ ({eIdx (eIdx.symm (ConnectedComponents.mk z.underlying))} : Set _)
      simp
    let φ : (Σ i : Fin n, S i) → ComplexPoint X := fun p =>
      Point.map (j p.1) p.2
    have hφ_cont : Continuous φ :=
      continuous_sigma fun i => Point.continuous_map (j i)
    have hφ_inj : Function.Injective φ := by
      intro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hxy
      have hx₁ : (φ ⟨i₁, x₁⟩).underlying ∈ (U (eIdx i₁)).carrier := by
        change (Point.map (openInclusion X (U (eIdx i₁))) x₁).underlying ∈ U (eIdx i₁)
        rw [Point.underlying_map]
        exact x₁.underlying.property
      have hx₂ : (φ ⟨i₂, x₂⟩).underlying ∈ (U (eIdx i₂)).carrier := by
        change (Point.map (openInclusion X (U (eIdx i₂))) x₂).underlying ∈ U (eIdx i₂)
        rw [Point.underlying_map]
        exact x₂.underlying.property
      have hij : i₁ = i₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hpair hne) hx₁ (hxy ▸ hx₂)
      subst hij
      have hx : x₁ = x₂ := (ComplexPoint.isOpenEmbedding_map_open X (U (eIdx i₁))).injective hxy
      subst hx
      rfl
    have hφ_surj : Function.Surjective φ := by
      intro z
      obtain ⟨i, hi⟩ := hcoverPt z
      refine ⟨⟨i, ComplexPoint.asOpenPoint X (U (eIdx i)) z hi⟩, ?_⟩
      exact (ComplexPoint.openEquiv X (U (eIdx i))).apply_symm_apply ⟨z, hi⟩ |> congrArg Subtype.val
    have hφ_open : IsOpenMap φ := by
      intro W hW
      rw [isOpen_sigma_iff] at hW
      have hEq : φ '' W = ⋃ i : Fin n,
          (Point.map (j i)) '' ((fun x : S i => (⟨i, x⟩ : Σ a : Fin n, S a)) ⁻¹' W) := by
        ext z
        simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Sigma.exists]
        rfl
      rw [hEq]
      exact isOpen_iUnion fun i =>
        (ComplexPoint.isOpenEmbedding_map_open X (U (eIdx i))).isOpenMap _ (hW i)
    let eEquiv : (Σ i : Fin n, S i) ≃ ComplexPoint X := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    let eHomeo : (Σ i : Fin n, S i) ≃ₜ ComplexPoint X :=
      { toEquiv := eEquiv
        continuous_toFun := hφ_cont
        continuous_invFun := continuous_def.mpr fun W hW => by
          have hpre : eEquiv.symm ⁻¹' W = φ '' W := by
            ext z
            simp only [Set.mem_preimage, Set.mem_image]
            constructor
            · intro hz
              exact ⟨eEquiv.symm z, hz, eEquiv.apply_symm_apply z⟩
            · rintro ⟨p, hp, rfl⟩
              change eEquiv.symm (eEquiv p) ∈ W
              rwa [eEquiv.symm_apply_apply]
          change IsOpen (eEquiv.symm ⁻¹' W)
          rw [hpre]
          exact hφ_open W hW }
    let eTop : TopCat.of (Σ i : Fin n, S i) ≅ TopCat.of (ComplexPoint X) :=
      TopCat.isoOfHomeo eHomeo
    have heComp : ∀ i : Fin n, TopCat.sigmaι S i ≫ eTop.hom = inc i := by
      intro i
      ext x
      rfl
    let : CategoryTheory.Linear ℚ (ModuleCat.{0} ℚ) := ModuleCat.Algebra.instLinear
    have hdeg : ∀ k : ℕ,
        Function.Bijective (LinearMap.pi fun i : Fin n => cohomologyMap ℚ k (inc i)) := by
      intro k
      let isLimSigma := TauCeti.isLimitFanSingularCohomology S (ModuleCat.{0} ℚ)
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
      let eCoh : (TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k ≅
          (TopCat.of (Σ i : Fin n, S i)).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k :=
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k).mapIso
          eTop.op
      have heProj : ∀ i : Fin n,
          eCoh.hom ≫ TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) (TopCat.sigmaι S i) k =
            TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) (inc i) k := by
        intro i
        change ((TauCeti.singularCohomologyFunctor _ _ _ k).map eTop.hom.op ≫
          (TauCeti.singularCohomologyFunctor _ _ _ k).map (TopCat.sigmaι S i).op) = _
        rw [← Functor.map_comp, ← op_comp, heComp i]
        rfl
      let F : Limits.Fan fun i : Fin n =>
          (S i).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k :=
        Limits.Fan.mk
          ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
          (fun i => TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) (inc i) k)
      let coneIso :
          (Limits.Fan.mk
              ((TopCat.of (Σ i : Fin n, S i)).singularCohomology
                (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
              (fun i => TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
                (M := ModuleCat.of ℚ ℚ) (TopCat.sigmaι S i) k) :
            Limits.Fan fun i : Fin n =>
              (S i).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) ≅ F :=
        { hom :=
            { hom := eCoh.inv
              w := fun ⟨a⟩ => by
                change eCoh.inv ≫ TopCat.singularCohomologyMap (inc a) k =
                  TopCat.singularCohomologyMap (TopCat.sigmaι S a) k
                rw [Iso.inv_comp_eq]
                exact (heProj a).symm }
          inv :=
            { hom := eCoh.hom
              w := fun ⟨a⟩ => heProj a }
          hom_inv_id := Limits.ConeMorphism.ext _ _ eCoh.inv_hom_id
          inv_hom_id := Limits.ConeMorphism.ext _ _ eCoh.hom_inv_id }
      let isLimX : Limits.IsLimit F := Limits.IsLimit.ofIsoLimit isLimSigma coneIso
      have hTCBij : Function.Bijective
          (fun c : (TopCat.of (ComplexPoint X)).singularCohomology
              (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k =>
            fun i : Fin n =>
              (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
                (M := ModuleCat.of ℚ ℚ) (inc i) k).hom c) := by
        constructor
        · intro x y hxy
          have hm : (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt x) :
                ModuleCat.of ℚ ℚ ⟶ F.pt) =
              (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt y) :
                ModuleCat.of ℚ ℚ ⟶ F.pt) := by
            apply isLimX.hom_ext
            intro ⟨i⟩
            have hxyi : (F.π.app ⟨i⟩).hom x = (F.π.app ⟨i⟩).hom y := congrFun hxy i
            apply ModuleCat.hom_ext
            apply LinearMap.ext_ring
            change (F.π.app ⟨i⟩).hom ((LinearMap.toSpanSingleton ℚ F.pt x) 1) =
              (F.π.app ⟨i⟩).hom ((LinearMap.toSpanSingleton ℚ F.pt y) 1)
            simpa [LinearMap.toSpanSingleton_apply_one] using hxyi
          have h1 : (LinearMap.toSpanSingleton ℚ F.pt x) 1 =
              (LinearMap.toSpanSingleton ℚ F.pt y) 1 :=
            congrArg (fun f => f.hom (1 : ℚ)) hm
          simpa [LinearMap.toSpanSingleton_apply_one] using h1
        · intro t
          let cone : Limits.Fan fun i : Fin n =>
              (S i).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k :=
            Limits.Fan.mk (ModuleCat.of ℚ ℚ) fun i =>
              ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (t i))
          refine ⟨(isLimX.lift cone).hom (1 : ℚ), funext fun i => ?_⟩
          have hfac := congrArg (fun f => f.hom (1 : ℚ)) (isLimX.fac cone ⟨i⟩)
          have hcone : (cone.π.app ⟨i⟩).hom (1 : ℚ) = t i :=
            LinearMap.toSpanSingleton_apply_one ℚ _ (t i)
          rw [hcone] at hfac
          exact hfac
      let cmpX := HodgeAtoms.cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) k
      let cmpS (i : Fin n) := HodgeAtoms.cochainModelComparison ℚ (S i) k
      have hnat : ∀ (i : Fin n) (a : Cohomology ℚ (TopCat.of (ComplexPoint X)) k),
          (cmpS i).hom (cohomologyMap ℚ k (inc i) a) =
            TopCat.singularCohomologyMap (inc i) k (cmpX.hom a) := by
        intro i a
        let E (T : TopCat.{0}) := (_root_.bettiHcCochainIso ℚ T).symm
        have hsq : singularCochainComplexMap ℚ (inc i) ≫ (E (S i)).hom =
            (E (TopCat.of (ComplexPoint X))).hom ≫ TopCat.singularCochainComplexMap (inc i) := by
          ext
          rfl
        change ((HomologicalComplex.homologyMap (singularCochainComplexMap ℚ (inc i)) k) ≫
          HomologicalComplex.homologyMap (E (S i)).hom k) a =
          (HomologicalComplex.homologyMap (E (TopCat.of (ComplexPoint X))).hom k ≫
            HomologicalComplex.homologyMap (TopCat.singularCochainComplexMap (inc i)) k) a
        rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hsq]
      constructor
      · intro x y hxy
        have h1 : cmpX.hom x = cmpX.hom y := hTCBij.1 (funext fun i => by
          dsimp only
          have hxy_i : cohomologyMap ℚ k (inc i) x = cohomologyMap ℚ k (inc i) y := congrFun hxy i
          change (TopCat.singularCohomologyMap (inc i) k) (cmpX.hom x) =
            (TopCat.singularCohomologyMap (inc i) k) (cmpX.hom y)
          rw [← hnat i x, ← hnat i y, hxy_i])
        have hx := ConcreteCategory.congr_hom cmpX.hom_inv_id x
        have hy := ConcreteCategory.congr_hom cmpX.hom_inv_id y
        exact hx.symm.trans ((congrArg cmpX.inv h1).trans hy)
      · intro t
        obtain ⟨cTC, hcTC⟩ := hTCBij.2 (fun i => (cmpS i).hom (t i))
        refine ⟨cmpX.inv cTC, funext fun i => ?_⟩
        have h1 := hnat i (cmpX.inv cTC)
        have hinv : cmpX.hom (cmpX.inv cTC) = cTC :=
          ConcreteCategory.congr_hom cmpX.inv_hom_id cTC
        rw [hinv] at h1
        have hEq : (cmpS i).hom (cohomologyMap ℚ k (inc i) (cmpX.inv cTC)) =
            (cmpS i).hom (t i) := h1.trans (congrFun hcTC i)
        have hL := ConcreteCategory.congr_hom (cmpS i).hom_inv_id
          (cohomologyMap ℚ k (inc i) (cmpX.inv cTC))
        have hR := ConcreteCategory.congr_hom (cmpS i).hom_inv_id (t i)
        exact hL.symm.trans ((congrArg (cmpS i).inv hEq).trans hR)
    let fQ : (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) →ₗ[ℚ]
        (∀ i : Fin n, ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Y i))) k : Type)) :=
      LinearMap.pi fun i => DirectSum.lmap fun k => cohomologyMap ℚ k (inc i)
    have hQ : Function.Bijective fQ := by
      let eDeg (k : ℕ) :=
        LinearEquiv.ofBijective (LinearMap.pi fun i : Fin n => cohomologyMap ℚ k (inc i)) (hdeg k)
      constructor
      · intro x y hxy
        apply DFinsupp.ext
        intro k
        apply (hdeg k).1
        funext i
        have hi := congrArg (fun g => g i k) hxy
        simpa [fQ, LinearMap.pi_apply, DirectSum.lmap_apply] using hi
      · intro t
        let s : Finset ℕ := Finset.univ.biUnion fun i : Fin n => (t i).support
        let x : ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type) :=
          ∑ k ∈ s, DirectSum.of _ k ((eDeg k).symm fun i => t i k)
        refine ⟨x, funext fun i => DFinsupp.ext fun m => ?_⟩
        have hsum : ∀ (u : Finset ℕ)
            (g : ℕ → ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)),
            (∑ k ∈ u, g k) m = ∑ k ∈ u, (g k) m := by
          intro u g
          induction u using Finset.cons_induction with
          | empty => simp
          | cons a u ha ih => simp
        have hxm : x m = if m ∈ s then (eDeg m).symm (fun a => t a m) else 0 := by
          change (∑ k ∈ s, DirectSum.of _ k ((eDeg k).symm fun a => t a k)) m = _
          rw [hsum]
          by_cases hm : m ∈ s
          · rw [Finset.sum_eq_single m]
            · simp [hm, DirectSum.of_eq_same]
            · intro b _ hbm
              exact DirectSum.of_eq_of_ne _ _ _ hbm.symm
            · intro hnot
              exact absurd hm hnot
          · rw [Finset.sum_eq_zero]
            · simp [hm]
            · intro b hb
              have hbm : b ≠ m := fun h => hm (h ▸ hb)
              exact DirectSum.of_eq_of_ne _ _ _ hbm.symm
        change (DirectSum.lmap (fun k => cohomologyMap ℚ k (inc i)) x) m = t i m
        rw [DirectSum.lmap_apply, hxm]
        by_cases hm : m ∈ s
        · simp only [hm, ↓reduceIte]
          exact congrFun ((eDeg m).apply_symm_apply fun a => t a m) i
        · simp only [hm, ↓reduceIte, map_zero]
          have hnot : m ∉ (t i).support := fun h =>
            hm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
          exact (DFinsupp.notMem_support_iff.mp hnot).symm
    let eQ := LinearEquiv.ofBijective fQ hQ
    let eC := (eQ.baseChange ℚ ℂ _ _).trans
      (TensorProduct.piRight ℚ ℂ ℂ
        (fun i => ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Y i))) k : Type)))
    have hEqC : LinearMap.pi restr = eC.toLinearMap := by
      apply LinearMap.ext
      intro z
      refine TensorProduct.inductionOn
        (motive := fun z => LinearMap.pi restr z = eC.toLinearMap z) z ?_ ?_
      · intro c v
        funext i
        simp [eC, eQ, fQ, restr, inc, LinearEquiv.baseChange_tmul, TensorProduct.piRight_apply,
          TensorProduct.piRightHom_tmul]
      · intro z₁ z₂ hz₁ hz₂
        simp [hz₁, hz₂]
    rw [hEqC]
    exact eC.bijective
  let e := LinearEquiv.ofBijective (LinearMap.pi restr) hbij
  have hpull_comp {Z W : Over (Spec (CommRingCat.of ℂ))} (a : Z ⟶ W) (b : W ⟶ X) :
      ((DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (a ≫ b))))).baseChange ℂ) =
        (((DirectSum.lmap (fun k : ℕ =>
          cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap a)))).baseChange ℂ) ∘ₗ
          ((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap b)))).baseChange ℂ)) := by
    have hcont : Point.continuousMap (a ≫ b) =
        (Point.continuousMap b).comp (Point.continuousMap a) := by
      apply ContinuousMap.ext
      intro z
      exact Point.map_comp_apply a b z
    have htop : TopCat.ofHom (Point.continuousMap (a ≫ b)) =
        TopCat.ofHom (Point.continuousMap a) ≫ TopCat.ofHom (Point.continuousMap b) := by
      rw [hcont]
      exact (TopCat.ofHom_comp (Point.continuousMap a) (Point.continuousMap b)).symm
    rw [← LinearMap.baseChange_comp, ← DirectSum.lmap_comp]
    congr 1
    congr 1
    funext k
    rw [htop, cohomologyMap_comp]
  have hchar : ∀ (pq : ℤ × ℤ)
      (x : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))),
      x ∈ componentwiseBettiHodgePiece X pq ↔
        ∀ i, restr i x ∈ componentwiseBettiHodgePiece (Y i) pq := by
    intro pq x
    constructor
    · intro hx i
      have hx' : x ∈ componentwiseBettiHodgePiece X pq := hx
      unfold componentwiseBettiHodgePiece at hx'
      simp only [Submodule.mem_iInf] at hx'
      unfold componentwiseBettiHodgePiece
      simp only [Submodule.mem_iInf]
      intro W κ hOi hCi hI hS hP
      have := hI
      have := hS
      have := hP
      have : IsOpenImmersion κ.left := hOi
      have : IsClosedImmersion κ.left := hCi
      have : IsOpenImmersion (j i).left := (hY (eIdx i)).1
      have : IsClosedImmersion (j i).left := (hY (eIdx i)).2.1
      have : IsOpenImmersion (κ ≫ j i).left := by
        rw [Over.comp_left]
        exact IsOpenImmersion.comp κ.left (j i).left
      have : IsClosedImmersion (κ ≫ j i).left := by
        rw [Over.comp_left]
        infer_instance
      have hmem := hx' W (κ ≫ j i) inferInstance inferInstance hI hS hP
      have hcomp := hpull_comp κ (j i)
      simpa [restr, hcomp] using hmem
    · intro hx
      unfold componentwiseBettiHodgePiece
      simp only [Submodule.mem_iInf]
      intro Z ι hOi hCi hI hS hP
      have := hI
      have := hS
      have := hP
      have : IsOpenImmersion ι.left := hOi
      have : IsClosedImmersion ι.left := hCi
      obtain ⟨z0⟩ : Nonempty Z.left := inferInstance
      let y : X.left := ι.left z0
      have hy : y ∈ Set.range ι.left := ⟨z0, rfl⟩
      have hrange_conn : _root_.IsConnected (Set.range ι.left) :=
        isConnected_range (Scheme.Hom.continuous ι.left)
      have hrange_cl : IsClopen (Set.range ι.left) :=
        ⟨ι.left.isClosedEmbedding.isClosed_range, IsOpenImmersion.isOpen_range ι.left⟩
      have hsub : Set.range ι.left ⊆ connectedComponent y :=
        hrange_conn.isPreconnected.subset_connectedComponent hy
      have hsup : connectedComponent y ⊆ Set.range ι.left :=
        isPreconnected_connectedComponent.subset_isClopen hrange_cl
          ⟨y, mem_connectedComponent, hy⟩
      have hrange_eq : Set.range ι.left = connectedComponent y :=
        Set.Subset.antisymm hsub hsup
      let c : ConnectedComponents X.left := ConnectedComponents.mk y
      let i : Fin n := eIdx.symm c
      have : IsOpenImmersion (j i).left := (hY (eIdx i)).1
      have : IsClosedImmersion (j i).left := (hY (eIdx i)).2.1
      have hrange_j : Set.range (j i).left = Set.range ι.left := by
        have hUc : (U (eIdx i) : Set X.left) = connectedComponent y := by
          simpa [c, i, eIdx] using hUset y
        simp only [j, openInclusion, Y, Over.homMk_left]
        rw [Scheme.Opens.range_ι, hUc, hrange_eq]
      have hrange_sub : Set.range ι.left ⊆ Set.range (j i).left := by
        rw [hrange_j]
      let lift : Z.left ⟶ (Y i).left := IsOpenImmersion.lift (j i).left ι.left hrange_sub
      have hfac : lift ≫ (j i).left = ι.left :=
        IsOpenImmersion.lift_fac (j i).left ι.left hrange_sub
      have hliftO : IsOpenImmersion lift := inferInstance
      have hliftC : IsClosedImmersion lift := by
        have : IsClosedImmersion (lift ≫ (j i).left) := by
          simpa [hfac] using (inferInstance : IsClosedImmersion ι.left)
        exact IsClosedImmersion.of_comp_isClosedImmersion lift (j i).left
      let κ : Z ⟶ Y i := Over.homMk lift <| by
        rw [show (Y i).hom = (j i).left ≫ X.hom by simp [Y, j, openScheme, openInclusion]]
        rw [← Category.assoc, hfac]
        exact Over.w ι
      have hκj : κ ≫ j i = ι := by
        apply Over.OverMorphism.ext
        simp [κ, Over.comp_left, hfac]
      have hYi := hx i
      unfold componentwiseBettiHodgePiece at hYi
      simp only [Submodule.mem_iInf] at hYi
      have hmem := hYi Z κ hliftO hliftC hI hS hP
      have hcomp := hpull_comp κ (j i)
      rw [Submodule.mem_comap, ← hκj, hcomp]
      exact hmem
  refine ⟨n, Y, j, e, ?_, ?_, ?_⟩
  · intro i
    simpa [Y, j] using hY (eIdx i)
  · intro i x
    simp [e, LinearEquiv.ofBijective_apply, LinearMap.pi_apply, restr]
  · intro pq
    ext y
    simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, hx, rfl⟩
      intro i
      have hx' := (hchar pq x).1 hx i
      simpa [e, LinearEquiv.ofBijective_apply, LinearMap.pi_apply, restr] using hx'
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      apply (hchar pq (e.symm y)).2
      intro i
      have hyi : restr i (e.symm y) = y i := congrFun (e.apply_symm_apply y) i
      simpa [hyi] using hy i

end HodgeAtoms.TwistInvariance
