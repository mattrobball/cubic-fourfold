module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.bihomogeneous_hilbert_polynomial
public import HodgeAtoms.Nodes.def.concept.castelnuovo_mumford_regular_ideal_sheaf
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_map
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.pushforward_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_very_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sigma_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fibre_segre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import Hironaka.AnalyticSpace.KSpace
import Mathlib.Analysis.RCLike.Lemmas
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits Scheme.Modules
open scoped MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

namespace HodgeAtoms

/-- The stable-map polarization gives the bounded projective realization of genus-zero stable
maps, with the uniform degree and Hilbert polynomial data. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding"]
theorem boundedPolarizationEmbedding
    (n : ℕ) (d : ℤ) (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (S : Over (Spec (.of ℂ)))
    (ξ : ObjectProperty.FullSubcategory fun η : Stack.MarkedMapObject Y.structureMap S.hom n =>
      TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap η.of.obj)
    (hDeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let p := pullback.fst ξ.obj.of.obj.curve.toBase s
      let f := ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom
      let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
      letI : (pullback ξ.obj.of.obj.curve.toBase s).Over (Spec (.of K)) :=
        ⟨pullback.snd ξ.obj.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (p ≫ f)).obj H) = d) :
    let e : ℤ := 3 * d + n - 2
    let r : ℕ := Nat.succ e.toNat
    let P : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.C (e : ℚ) * MvPolynomial.X 0 +
        MvPolynomial.C (d : ℚ) * MvPolynomial.X 1 + MvPolynomial.C (1 : ℚ)
    let segreValue : ℕ → ℤ := fun m => (e + d) * (m : ℤ) + 1
    let π := ξ.obj.of.obj.curve.toBase
    let f := ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom
    let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
    let A := stableMapPolarization ξ.obj.of.obj.curve f H
    -- Component degrees and the two bounds on a nonempty base.
    (Nonempty S.left → 0 ≤ d ∧ 1 ≤ e) ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
        let C := (ξ.obj.of.obj.pullback s).curve
        let p := pullback.fst π s
        let Aₛ := (InvertibleSheaf.pullback p).obj A
        letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
        let nodal := prestableFamily_geometricFiber_nodal π K s
        letI : IsReduced C.total := nodal.1
        incidenceGraphIsTree (dualGraph K C.total C.toBase nodal.2.1 (by
          intro x hx _ algebra hAlgebra
          subst hAlgebra
          exact nodal.2.2 x hx)) ∧
        InvertibleSheaf.eulerDegree K Aₛ = e ∧
          ∀ (v : Set C.total) (hv : v ∈ irreducibleComponents C.total),
            let g := C.total.fromSpecResidueField hv.1.genericPoint
            let ν := g.fromNormalization
            letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
            let s_v := {x : g.normalization | ν x ∉ C.toBase.smoothLocus ∨
              ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}.ncard
            let d_v := InvertibleSheaf.eulerDegree K
              ((InvertibleSheaf.pullback (ν ≫ p ≫ f)).obj H)
            let a_v := InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj Aₛ)
            (∃ j : g.normalization ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
              j.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
                Spec.map (CommRingCat.ofHom
                  (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) =
                ν ≫ C.toBase) ∧
            0 ≤ d_v ∧ a_v = -2 + (s_v : ℤ) + 3 * d_v ∧ 1 ≤ a_v) ∧
    (0 ≤ d → 1 ≤ e →
      -- Fibre cohomology and very ampleness.
      (∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
        let Cₛ := pullback π s
        letI : Cₛ.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
        let Aₛ := (InvertibleSheaf.pullback (pullback.fst π s)).obj A
        Subsingleton (Scheme.Modules.Cohomology Aₛ.obj 1) ∧
          Module.finrank K (Scheme.Modules.Cohomology Aₛ.obj 0) = r ∧
          IsVeryAmple K Cₛ Aₛ) ∧
      -- Direct image, base change, and the relative evaluation morphism.
      let E := (Scheme.Modules.pushforward π).obj A.obj
      let ev := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj
      (∃ hE : Scheme.Modules.isFiniteLocallyFree _ E,
        FiniteLocallyFreeSheaf.isConstantRank S.left r ⟨E, hE⟩) ∧
      (∀ (T : Scheme) (g : T ⟶ S.left),
        IsIso ((Scheme.Modules.pushforwardBaseChange
          (CommSq.mk (pullback.condition (f := π) (g := g)))).app A.obj)) ∧
      let hf : f ≫ Y.structureMap = π ≫ S.hom := by
        change (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom) ≫ Y.structureMap =
          π ≫ S.hom
        rw [Category.assoc, pullback.condition, ← Category.assoc, ξ.obj.of.obj.w]
      letI : A.obj.IsQuasicoherent := inferInstance
      letI : E.IsQuasicoherent := inferInstance
      ∃ (hEv : Epi ev) (hA : IsIso A.obj.projectiveBundleπ),
        let j := @inv _ _ _ _ A.obj.projectiveBundleπ hA ≫
          @Scheme.Modules.projectiveBundleMap _ _ π E A.obj inferInstance inferInstance ev hEv
        ∃ hj : j ≫ E.projectiveBundleπ = π,
          IsClosedImmersion (pullback.lift (f := E.projectiveBundleπ ≫ S.hom)
            (g := Y.structureMap) j f (by rw [← Category.assoc, hj, hf])) ∧
          -- Use each chosen basis to express the fibre immersion in standard coordinates.
          ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
            let T := Spec (.of K)
            let Cₛ := pullback π s
            let p := pullback.fst π s
            let u := pullback.snd π s
            letI : Cₛ.Over T := ⟨u⟩
            let Aₛ := (InvertibleSheaf.pullback p).obj A
            let Hₛ := (InvertibleSheaf.pullback (p ≫ f)).obj H
            let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin r) K
            let q := Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap K (𝒜 0)))
            ∀ b : Module.Basis (Fin r) K Γ(Aₛ.obj, ⊤),
              ∃ (jₛ : Cₛ ⟶ Proj 𝒜) (hjₛ : IsClosedImmersion jₛ)
                (hjBase : jₛ ≫ q = u) (σ : Proj 𝒜 ⟶ E.projectiveBundle),
              IsPullback q σ s E.projectiveBundleπ ∧ jₛ ≫ σ = p ≫ j ∧
              (∃ α : (Scheme.Modules.pullback jₛ).obj (Proj.twistingSheaf 𝒜 1) ≅ Aₛ.obj,
                ∀ a : Fin r, α.hom.app ⊤
                  (jₛ.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
                    (Proj.toTwistingSheaf 𝒜 (n := 1) (j := 1) rfl ⊤
                      ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = b a) ∧
              (∃ I : FinitelyPresentedSheaf (Proj 𝒜),
                I.obj = jₛ.ker.sheaf ∧
                  castelnuovoMumfordRegularIdealSheaf K e.toNat 2 I) ∧
              -- The two projective factors in the graph and its Segre image.
              let F : T.Modules := (QuasicoherentSheaf.free T (Fin r)).obj
              let G : T.Modules := (QuasicoherentSheaf.free T (Fin (N + 1))).obj
              letI : F.IsQuasicoherent := (QuasicoherentSheaf.free T (Fin r)).property
              letI : G.IsQuasicoherent := (QuasicoherentSheaf.free T (Fin (N + 1))).property
              let bF : Module.Basis (Fin r) Γ(T, ⊤) Γ(F, ⊤) :=
                TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin r) (Opposite.op ⊤)
              let bG : Module.Basis (Fin (N + 1)) Γ(T, ⊤) Γ(G, ⊤) :=
                TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin (N + 1)) (Opposite.op ⊤)
              let γ := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
              let aF := polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin r) γ ≪≫
                affineBundleBasisComparison T F (Fin r) bF
              let jF := jₛ ≫ aF.hom
              ∃ (hjF : jF ≫ F.projectiveBundleπ = u)
                (ρ : G.projectiveBundle ⟶ (standardProjectiveO1 N).1.left)
                (g : Cₛ ⟶ G.projectiveBundle) (hg : g ≫ G.projectiveBundleπ = u),
              IsPullback G.projectiveBundleπ ρ (s ≫ S.hom) (standardProjectiveO1 N).1.hom ∧
              g ≫ ρ = p ≫ f ≫ i.left ∧
              Nonempty ((Scheme.Modules.pullback g).obj
                ((InvertibleSheaf.pullback ρ).obj (standardProjectiveO1 N).2).obj ≅ Hₛ.obj) ∧
              let graph := pullback.lift jF g (hjF.trans hg.symm)
              IsClosedImmersion graph ∧
              have hjFClosed : IsClosedImmersion jF := by
                have : IsClosedImmersion jₛ := hjₛ
                dsimp only [jF]
                infer_instance
              letI : IsGrothendieckProjective (Cₛ ↘ T) :=
                ⟨⟨F, inferInstance, inferInstance, jF, hjFClosed, hjF⟩⟩
              HasBihomogeneousHilbertPolynomial K Cₛ (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ P ∧
              let tensorSections := LinearEquiv.ofBijective
                (RelativeSegre.sectionsTensorMap T F G ⊤)
                (RelativeSegre.sections_tensor_bijective T F G ⟨⊤, isAffineOpen_top T⟩)
              let bFG := (bF.tensorProduct bG).map tensorSections
              let a := affineBundleBasisComparison T (F ⊗ G) _ bFG
              let ℬ := MvPolynomial.homogeneousSubmodule (Fin r × Fin (N + 1)) Γ(T, ⊤)
              let segre := graph ≫ (relativeSegreEmbedding T F G).val ≫ a.inv
              IsClosedImmersion segre ∧
              let O := fun m : ℕ =>
                (Scheme.Modules.pullback segre).obj (Proj.twistingSheaf ℬ (m : ℤ))
              (∀ m : ℕ, Nonempty (O m ≅
                bihomogeneousTwist Cₛ (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ m m)) ∧
              ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
                ∃ q : ℕ,
                  (∀ k : ℕ, @FiniteDimensional K (Scheme.Modules.Cohomology (O m) k)
                    inferInstance inferInstance
                    (Scheme.Modules.cohomologyBaseModule K Cₛ (O m) k)) ∧
                  (∀ k : ℕ, q ≤ k → Subsingleton (Scheme.Modules.Cohomology (O m) k)) ∧
                  Scheme.Modules.eulerCharBelow K Cₛ (O m) q = segreValue m) := by
  have hSt : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.obj.of.obj := ξ.property
  have hG : Stack.GenusZero ξ.obj.of.obj.curve.toBase := ξ.obj.of.property
  by_cases hNe : Nonempty S.left
  · haveI := hNe
    have hAll := stableMapPolarization_fiberDegree n d Y N i S ξ.obj hSt hG hDeg
    refine ⟨?_, ?_, ?_⟩
    · intro _
      exact ⟨hAll.1, hAll.2.1⟩
    · exact hAll.2.2
    · intro hd0 he1
      -- fibre cohomology via positive tree lemmas applied to hAll component positivity
      have hA : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
          let Cₛ := pullback ξ.obj.of.obj.curve.toBase s
          letI : Cₛ.Over (Spec (.of K)) := ⟨pullback.snd ξ.obj.of.obj.curve.toBase s⟩
          let Aₛ := (InvertibleSheaf.pullback (pullback.fst ξ.obj.of.obj.curve.toBase s)).obj
            (stableMapPolarization ξ.obj.of.obj.curve
              (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom)
              ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))
          Subsingleton (Scheme.Modules.Cohomology Aₛ.obj 1) ∧
            Module.finrank K (Scheme.Modules.Cohomology Aₛ.obj 0) =
              Nat.succ (3 * d + ((n : ℕ) : ℤ) - 2).toNat ∧
            IsVeryAmple K Cₛ Aₛ := by
        intro K hField hAlg s
        have hGen : Stack.GenusZero (pullback.snd ξ.obj.of.obj.curve.toBase s) :=
          Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) hG
        have hDegS := hAll.2.2 K s
        letI : (pullback ξ.obj.of.obj.curve.toBase s : Scheme).Over (Spec (.of K)) :=
          ⟨pullback.snd ξ.obj.of.obj.curve.toBase s⟩
        haveI : PrestableFamily ((pullback ξ.obj.of.obj.curve.toBase s : Scheme) ↘ Spec (.of K)) :=
          (ξ.obj.of.obj.pullback s).curve.prestableFamily
        have hCoh := genusZeroCurve_cohomology_of_componentDegree_pos (K := K)
          (X := (pullback ξ.obj.of.obj.curve.toBase s : Scheme)) hGen
          ((InvertibleSheaf.pullback (pullback.fst ξ.obj.of.obj.curve.toBase s)).obj
            (stableMapPolarization ξ.obj.of.obj.curve
              (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom)
              ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)))
          (by
            intro v hv
            have hv' := hDegS.2.2 v hv
            exact hv'.2.2.2)
        have hVA := genusZeroCurve_isVeryAmple_of_componentDegree_pos (K := K)
          (X := (pullback ξ.obj.of.obj.curve.toBase s : Scheme)) hGen
          ((InvertibleSheaf.pullback (pullback.fst ξ.obj.of.obj.curve.toBase s)).obj
            (stableMapPolarization ξ.obj.of.obj.curve
              (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom)
              ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)))
          (by
            intro v hv
            have hv' := hDegS.2.2 v hv
            exact hv'.2.2.2)
        refine ⟨hCoh.1, ?_, hVA⟩
        -- finrank from eulerDegree = e
        have heDeg : InvertibleSheaf.eulerDegree K
            ((InvertibleSheaf.pullback (pullback.fst ξ.obj.of.obj.curve.toBase s)).obj
              (stableMapPolarization ξ.obj.of.obj.curve
                (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom)
                ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)))
            = 3 * d + ((n : ℕ) : ℤ) - 2 := hDegS.2.1
        have hfin := hCoh.2
        omega
      -- Nat conversions for pushforward/evaluation
      have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd0
      have hen : ((3 * d + ((n : ℕ) : ℤ) - 2).toNat : ℤ) = 3 * d + ((n : ℕ) : ℤ) - 2 :=
        Int.toNat_of_nonneg (by omega)
      have hFormula : (3 * d + ((n : ℕ) : ℤ) - 2).toNat + 2 = 3 * d.toNat + n := by
        have h1 : (((3 * d + ((n : ℕ) : ℤ) - 2).toNat + 2 : ℕ) : ℤ) = ((3 * d.toNat + n : ℕ) : ℤ) := by
          push_cast
          omega
        exact Nat.cast_inj.mp h1
      have heNat : 1 ≤ (3 * d + ((n : ℕ) : ℤ) - 2).toNat := by omega
      have hPush := stableMapPolarization_pushforward n d.toNat (3 * d + ((n : ℕ) : ℤ) - 2).toNat
        Y N i S ξ.obj hSt hG
        (fun K hField hAlg s => by
          have h := hDeg K s
          simpa [hdn] using h)
        hFormula heNat
      refine ⟨hA, hPush.1, hPush.2, ?_⟩
      have h3 : 3 ≤ 3 * d.toNat + n := by omega
      have hEval := stableMapPolarization_evaluationEmbedding Y S N i n d.toNat h3 ξ
        (fun K hField hAlg s => by
          have h := hDeg K s
          simpa [hdn] using h)
      obtain ⟨hEv, hA, hj, hGraph⟩ := hEval
      refine ⟨hEv, hA, hj, hGraph, ?_⟩
      intro K hField hAlg s Tc Cc pc uc Ac Hc Ac2 qc b
      have hCI0 : IsClosedImmersion i.left := inferInstance
      have hIdealWit := @stableMapPolarization_imageIdeal_twoRegular Y N (cast rfl (i.left : Y.scheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))) hCI0 (by
        have hRing : algebraMap ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ 0) = ↑(ProjectiveSpace.degreeZeroEquiv (Fin (N + 1)) ℂ).symm := by
          ext r
          rfl
        rw [hRing]
        have hw := CommaMorphism.w i
        have hw2 : i.left ≫ (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ 0)))) =
            Y.structureMap := by
          show i.left ≫ (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) ≫
              Spec.map (CommRingCat.ofHom
                (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ 0)))) =
            Y.over.hom ≫ (Functor.fromPUnit (Spec (CommRingCat.of ℂ))).map i.right
          rw [← hw]
          congr 1
          change _ = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
          rw [Proj.toSpecCoeff_def]
          rfl
        rw [hRing] at hw2
        exact hw2) S.left S.hom n ξ.obj hSt d hd0 he1 hDeg K inferInstance inferInstance s b
      obtain ⟨j_s, hj_s, hjBase, hαExists, hIExists⟩ := hIdealWit
      letI : Cc.Over Tc := ⟨uc⟩
      have hSigmaWit := boundedPolarizationEmbedding_sigma_bridge (S := S.left)
        K hField hAlg s ξ.obj.of.obj.curve.total Cc
        (Nat.succ (3 * d + ((n : ℕ) : ℤ) - 2).toNat) pc ξ.obj.of.obj.curve.toBase
        (pullback.condition (f := ξ.obj.of.obj.curve.toBase) (g := s))
        (stableMapPolarization ξ.obj.of.obj.curve
          (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom)
          ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))
        inferInstance hA hEv (hPush.2 Tc s)
        b j_s hjBase hαExists
      obtain ⟨σ, hσPull, hσCompat⟩ := hSigmaWit
      obtain ⟨α, hα⟩ := hαExists
      have hFibreWit := boundedPolarizationEmbedding_fibreSegre n d Y N i S ξ hDeg hd0 he1 K hField hAlg s b j_s hj_s hjBase α hα
      refine ⟨j_s, hj_s, hjBase, σ, hσPull, hσCompat, ⟨α, hα⟩, hIExists, hFibreWit⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      exact (hNe h).elim
    · intro K hField hAlg s
      have hSpec : Nonempty (Spec (.of K)) := inferInstance
      obtain ⟨x⟩ := hSpec
      have hne' : Nonempty S.left := ⟨s x⟩
      exact (hNe hne').elim
    · intro hd0 he1
      have hA : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
          let Cₛ := pullback ξ.obj.of.obj.curve.toBase s
          letI : Cₛ.Over (Spec (.of K)) := ⟨pullback.snd ξ.obj.of.obj.curve.toBase s⟩
          let Aₛ := (InvertibleSheaf.pullback (pullback.fst ξ.obj.of.obj.curve.toBase s)).obj
            (stableMapPolarization ξ.obj.of.obj.curve
              (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom)
              ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))
          Subsingleton (Scheme.Modules.Cohomology Aₛ.obj 1) ∧
            Module.finrank K (Scheme.Modules.Cohomology Aₛ.obj 0) =
              Nat.succ (3 * d + ((n : ℕ) : ℤ) - 2).toNat ∧
            IsVeryAmple K Cₛ Aₛ := by
        intro K _ _ s
        have hSpec : Nonempty (Spec (.of K)) := inferInstance
        obtain ⟨x⟩ := hSpec
        exact (hNe ⟨s x⟩).elim
      have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd0
      have hFormula : (3 * d + ((n : ℕ) : ℤ) - 2).toNat + 2 = 3 * d.toNat + n := by
        have h1 : (((3 * d + ((n : ℕ) : ℤ) - 2).toNat + 2 : ℕ) : ℤ) = ((3 * d.toNat + n : ℕ) : ℤ) := by
          push_cast
          omega
        exact Nat.cast_inj.mp h1
      have heNat : 1 ≤ (3 * d + ((n : ℕ) : ℤ) - 2).toNat := by omega
      have hPush := stableMapPolarization_pushforward n d.toNat (3 * d + ((n : ℕ) : ℤ) - 2).toNat
        Y N i S ξ.obj hSt hG
        (fun K hField hAlg s => by
          have h := hDeg K s
          simpa [hdn] using h)
        hFormula heNat
      refine ⟨hA, hPush.1, hPush.2, ?_⟩
      have h3 : 3 ≤ 3 * d.toNat + n := by omega
      have hEval := stableMapPolarization_evaluationEmbedding Y S N i n d.toNat h3 ξ
        (fun K hField hAlg s => by
          have h := hDeg K s
          simpa [hdn] using h)
      obtain ⟨hEv, hA, hj, hGraph⟩ := hEval
      refine ⟨hEv, hA, hj, hGraph, ?_⟩
      intro K _ _ s
      have hSpec : Nonempty (Spec (.of K)) := inferInstance
      obtain ⟨x⟩ := hSpec
      exact (hNe ⟨s x⟩).elim

end HodgeAtoms

