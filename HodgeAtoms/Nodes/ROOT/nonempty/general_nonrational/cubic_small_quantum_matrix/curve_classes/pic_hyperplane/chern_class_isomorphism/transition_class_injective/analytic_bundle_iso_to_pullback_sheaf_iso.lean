module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.analytic_bundle_section_reconstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.analytic_bundle_iso_evaluation_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.analytic_bundle_iso_evaluation_laws
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A holomorphic isomorphism of the evaluated line bundles induces an isomorphism between the
corresponding pullback sheaves of modules on the complex-point space. -/
@[blueprint "analytic_bundle_iso_to_pullback_sheaf_iso"]
theorem analyticBundleIso_to_pullbackSheafIso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint Y) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj U))
        (φ.hom.app (op U) s) ⟨z, hz⟩ = Point.evaluate U s (Point.map (𝟙 Y) z)) :
    letI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y L).1 d
    letI : (generalAnalyticLineBundle Y M).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y M).1 d
    letI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ
    (ψ : ∀ x : ComplexPoint Y,
        (generalAnalyticLineBundle Y L).Fiber x ≃L[ℂ]
          (generalAnalyticLineBundle Y M).Fiber x) →
    ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
      (fun p : Bundle.TotalSpace ℂ (generalAnalyticLineBundle Y L).Fiber =>
        Bundle.TotalSpace.mk' ℂ p.1 (ψ p.1 p.2)) →
    Nonempty ((SheafOfModules.pullback φ).obj L.obj ≅
      (SheafOfModules.pullback φ).obj M.obj) := by
  intro ψ hψ
  letI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y L).1 d
  letI : (generalAnalyticLineBundle Y M).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y M).1 d
  letI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ
  let Rr := (sheafCompose (Opens.grothendieckTopology (ComplexPoint Y))
    (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
  have hψinv := TauCeti.contMDiff_bundle_symm (IB := 𝓘(ℂ, Fin d → ℂ))
    (F₁ := ℂ) (F₂ := ℂ) ψ hψ
  let ψlin : ∀ x : ComplexPoint Y,
      (generalAnalyticLineBundle Y L).Fiber x ≃ₗ[ℂ]
        (generalAnalyticLineBundle Y M).Fiber x :=
    fun x => (ψ x).toLinearEquiv
  let sectionIso := TauCeti.holomorphicSectionSheaf.isoOfLinearEquiv ψlin hψ hψinv
  obtain ⟨RN_L, hRLadd, hRLres, hRLscal, hRLchart, hRLunit⟩ :=
    generalAnalyticLineBundle_sectionReconstruction Y d L a ha φ hφ
  obtain ⟨RN_M, hRMadd, hRMres, hRMscal, hRMchart, hRMunit⟩ :=
    generalAnalyticLineBundle_sectionReconstruction Y d M a ha φ hφ
  -- Generic factorization through a reconstruction family, by adjunction.
  have factor : ∀ (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
      (Q : SheafOfModules Rr),
      let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
      let S := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y N).Fiber
      let P : SheafOfModules Rr := (SheafOfModules.pullback φ).obj N.obj
      let η := adj.unit.app N.obj
      ∀ (RN : ∀ V : Opens (ComplexPoint Y), S.obj.obj (op V) → P.val.obj (op V))
        (T : ∀ V : Opens (ComplexPoint Y), S.obj.obj (op V) → Q.val.obj (op V)),
        (∀ {V W : Opens (ComplexPoint Y)} (h : W ≤ V) (σ : S.obj.obj (op V)),
          RN W (S.obj.map (homOfLE h).op σ) = P.val.map (homOfLE h).op (RN V σ)) →
        (∀ V (c : Rr.obj.obj (op V)) (σ τ : S.obj.obj (op V)),
          (∀ z : V, τ z = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ)
            (ComplexPoint Y) (op V) c z • σ z) → RN V τ = c • RN V σ) →
        (∀ (V : Opens (ComplexPoint Y)) (σ : S.obj.obj (op V)) (i : t.I),
          ∃ c : Rr.obj.obj (op (V ⊓ (Opens.map a).obj (t.X i))),
            (∀ x : ↥(V ⊓ (Opens.map a).obj (t.X i)),
              TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
                  (op (V ⊓ (Opens.map a).obj (t.X i))) c x =
                ((generalAnalyticLineBundle Y N).localTriv i
                  ⟨x.1, (S.obj.map (homOfLE inf_le_left).op σ) x⟩).2) ∧
            RN (V ⊓ (Opens.map a).obj (t.X i))
                (S.obj.map (homOfLE inf_le_left).op σ) =
              c • P.val.map (homOfLE (show V ⊓ (Opens.map a).obj (t.X i) ≤
                  (Opens.map a).obj (t.X i) from inf_le_right)).op
                (η.val.app (op (t.X i))
                  (Scheme.Modules.trivializationGenerator N.obj (t.iso i)))) →
        (∀ (U : Y.left.Opens) (s : Γ(N.obj, U))
          (σ : S.obj.obj (op ((Opens.map a).obj U))),
          (∀ (i : t.I) (z : ((Opens.map a).obj U))
            (_hi : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i),
            (((generalAnalyticLineBundle Y N).localTriv i)
              (Bundle.TotalSpace.mk' ℂ z.1 (σ z))).2 =
            Point.evaluate (U ⊓ t.X i)
              (Scheme.Modules.trivializationCoordinate N.obj (t.iso i)
                (infLERight U (t.X i))
                (N.obj.presheaf.map (infLELeft U (t.X i)).op s))
              (Point.map (𝟙 Y) z.1)) →
          RN ((Opens.map a).obj U) σ = η.val.app (op U) s) →
        (∀ V (σ τ : S.obj.obj (op V)), T V (σ + τ) = T V σ + T V τ) →
        (∀ {V W : Opens (ComplexPoint Y)} (h : W ≤ V) (σ : S.obj.obj (op V)),
          T W (S.obj.map (homOfLE h).op σ) = Q.val.map (homOfLE h).op (T V σ)) →
        (∀ V (c : Rr.obj.obj (op V)) (σ τ : S.obj.obj (op V)),
          (∀ z : V, τ z = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ)
            (ComplexPoint Y) (op V) c z • σ z) → T V τ = c • T V σ) →
        ∃! F : P ⟶ Q, ∀ V (σ : S.obj.obj (op V)), F.val.app (op V) (RN V σ) = T V σ := by
    intro N Q t S P η RN T hRres hRscal hRchart hRunit hTadd hTres hTscal
    let Z := generalAnalyticLineBundle Y N
    have evalSec : ∀ (U : Y.left.Opens) (s : Γ(N.obj, U)),
        ∃ σ : S.obj.obj (op ((Opens.map a).obj U)),
          ∀ (i : t.I) (z : ((Opens.map a).obj U)) (_hi : z.1 ∈ Z.baseSet i),
            (((Z.localTriv i) (Bundle.TotalSpace.mk' ℂ z.1 (σ z))).2 =
              Point.evaluate (U ⊓ t.X i)
                (Scheme.Modules.trivializationCoordinate N.obj (t.iso i)
                  (infLERight U (t.X i))
                  (N.obj.presheaf.map (infLELeft U (t.X i)).op s))
                (Point.map (𝟙 Y) z.1)) := by
      intro U s
      obtain ⟨σfun, hcont, hcoord⟩ :=
        generalAnalyticLineBundle_evaluateSection Y d N a ha φ hφ U s
      refine ⟨TauCeti.holomorphicSectionSheaf.ofContMDiff σfun hcont, fun i z hi => ?_⟩
      rw [TauCeti.holomorphicSectionSheaf.ofContMDiff_apply]
      exact hcoord i z hi
    choose evalSecFun hevalSpec using evalSec
    obtain ⟨hlawUniq, hlawRes, hlawAdd, hlawScal⟩ :=
      generalAnalyticLineBundle_evaluateSection_laws Y d N a ha φ hφ
    have hevalAdd : ∀ (U : Y.left.Opens) (s t : Γ(N.obj, U)),
        evalSecFun U (s + t) = evalSecFun U s + evalSecFun U t := by
      intro U s t
      apply TauCeti.holomorphicSectionSheaf.ext
      intro z
      rw [TauCeti.holomorphicSectionSheaf.add_apply]
      exact hlawAdd U s t _ _ _ (hevalSpec U s) (hevalSpec U t) (hevalSpec U (s + t)) z
    have hevalScal : ∀ (U : Y.left.Opens) (f : Γ(Y.left, U)) (s : Γ(N.obj, U))
        (z : ((Opens.map a).obj U)),
        evalSecFun U (f • s) z =
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
            (op ((Opens.map a).obj U)) (φ.hom.app (op U) f) z •
            evalSecFun U s z :=
      fun U f s z => hlawScal U f s _ _ (hevalSpec U s) (hevalSpec U (f • s)) z
    have hevalRes : ∀ {U V : Y.left.Opens} (f : V ⟶ U) (s : Γ(N.obj, U)),
        S.obj.map ((Opens.map a).map f).op (evalSecFun U s) =
          evalSecFun V (N.obj.presheaf.map f.op s) := by
      intro U V f s
      apply TauCeti.holomorphicSectionSheaf.ext
      intro z
      have hfun := hlawUniq V (N.obj.presheaf.map f.op s)
        (fun z => (S.obj.map ((Opens.map a).map f).op (evalSecFun U s)) z)
        (fun z => evalSecFun V (N.obj.presheaf.map f.op s) z) ?_ (hevalSpec V _)
      · exact congrFun hfun z
      · intro i z hi
        have h := hlawRes U V f.le s _ (hevalSpec U s) i z hi
        rw [show homOfLE f.le = f from Subsingleton.elim _ _] at h
        dsimp only
        erw [TauCeti.holomorphicSectionSheaf.map_apply]
        exact h
    let αapp : ∀ X : (Y.left.Opens)ᵒᵖ,
        N.obj.val.obj X ⟶ ((SheafOfModules.pushforward φ).obj Q).val.obj X :=
      fun X => ModuleCat.ofHom (R := Y.left.ringCatSheaf.obj.obj X)
        (X := N.obj.val.obj X) (Y := ((SheafOfModules.pushforward φ).obj Q).val.obj X)
        { toFun := fun s => T ((Opens.map a).obj X.unop) (evalSecFun X.unop s)
          map_add' := by
            intro s t
            show T ((Opens.map a).obj X.unop) (evalSecFun X.unop (s + t)) =
              T ((Opens.map a).obj X.unop) (evalSecFun X.unop s) +
                T ((Opens.map a).obj X.unop) (evalSecFun X.unop t)
            exact (congrArg (T ((Opens.map a).obj X.unop)) (hevalAdd X.unop s t)).trans
              (hTadd _ _ _)
          map_smul' := by
            intro f s
            exact hTscal ((Opens.map a).obj X.unop) (φ.hom.app (op X.unop) f)
              (evalSecFun X.unop s)
              (evalSecFun X.unop ((show Γ(Y.left, X.unop) from f) • s))
              (fun z => hevalScal X.unop f s z) }
    let αval : PresheafOfModules.Hom N.obj.val ((SheafOfModules.pushforward φ).obj Q).val :=
      { app := αapp
        naturality := by
          intro X Y f
          apply ModuleCat.hom_ext
          ext s
          show T ((Opens.map a).obj Y.unop) (evalSecFun Y.unop (N.obj.val.map f s)) =
            Q.val.map ((Opens.map a).map f.unop).op
              (T ((Opens.map a).obj X.unop) (evalSecFun X.unop s))
          exact (congrArg (T ((Opens.map a).obj Y.unop)) (hevalRes f.unop s).symm).trans
            (hTres ((Opens.map a).map f.unop).le (evalSecFun X.unop s)) }
    let α : N.obj ⟶ (SheafOfModules.pushforward φ).obj Q := ⟨αval⟩
    let F : P ⟶ Q := (adj.homEquiv N.obj Q).symm α
    have hFη : ∀ (U : Y.left.Opens) (s : Γ(N.obj, U)),
        F.val.app (op ((Opens.map a).obj U)) (η.val.app (op U) s) =
          T ((Opens.map a).obj U) (evalSecFun U s) := by
      intro U s
      have hEq : adj.homEquiv N.obj Q F = α :=
        Equiv.apply_symm_apply _ _
      have hEq2 : adj.unit.app N.obj ≫ (SheafOfModules.pushforward φ).map F = α :=
        (adj.homEquiv_unit N.obj Q F).symm.trans hEq
      have h2 := congrArg
        (fun g : N.obj ⟶ (SheafOfModules.pushforward φ).obj Q => g.val.app (op U) s) hEq2
      exact h2
    have hZbase : ∀ i : t.I, Z.baseSet i = Point.overOpen (t.X i) :=
      fun i => generalAnalyticLineBundle_baseSet Y N i
    have hbase_iff : ∀ (i : t.I) (z : ComplexPoint Y), z ∈ Z.baseSet i ↔ a z ∈ t.X i := by
      intro i z
      rw [hZbase i]
      show Point.map (𝟙 Y) z ∈ Point.overOpen (t.X i) ↔ a z ∈ t.X i
      rw [ha z]
      rfl
    have htriv_smul : ∀ (j : t.I) (z : ComplexPoint Y) (c : ℂ) (v : Z.Fiber z),
        ((Z.localTriv j) ⟨z, c • v⟩).2 = c * ((Z.localTriv j) ⟨z, v⟩).2 := by
      intro j z c v
      simp only [VectorBundleCore.localTriv_apply]
      exact ((Z.coordChange (Z.indexAt z) j z).map_smul c v).trans (smul_eq_mul _ _)
    have hcoord_inj : ∀ {j : t.I} {z : ComplexPoint Y} (hj : z ∈ Z.baseSet j)
        {v w : Z.Fiber z},
        (((Z.localTriv j) ⟨z, v⟩).2 = ((Z.localTriv j) ⟨z, w⟩).2) → v = w := by
      intro j z hj v w hv
      have hle : (Z.localTriv j).linearEquivAt ℂ z hj v =
          (Z.localTriv j).linearEquivAt ℂ z hj w := by
        change ((Z.localTriv j) ⟨z, v⟩).2 = ((Z.localTriv j) ⟨z, w⟩).2
        exact hv
      exact ((Z.localTriv j).linearEquivAt ℂ z hj).injective hle
    have hcoverTop : IsOpenCover t.X :=
      (Opens.coversTop_iff (Y.left : Type) t.X).mp t.coversTop
    have hVcover : ∀ V : Opens (ComplexPoint Y),
        V ≤ iSup (fun i : t.I => V ⊓ (Opens.map a).obj (t.X i)) := by
      intro V z hz
      obtain ⟨i, hi⟩ := hcoverTop.exists_mem (a z)
      exact Opens.mem_iSup.mpr ⟨i, ⟨hz, hi⟩⟩
    have hfactor : ∀ (V : Opens (ComplexPoint Y)) (σ : S.obj.obj (op V)),
        F.val.app (op V) (RN V σ) = T V σ := by
      intro V σ
      have hlocal : ∀ i : t.I,
          F.val.app (op (V ⊓ (Opens.map a).obj (t.X i)))
              (RN (V ⊓ (Opens.map a).obj (t.X i))
                (S.obj.map (homOfLE inf_le_left).op σ)) =
            T (V ⊓ (Opens.map a).obj (t.X i))
              (S.obj.map (homOfLE inf_le_left).op σ) := by
        intro i
        obtain ⟨c, hcval, hcR⟩ := hRchart V σ i
        let gen : Γ(N.obj, t.X i) :=
          Scheme.Modules.trivializationGenerator N.obj (t.iso i)
        have hptwise : ∀ z : ↥(V ⊓ (Opens.map a).obj (t.X i)),
            (S.obj.map (homOfLE inf_le_left).op σ) z =
              TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
                  (op (V ⊓ (Opens.map a).obj (t.X i))) c z •
                (S.obj.map (homOfLE inf_le_right).op (evalSecFun (t.X i) gen)) z := by
          intro z
          have hbase : z.1 ∈ Z.baseSet i := (hbase_iff i z.1).mpr z.2.2
          have hcoord1 : Scheme.Modules.trivializationCoordinate N.obj (t.iso i)
              (infLERight (t.X i) (t.X i))
              (N.obj.presheaf.map (infLELeft (t.X i) (t.X i)).op gen) = 1 := by
            rw [show infLERight (t.X i) (t.X i) = infLELeft (t.X i) (t.X i) from
              Subsingleton.elim _ _]
            exact Scheme.Modules.trivializationCoordinate_map_trivializationGenerator
              N.obj (t.iso i) (infLELeft (t.X i) (t.X i))
          have hmem : Point.map (𝟙 Y) z.1 ∈ Point.overOpen (t.X i ⊓ t.X i) := by
            have hX : (Point.map (𝟙 Y) z.1).underlying ∈ t.X i := by
              rw [← ha z.1]
              exact z.2.2
            exact ⟨hX, hX⟩
          have heval1 : Point.evaluate (t.X i ⊓ t.X i) 1 (Point.map (𝟙 Y) z.1) = 1 := by
            rw [← Point.evaluationHom_apply (t.X i ⊓ t.X i)
              ⟨Point.map (𝟙 Y) z.1, hmem⟩ (1 : Γ(Y.left, t.X i ⊓ t.X i))]
            exact map_one _
          have hcoord_e : ((Z.localTriv i)
              ⟨z.1, (S.obj.map (homOfLE inf_le_right).op (evalSecFun (t.X i) gen)) z⟩).2 =
                1 := by
            have hmap : (S.obj.map (homOfLE inf_le_right).op (evalSecFun (t.X i) gen)) z =
                evalSecFun (t.X i) gen ⟨z.1, z.2.2⟩ :=
              TauCeti.holomorphicSectionSheaf.map_apply _ _ _
            have h2 := hevalSpec (t.X i) gen i ⟨z.1, z.2.2⟩ hbase
            rw [hcoord1, heval1] at h2
            rw [hmap]
            exact h2
          apply hcoord_inj hbase
          rw [htriv_smul, hcoord_e, mul_one]
          exact (hcval z).symm
        have hTeval : T (V ⊓ (Opens.map a).obj (t.X i))
              (S.obj.map (homOfLE inf_le_right).op (evalSecFun (t.X i) gen)) =
            F.val.app (op (V ⊓ (Opens.map a).obj (t.X i)))
              (P.val.map (homOfLE inf_le_right).op (η.val.app (op (t.X i)) gen)) := by
          have h1 := hFη (t.X i) gen
          have h2 := congrArg (Q.val.map (homOfLE (show
              V ⊓ (Opens.map a).obj (t.X i) ≤ (Opens.map a).obj (t.X i) from
              inf_le_right)).op) h1
          rw [← hTres (show V ⊓ (Opens.map a).obj (t.X i) ≤
              (Opens.map a).obj (t.X i) from inf_le_right) (evalSecFun (t.X i) gen)] at h2
          rw [← PresheafOfModules.naturality_apply F.val (homOfLE (show
              V ⊓ (Opens.map a).obj (t.X i) ≤ (Opens.map a).obj (t.X i) from
              inf_le_right)).op (η.val.app (op (t.X i)) gen)] at h2
          exact h2.symm
        calc F.val.app (op (V ⊓ (Opens.map a).obj (t.X i)))
                (RN (V ⊓ (Opens.map a).obj (t.X i))
                  (S.obj.map (homOfLE inf_le_left).op σ))
            = F.val.app (op (V ⊓ (Opens.map a).obj (t.X i)))
                (c • P.val.map (homOfLE inf_le_right).op
                  (η.val.app (op (t.X i)) gen)) := congrArg _ hcR
          _ = c • F.val.app (op (V ⊓ (Opens.map a).obj (t.X i)))
                (P.val.map (homOfLE inf_le_right).op (η.val.app (op (t.X i)) gen)) :=
              (F.val.app _).hom.map_smul _ _
          _ = c • T (V ⊓ (Opens.map a).obj (t.X i))
                (S.obj.map (homOfLE inf_le_right).op (evalSecFun (t.X i) gen)) := by
              rw [hTeval]
          _ = T (V ⊓ (Opens.map a).obj (t.X i))
                (S.obj.map (homOfLE inf_le_left).op σ) :=
              (hTscal _ c _ _ hptwise).symm
      let Qsh : TopCat.Sheaf Ab (TopCat.of (ComplexPoint Y)) :=
        ⟨Q.val.presheaf, Q.isSheaf⟩
      have hQmap_comp : ∀ {W₁ W₂ W₃ : (Opens (ComplexPoint Y))ᵒᵖ} (h₁ : W₁ ⟶ W₂)
          (h₂ : W₂ ⟶ W₃) (m : Q.val.obj W₁),
          Q.val.map h₂ (Q.val.map h₁ m) = Q.val.map (h₁ ≫ h₂) m :=
        fun h₁ h₂ m =>
          (CategoryTheory.Functor.map_comp_apply Q.val.presheaf h₁ h₂ m).symm
      have hcompat : TopCat.Presheaf.IsCompatible Qsh.obj
          (fun i : t.I => V ⊓ (Opens.map a).obj (t.X i))
          (fun i => Q.val.map (homOfLE inf_le_left).op (T V σ)) := by
        intro i j
        show Q.val.map (homOfLE (inf_le_left :
              (V ⊓ (Opens.map a).obj (t.X i)) ⊓ (V ⊓ (Opens.map a).obj (t.X j)) ≤
                V ⊓ (Opens.map a).obj (t.X i))).op
              (Q.val.map (homOfLE inf_le_left).op (T V σ)) =
            Q.val.map (homOfLE (inf_le_right :
              (V ⊓ (Opens.map a).obj (t.X i)) ⊓ (V ⊓ (Opens.map a).obj (t.X j)) ≤
                V ⊓ (Opens.map a).obj (t.X j))).op
              (Q.val.map (homOfLE inf_le_left).op (T V σ))
        rw [hQmap_comp, hQmap_comp]
        rfl
      have hspec := (Qsh.existsUnique_gluing' (fun i : t.I => V ⊓ (Opens.map a).obj (t.X i)) V
        (fun _ => homOfLE inf_le_left) (hVcover V)
        (fun i => Q.val.map (homOfLE inf_le_left).op (T V σ)) hcompat).choose_spec.2
      have hTQ : ∀ i : t.I, Qsh.obj.map (homOfLE (inf_le_left :
              V ⊓ (Opens.map a).obj (t.X i) ≤ V)).op (T V σ) =
          Q.val.map (homOfLE (inf_le_left :
              V ⊓ (Opens.map a).obj (t.X i) ≤ V)).op (T V σ) := fun i => rfl
      have hFQ : ∀ i : t.I, Qsh.obj.map (homOfLE (inf_le_left :
              V ⊓ (Opens.map a).obj (t.X i) ≤ V)).op
            (F.val.app (op V) (RN V σ)) =
          Q.val.map (homOfLE (inf_le_left :
              V ⊓ (Opens.map a).obj (t.X i) ≤ V)).op (T V σ) := by
        intro i
        have hnat := PresheafOfModules.naturality_apply F.val
          (homOfLE (inf_le_left : V ⊓ (Opens.map a).obj (t.X i) ≤ V)).op (RN V σ)
        have hres : P.val.map (homOfLE inf_le_left).op (RN V σ) =
            RN (V ⊓ (Opens.map a).obj (t.X i))
              (S.obj.map (homOfLE inf_le_left).op σ) :=
          (hRres inf_le_left σ).symm
        exact (hnat.symm.trans
          (congrArg (F.val.app (op (V ⊓ (Opens.map a).obj (t.X i)))) hres)).trans
          ((hlocal i).trans (hTres inf_le_left σ))
      exact (hspec _ hFQ).trans (hspec _ hTQ).symm
    refine ⟨F, hfactor, ?_⟩
    intro F' hF'
    have hunit_apply : ∀ (U : Y.left.Opens) (s : Γ(N.obj, U)),
        F'.val.app (op ((Opens.map a).obj U)) (η.val.app (op U) s) =
          T ((Opens.map a).obj U) (evalSecFun U s) := by
      intro U s
      rw [← hRunit U s (evalSecFun U s) (hevalSpec U s)]
      exact hF' _ _
    have hFF : adj.homEquiv N.obj Q F' = α := by
      have hunit : adj.unit.app N.obj ≫ (SheafOfModules.pushforward φ).map F' = α := by
        apply SheafOfModules.Hom.ext
        apply PresheafOfModules.hom_ext
        intro X
        apply ModuleCat.hom_ext
        ext s
        show F'.val.app (op ((Opens.map a).obj X.unop)) (η.val.app X s) =
          T ((Opens.map a).obj X.unop) (evalSecFun X.unop s)
        exact hunit_apply X.unop s
      exact (adj.homEquiv_unit N.obj Q F').trans hunit
    exact (adj.homEquiv N.obj Q).injective
      (hFF.trans (Equiv.apply_symm_apply _ _).symm)
  have hψapp : ∀ (V : Opens (ComplexPoint Y))
      (σ : (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y L).Fiber).obj.obj (op V)) (x : V),
      (sectionIso.hom.hom.app (op V) σ) x = ψlin x (σ x) :=
    fun V σ x => TauCeti.holomorphicSectionSheaf.isoOfLinearEquiv_hom_app_apply
      ψlin hψ hψinv σ x
  have hψapp_inv : ∀ (V : Opens (ComplexPoint Y))
      (σ : (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y M).Fiber).obj.obj (op V)) (x : V),
      (sectionIso.inv.hom.app (op V) σ) x = (ψlin x).symm (σ x) :=
    fun V σ x => TauCeti.holomorphicSectionSheaf.isoOfLinearEquiv_inv_app_apply
      ψlin hψ hψinv σ x
  let TFwd := fun (V : Opens (ComplexPoint Y)) σ =>
    RN_M V (sectionIso.hom.hom.app (op V) σ)
  let TBwd := fun (V : Opens (ComplexPoint Y)) σ =>
    RN_L V (sectionIso.inv.hom.app (op V) σ)
  have hTFwdAdd : ∀ (V : Opens (ComplexPoint Y))
      (σ τ : (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y L).Fiber).obj.obj (op V)),
      TFwd V (σ + τ) = TFwd V σ + TFwd V τ := by
    intro V σ τ
    show RN_M V (sectionIso.hom.hom.app (op V) (σ + τ)) =
      RN_M V (sectionIso.hom.hom.app (op V) σ) +
        RN_M V (sectionIso.hom.hom.app (op V) τ)
    exact (congrArg (RN_M V)
      ((sectionIso.hom.hom.app (op V)).hom.map_add σ τ)).trans (hRMadd V _ _)
  have hTBwdAdd : ∀ (V : Opens (ComplexPoint Y))
      (σ τ : (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y M).Fiber).obj.obj (op V)),
      TBwd V (σ + τ) = TBwd V σ + TBwd V τ := by
    intro V σ τ
    show RN_L V (sectionIso.inv.hom.app (op V) (σ + τ)) =
      RN_L V (sectionIso.inv.hom.app (op V) σ) +
        RN_L V (sectionIso.inv.hom.app (op V) τ)
    exact (congrArg (RN_L V)
      ((sectionIso.inv.hom.app (op V)).hom.map_add σ τ)).trans (hRLadd V _ _)
  have hTFwdRes : ∀ {V W : Opens (ComplexPoint Y)} (h : W ≤ V)
      (σ : (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y L).Fiber).obj.obj (op V)),
      TFwd W ((TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
          (generalAnalyticLineBundle Y L).Fiber).obj.map (homOfLE h).op σ) =
        ((SheafOfModules.pullback φ).obj M.obj).val.map (homOfLE h).op (TFwd V σ) := by
    intro V W h σ
    have hnatEq : sectionIso.hom.hom.app (op W)
          ((TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
            (generalAnalyticLineBundle Y L).Fiber).obj.map (homOfLE h).op σ) =
        (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
          (generalAnalyticLineBundle Y M).Fiber).obj.map (homOfLE h).op
          (sectionIso.hom.hom.app (op V) σ) := by
      apply TauCeti.holomorphicSectionSheaf.ext
      intro x
      simp only [hψapp, TauCeti.holomorphicSectionSheaf.map_apply]
    show RN_M W (sectionIso.hom.hom.app (op W)
        ((TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
          (generalAnalyticLineBundle Y L).Fiber).obj.map (homOfLE h).op σ)) =
      ((SheafOfModules.pullback φ).obj M.obj).val.map (homOfLE h).op
        (RN_M V (sectionIso.hom.hom.app (op V) σ))
    exact (congrArg (RN_M W) hnatEq).trans (hRMres h _)
  have hTBwdRes : ∀ {V W : Opens (ComplexPoint Y)} (h : W ≤ V)
      (σ : (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y M).Fiber).obj.obj (op V)),
      TBwd W ((TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
          (generalAnalyticLineBundle Y M).Fiber).obj.map (homOfLE h).op σ) =
        ((SheafOfModules.pullback φ).obj L.obj).val.map (homOfLE h).op (TBwd V σ) := by
    intro V W h σ
    have hnatEq : sectionIso.inv.hom.app (op W)
          ((TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
            (generalAnalyticLineBundle Y M).Fiber).obj.map (homOfLE h).op σ) =
        (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
          (generalAnalyticLineBundle Y L).Fiber).obj.map (homOfLE h).op
          (sectionIso.inv.hom.app (op V) σ) := by
      apply TauCeti.holomorphicSectionSheaf.ext
      intro x
      simp only [hψapp_inv, TauCeti.holomorphicSectionSheaf.map_apply]
    show RN_L W (sectionIso.inv.hom.app (op W)
        ((TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
          (generalAnalyticLineBundle Y M).Fiber).obj.map (homOfLE h).op σ)) =
      ((SheafOfModules.pullback φ).obj L.obj).val.map (homOfLE h).op
        (RN_L V (sectionIso.inv.hom.app (op V) σ))
    exact (congrArg (RN_L W) hnatEq).trans (hRLres h _)
  have hTFwdScal : ∀ (V : Opens (ComplexPoint Y)) (c : Rr.obj.obj (op V))
      (σ τ : (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y L).Fiber).obj.obj (op V)),
      (∀ z : V, τ z = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ)
        (ComplexPoint Y) (op V) c z • σ z) → TFwd V τ = c • TFwd V σ := by
    intro V c σ τ hστ
    show RN_M V (sectionIso.hom.hom.app (op V) τ) =
      c • RN_M V (sectionIso.hom.hom.app (op V) σ)
    apply hRMscal
    intro z
    rw [hψapp, hψapp, hστ z]
    exact map_smul (ψlin z) _ _
  have hTBwdScal : ∀ (V : Opens (ComplexPoint Y)) (c : Rr.obj.obj (op V))
      (σ τ : (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y M).Fiber).obj.obj (op V)),
      (∀ z : V, τ z = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ)
        (ComplexPoint Y) (op V) c z • σ z) → TBwd V τ = c • TBwd V σ := by
    intro V c σ τ hστ
    show RN_L V (sectionIso.inv.hom.app (op V) τ) =
      c • RN_L V (sectionIso.inv.hom.app (op V) σ)
    apply hRLscal
    intro z
    rw [hψapp_inv, hψapp_inv, hστ z]
    exact map_smul (ψlin z).symm _ _
  obtain ⟨Fw, hFw, -⟩ := factor L ((SheafOfModules.pullback φ).obj M.obj) RN_L TFwd
    hRLres hRLscal hRLchart hRLunit hTFwdAdd hTFwdRes hTFwdScal
  obtain ⟨Fb, hFb, -⟩ := factor M ((SheafOfModules.pullback φ).obj L.obj) RN_M TBwd
    hRMres hRMscal hRMchart hRMunit hTBwdAdd hTBwdRes hTBwdScal
  have hcompLL : Fw ≫ Fb = 𝟙 ((SheafOfModules.pullback φ).obj L.obj) := by
    obtain ⟨G0, -, hG0uniq⟩ := factor L ((SheafOfModules.pullback φ).obj L.obj) RN_L RN_L
      hRLres hRLscal hRLchart hRLunit hRLadd hRLres hRLscal
    have hcompfac : ∀ (V : Opens (ComplexPoint Y))
        (σ : (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
          (generalAnalyticLineBundle Y L).Fiber).obj.obj (op V)),
        (Fw ≫ Fb).val.app (op V) (RN_L V σ) = RN_L V σ := by
      intro V σ
      show Fb.val.app (op V) (Fw.val.app (op V) (RN_L V σ)) = RN_L V σ
      rw [hFw V σ, hFb V (sectionIso.hom.hom.app (op V) σ)]
      show RN_L V (sectionIso.inv.hom.app (op V) (sectionIso.hom.hom.app (op V) σ)) =
        RN_L V σ
      congr 1
      apply TauCeti.holomorphicSectionSheaf.ext
      intro x
      rw [hψapp_inv, hψapp]
      exact (ψlin x).symm_apply_apply _
    exact (hG0uniq _ hcompfac).trans (hG0uniq _ (fun V σ => rfl)).symm
  have hcompMM : Fb ≫ Fw = 𝟙 ((SheafOfModules.pullback φ).obj M.obj) := by
    obtain ⟨G0, -, hG0uniq⟩ := factor M ((SheafOfModules.pullback φ).obj M.obj) RN_M RN_M
      hRMres hRMscal hRMchart hRMunit hRMadd hRMres hRMscal
    have hcompfac : ∀ (V : Opens (ComplexPoint Y))
        (σ : (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
          (generalAnalyticLineBundle Y M).Fiber).obj.obj (op V)),
        (Fb ≫ Fw).val.app (op V) (RN_M V σ) = RN_M V σ := by
      intro V σ
      show Fw.val.app (op V) (Fb.val.app (op V) (RN_M V σ)) = RN_M V σ
      rw [hFb V σ, hFw V (sectionIso.inv.hom.app (op V) σ)]
      show RN_M V (sectionIso.hom.hom.app (op V) (sectionIso.inv.hom.app (op V) σ)) =
        RN_M V σ
      congr 1
      apply TauCeti.holomorphicSectionSheaf.ext
      intro x
      rw [hψapp, hψapp_inv]
      exact (ψlin x).apply_symm_apply _
    exact (hG0uniq _ hcompfac).trans (hG0uniq _ (fun V σ => rfl)).symm
  exact ⟨⟨Fw, Fb, hcompLL, hcompMM⟩⟩

end HodgeAtoms
