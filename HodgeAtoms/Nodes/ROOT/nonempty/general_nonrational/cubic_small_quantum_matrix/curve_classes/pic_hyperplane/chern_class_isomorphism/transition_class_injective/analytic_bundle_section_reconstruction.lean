module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction of a pullback section from a holomorphic section of the evaluated analytic
line bundle of a single invertible sheaf, by gluing chart coordinates times the adjunction unit
on the frames. -/
@[blueprint "analytic_bundle_section_reconstruction"]
theorem generalAnalyticLineBundle_sectionReconstruction
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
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
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
        (op ((Opens.map a).obj U)) (φ.hom.app (op U) s) ⟨z, hz⟩ =
        Point.evaluate U s (Point.map (𝟙 Y) z)) :
    letI : (generalAnalyticLineBundle Y N).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y N).1 d
    letI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
    let S := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
      (generalAnalyticLineBundle Y N).Fiber
    let P : SheafOfModules ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))) :=
      (SheafOfModules.pullback φ).obj N.obj
    let η := (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app N.obj
    ∃ R : ∀ V : Opens (ComplexPoint Y), S.obj.obj (op V) → P.val.obj (op V),
      (∀ V (σ τ : S.obj.obj (op V)), R V (σ + τ) = R V σ + R V τ) ∧
      (∀ {V W : Opens (ComplexPoint Y)} (h : W ≤ V) (σ : S.obj.obj (op V)),
        R W (S.obj.map (homOfLE h).op σ) = P.val.map (homOfLE h).op (R V σ)) ∧
      (∀ V (c : ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))).obj.obj (op V))
        (σ τ : S.obj.obj (op V)),
        (∀ z : V, τ z = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ)
          (ComplexPoint Y) (op V) c z • σ z) → R V τ = c • R V σ) ∧
      (∀ (V : Opens (ComplexPoint Y)) (σ : S.obj.obj (op V)) (i : t.I),
        ∃ c : ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))).obj.obj
          (op (V ⊓ (Opens.map a).obj (t.X i))),
          (∀ x : ↥(V ⊓ (Opens.map a).obj (t.X i)),
            TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
                (op (V ⊓ (Opens.map a).obj (t.X i))) c x =
              ((generalAnalyticLineBundle Y N).localTriv i
                ⟨x.1, (S.obj.map (homOfLE inf_le_left).op σ) x⟩).2) ∧
          R (V ⊓ (Opens.map a).obj (t.X i))
              (S.obj.map (homOfLE inf_le_left).op σ) =
            c • P.val.map (homOfLE (show V ⊓ (Opens.map a).obj (t.X i) ≤
                (Opens.map a).obj (t.X i) from inf_le_right)).op
              (η.val.app (op (t.X i))
                (Scheme.Modules.trivializationGenerator N.obj (t.iso i)))) ∧
      (∀ (U : Y.left.Opens) (s : Γ(N.obj, U))
        (σ : S.obj.obj (op ((Opens.map a).obj U))),
        (∀ (i : t.I) (z : ((Opens.map a).obj U))
          (_hi : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i),
          (((generalAnalyticLineBundle Y N).localTriv i)
            (Bundle.TotalSpace.mk' ℂ z.1 (σ z))).2 =
          Point.evaluate (U ⊓ t.X i)
            (Scheme.Modules.trivializationCoordinate N.obj (t.iso i) (infLERight U (t.X i))
              (N.obj.presheaf.map (infLELeft U (t.X i)).op s))
            (Point.map (𝟙 Y) z.1)) →
        R ((Opens.map a).obj U) σ = η.val.app (op U) s) := by
  classical
  letI : (generalAnalyticLineBundle Y N).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y N).1 d
  letI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
  let Z := generalAnalyticLineBundle Y N
  let R := (sheafCompose (Opens.grothendieckTopology (ComplexPoint Y))
    (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
  let S := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
  let P : SheafOfModules R := (SheafOfModules.pullback φ).obj N.obj
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ
  let η := adj.unit.app N.obj
  change ∃ R' : ∀ V : Opens (ComplexPoint Y), S.obj.obj (op V) → P.val.obj (op V),
      (∀ V (σ τ : S.obj.obj (op V)), R' V (σ + τ) = R' V σ + R' V τ) ∧
      (∀ {V W : Opens (ComplexPoint Y)} (h : W ≤ V) (σ : S.obj.obj (op V)),
        R' W (S.obj.map (homOfLE h).op σ) = P.val.map (homOfLE h).op (R' V σ)) ∧
      (∀ V (c : ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))).obj.obj (op V))
        (σ τ : S.obj.obj (op V)),
        (∀ z : V, τ z = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ)
          (ComplexPoint Y) (op V) c z • σ z) → R' V τ = c • R' V σ) ∧
      (∀ (V : Opens (ComplexPoint Y)) (σ : S.obj.obj (op V)) (i : t.I),
        ∃ c : ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))).obj.obj
          (op (V ⊓ (Opens.map a).obj (t.X i))),
          (∀ x : ↥(V ⊓ (Opens.map a).obj (t.X i)),
            TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
                (op (V ⊓ (Opens.map a).obj (t.X i))) c x =
              ((generalAnalyticLineBundle Y N).localTriv i
                ⟨x.1, (S.obj.map (homOfLE inf_le_left).op σ) x⟩).2) ∧
          R' (V ⊓ (Opens.map a).obj (t.X i))
              (S.obj.map (homOfLE inf_le_left).op σ) =
            c • P.val.map (homOfLE (show V ⊓ (Opens.map a).obj (t.X i) ≤
                (Opens.map a).obj (t.X i) from inf_le_right)).op
              (η.val.app (op (t.X i))
                (Scheme.Modules.trivializationGenerator N.obj (t.iso i)))) ∧
      (∀ (U : Y.left.Opens) (s : Γ(N.obj, U))
        (σ : S.obj.obj (op ((Opens.map a).obj U))),
        (∀ (i : t.I) (z : ((Opens.map a).obj U))
          (_hi : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i),
          (((generalAnalyticLineBundle Y N).localTriv i)
            (Bundle.TotalSpace.mk' ℂ z.1 (σ z))).2 =
          Point.evaluate (U ⊓ t.X i)
            (Scheme.Modules.trivializationCoordinate N.obj (t.iso i) (infLERight U (t.X i))
              (N.obj.presheaf.map (infLELeft U (t.X i)).op s))
            (Point.map (𝟙 Y) z.1)) →
        R' ((Opens.map a).obj U) σ = η.val.app (op U) s)
  have hcover : IsOpenCover t.X :=
    (Opens.coversTop_iff (Y.left : Type) t.X).mp t.coversTop
  have hZbase : ∀ i : t.I, Z.baseSet i = Point.overOpen (t.X i) :=
    fun i => generalAnalyticLineBundle_baseSet Y N i
  have hbase_iff : ∀ (i : t.I) (z : ComplexPoint Y), z ∈ Z.baseSet i ↔ a z ∈ t.X i := by
    intro i z
    rw [hZbase i]
    show Point.map (𝟙 Y) z ∈ Point.overOpen (t.X i) ↔ a z ∈ t.X i
    rw [ha z]
    rfl
  -- Transition function `gij`: the coordinate of frame `i` in frame `j`.
  let gij : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j) := fun i j =>
    Scheme.Modules.trivializationCoordinate N.obj (t.iso j) (infLERight (t.X i) (t.X j))
      (N.obj.presheaf.map (infLELeft (t.X i) (t.X j)).op
        (Scheme.Modules.trivializationGenerator N.obj (t.iso i)))
  have hgij : ∀ i j : t.I,
      N.obj.presheaf.map (infLELeft (t.X i) (t.X j)).op
          (Scheme.Modules.trivializationGenerator N.obj (t.iso i)) =
        gij i j •
          N.obj.presheaf.map (infLERight (t.X i) (t.X j)).op
            (Scheme.Modules.trivializationGenerator N.obj (t.iso j)) :=
    fun i j => Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      N.obj (t.iso j) (infLERight (t.X i) (t.X j)) _
  have hcoordZ : ∀ (i j : t.I) (z : ComplexPoint Y), Z.coordChange i j z =
      Point.evaluate (t.X i ⊓ t.X j) (gij i j) (Point.map (𝟙 Y) z) •
        ContinuousLinearMap.id ℂ ℂ :=
    fun i j z => generalAnalyticLineBundle_coordChange_eq Y N i j (Point.map (𝟙 Y) z)
  have htriv_add : ∀ (j : t.I) (z : ComplexPoint Y) (v₁ v₂ : Z.Fiber z),
      (Z.localTriv j (⟨z, v₁ + v₂⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 =
        (Z.localTriv j (⟨z, v₁⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 +
          (Z.localTriv j (⟨z, v₂⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 := by
    intro j z v₁ v₂
    simp only [VectorBundleCore.localTriv_apply]
    exact (Z.coordChange (Z.indexAt z) j z).map_add v₁ v₂
  have htriv_smul : ∀ (j : t.I) (z : ComplexPoint Y) (c : ℂ) (v : Z.Fiber z),
      (Z.localTriv j (⟨z, c • v⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 =
        c * (Z.localTriv j (⟨z, v⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 := by
    intro j z c v
    simp only [VectorBundleCore.localTriv_apply]
    exact ((Z.coordChange (Z.indexAt z) j z).map_smul c v).trans (smul_eq_mul _ _)
  -- Chart coordinate of a holomorphic section over a chart open.
  have hcoordFun : ∀ (i : t.I) (W : Opens (ComplexPoint Y))
      (hW : W ≤ (Opens.map a).obj (t.X i)) (σ : S.obj.obj (op W)),
      ∃ c : R.obj.obj (op W), ∀ x : W,
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y) (op W) c x =
          (Z.localTriv i (⟨x.1,
            TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ x⟩ :
              Bundle.TotalSpace ℂ Z.Fiber)).2 := by
    intro i W hW σ
    have : MemTrivializationAtlas (Z.localTriv i) := ⟨Set.mem_range_self i⟩
    have hsrc : ∀ x : W,
        Bundle.TotalSpace.mk' ℂ (E := Z.Fiber) x.1
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ x) ∈
          (Z.localTriv i).source := fun x =>
      (Z.mem_localTriv_source i _).mpr ((hbase_iff i x.1).mpr (hW x.2))
    have hmd : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun x : W =>
        (Z.localTriv i (⟨x.1,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ x⟩ :
            Bundle.TotalSpace ℂ Z.Fiber)).2) :=
      (((Z.localTriv i).contMDiff_iff hsrc).mp
        (TauCeti.holomorphicSectionSheaf.contMDiff σ)).2
    refine ⟨TauCeti.holomorphicStructureSheaf.ofContMDiff _ hmd, fun x => ?_⟩
    exact TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ x
  let PSheaf : TopCat.Sheaf Ab (TopCat.of (ComplexPoint Y)) := ⟨P.val.presheaf, P.isSheaf⟩
  let Vi (i : t.I) : Opens (ComplexPoint Y) := (Opens.map a).obj (t.X i)
  let ηsec (i : t.I) : P.val.obj (op (Vi i)) :=
    η.val.app (op (t.X i)) (Scheme.Modules.trivializationGenerator N.obj (t.iso i))
  have hP_map_smul : ∀ {W₁ W₂ : (Opens (ComplexPoint Y))ᵒᵖ} (h : W₁ ⟶ W₂)
      (r : R.obj.obj W₁) (m : P.val.obj W₁),
      P.val.map h (r • m) = R.obj.map h r • P.val.map h m :=
    fun h r m => PresheafOfModules.map_smul P.val h r m
  have hP_map_add : ∀ {W₁ W₂ : (Opens (ComplexPoint Y))ᵒᵖ} (h : W₁ ⟶ W₂)
      (m₁ m₂ : P.val.obj W₁),
      P.val.map h (m₁ + m₂) = P.val.map h m₁ + P.val.map h m₂ :=
    fun h m₁ m₂ => map_add (P.val.map h).hom m₁ m₂
  have hP_map_comp : ∀ {W₁ W₂ W₃ : (Opens (ComplexPoint Y))ᵒᵖ} (h₁ : W₁ ⟶ W₂)
      (h₂ : W₂ ⟶ W₃) (m : P.val.obj W₁),
      P.val.map h₂ (P.val.map h₁ m) = P.val.map (h₁ ≫ h₂) m :=
    fun h₁ h₂ m =>
      (CategoryTheory.Functor.map_comp_apply P.val.presheaf h₁ h₂ m).symm
  have hVcover : ∀ V : Opens (ComplexPoint Y), V ≤ iSup (fun i : t.I => V ⊓ Vi i) := by
    intro V z hz
    obtain ⟨i, hi⟩ := hcover.exists_mem (a z)
    exact Opens.mem_iSup.mpr ⟨i, ⟨hz, hi⟩⟩
  have hη_trans : ∀ (i j : t.I) (W : Opens (ComplexPoint Y))
      (hWi : W ≤ Vi i) (hWj : W ≤ Vi j),
      P.val.map (homOfLE hWi).op (ηsec i) =
        R.obj.map (homOfLE (le_inf hWi hWj :
            W ≤ (Opens.map a).obj (t.X i ⊓ t.X j))).op
            (φ.hom.app (op (t.X i ⊓ t.X j)) (gij i j)) •
          P.val.map (homOfLE hWj).op (ηsec j) := by
    intro i j W hWi hWj
    let Uij : Y.left.Opens := t.X i ⊓ t.X j
    let Vij : Opens (ComplexPoint Y) := (Opens.map a).obj Uij
    let gVij : R.obj.obj (op Vij) := φ.hom.app (op Uij) (gij i j)
    have h1 := congrArg (η.val.app (op Uij)) (hgij i j)
    have hnatL := PresheafOfModules.naturality_apply η.val
      (infLELeft (t.X i) (t.X j)).op (Scheme.Modules.trivializationGenerator N.obj (t.iso i))
    have hnatR := PresheafOfModules.naturality_apply η.val
      (infLERight (t.X i) (t.X j)).op (Scheme.Modules.trivializationGenerator N.obj (t.iso j))
    have hsmul := (η.val.app (op Uij)).hom.map_smul (gij i j)
      (N.obj.presheaf.map (infLERight (t.X i) (t.X j)).op
        (Scheme.Modules.trivializationGenerator N.obj (t.iso j)))
    have hVij :
        P.val.map ((Opens.map a).map (infLELeft (t.X i) (t.X j))).op (ηsec i) =
          gVij • P.val.map ((Opens.map a).map (infLERight (t.X i) (t.X j))).op (ηsec j) := by
      erw [← hnatL, ← hnatR]
      exact h1.trans hsmul
    have hW_Vij : W ≤ Vij := le_inf hWi hWj
    have happ := congrArg (P.val.map (homOfLE hW_Vij).op) hVij
    erw [hP_map_smul, hP_map_comp, hP_map_comp] at happ
    exact happ
  let coordFun (i : t.I) (W : Opens (ComplexPoint Y)) (hW : W ≤ Vi i)
      (σ : S.obj.obj (op W)) : R.obj.obj (op W) :=
    (hcoordFun i W hW σ).choose
  have hcoordFun_spec : ∀ (i : t.I) {W : Opens (ComplexPoint Y)} {hW : W ≤ Vi i}
      (σ : S.obj.obj (op W)) (x : W),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y) (op W)
          (coordFun i W hW σ) x =
        (Z.localTriv i (⟨x.1,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ x⟩ :
            Bundle.TotalSpace ℂ Z.Fiber)).2 :=
    fun i W hW σ => (hcoordFun i W hW σ).choose_spec
  have hR_map_apply : ∀ {W₁ W₂ : (Opens (ComplexPoint Y))ᵒᵖ} (h : W₁ ⟶ W₂)
      (c : R.obj.obj W₁) (x : W₂.unop),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y) W₂
          (R.obj.map h c) x =
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y) W₁ c
          ⟨x.1, h.unop.le x.2⟩ :=
    fun h c x => TauCeti.holomorphicStructureSheaf.map_apply h c x
  let sf (V : Opens (ComplexPoint Y)) (σ : S.obj.obj (op V)) (i : t.I) :
      P.val.obj (op (V ⊓ Vi i)) :=
    coordFun i (V ⊓ Vi i) inf_le_right (S.obj.map (homOfLE inf_le_left).op σ) •
      P.val.map (homOfLE inf_le_right).op (ηsec i)
  have hsf_compat : ∀ (V : Opens (ComplexPoint Y)) (σ : S.obj.obj (op V)),
      TopCat.Presheaf.IsCompatible PSheaf.obj (fun i => V ⊓ Vi i) (sf V σ) := by
    intro V σ i j
    let W : Opens (ComplexPoint Y) := (V ⊓ Vi i) ⊓ (V ⊓ Vi j)
    have hWi : W ≤ Vi i := inf_le_left.trans inf_le_right
    have hWj : W ≤ Vi j := inf_le_right.trans inf_le_right
    have hWV : W ≤ V := inf_le_left.trans inf_le_left
    change P.val.map (homOfLE (inf_le_left : W ≤ V ⊓ Vi i)).op (sf V σ i) =
      P.val.map (homOfLE (inf_le_right : W ≤ V ⊓ Vi j)).op (sf V σ j)
    dsimp only [sf]
    erw [hP_map_smul, hP_map_smul, hP_map_comp, hP_map_comp]
    change R.obj.map (homOfLE (inf_le_left : W ≤ V ⊓ Vi i)).op _ •
        P.val.map (homOfLE hWi).op (ηsec i) =
      R.obj.map (homOfLE (inf_le_right : W ≤ V ⊓ Vi j)).op _ •
        P.val.map (homOfLE hWj).op (ηsec j)
    rw [hη_trans i j W hWi hWj]
    erw [smul_smul]
    congr 1
    refine TauCeti.holomorphicStructureSheaf.ext fun x => ?_
    rw [TauCeti.holomorphicStructureSheaf.mul_apply, hR_map_apply, hR_map_apply,
      hR_map_apply, hcoordFun_spec i (hW := inf_le_right),
      hcoordFun_spec j (hW := inf_le_right)]
    erw [TauCeti.holomorphicSectionSheaf.map_apply,
      TauCeti.holomorphicSectionSheaf.map_apply]
    erw [hφ (t.X i ⊓ t.X j) (gij i j) x.1 ⟨hWi x.2, hWj x.2⟩]
    have hbi : x.1 ∈ Z.baseSet i := (hbase_iff i x.1).mpr (hWi x.2)
    have hbj : x.1 ∈ Z.baseSet j := (hbase_iff j x.1).mpr (hWj x.2)
    have hb : x.1 ∈ (Z.localTriv i).baseSet ∧ x.1 ∈ (Z.localTriv j).baseSet :=
      ⟨by rw [← VectorBundleCore.baseSet_at]; exact hbi,
       by rw [← VectorBundleCore.baseSet_at]; exact hbj⟩
    let v : Z.Fiber x.1 :=
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ ⟨x.1, hWV x.2⟩
    change (Z.localTriv i ⟨x.1, v⟩).2 *
        Point.evaluate (t.X i ⊓ t.X j) (gij i j) (Point.map (𝟙 Y) x.1) =
      (Z.localTriv j ⟨x.1, v⟩).2
    have hleft_v : (Z.localTriv i).symm x.1 (Z.localTriv i ⟨x.1, v⟩).2 = v :=
      (Z.localTriv i).symm_apply_apply_mk hb.1 v
    calc (Z.localTriv i ⟨x.1, v⟩).2 *
          Point.evaluate (t.X i ⊓ t.X j) (gij i j) (Point.map (𝟙 Y) x.1)
        = Point.evaluate (t.X i ⊓ t.X j) (gij i j) (Point.map (𝟙 Y) x.1) *
            (Z.localTriv i ⟨x.1, v⟩).2 := mul_comm _ _
      _ = Z.coordChange i j x.1 (Z.localTriv i ⟨x.1, v⟩).2 := by
          rw [hcoordZ i j x.1]
          simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      _ = (Z.localTriv j ⟨x.1, (Z.localTriv i).symm x.1 (Z.localTriv i ⟨x.1, v⟩).2⟩).2 := by
          rw [← VectorBundleCore.localTriv_coordChange_eq (Z := Z) (i := i) (j := j) hb,
            Bundle.Trivialization.coordChangeL_apply (R := ℂ) (Z.localTriv i)
              (Z.localTriv j) hb]
      _ = (Z.localTriv j ⟨x.1, v⟩).2 := by rw [hleft_v]
  let eInvFun (V : Opens (ComplexPoint Y)) (σ : S.obj.obj (op V)) : P.val.obj (op V) :=
    (PSheaf.existsUnique_gluing' (fun i => V ⊓ Vi i) V (fun _ => homOfLE inf_le_left)
      (hVcover V) (sf V σ) (hsf_compat V σ)).choose
  have heInvFun_res : ∀ (V : Opens (ComplexPoint Y)) (σ : S.obj.obj (op V)) (i : t.I),
      P.val.map (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op (eInvFun V σ) = sf V σ i := by
    intro V σ i
    exact (PSheaf.existsUnique_gluing' (fun i => V ⊓ Vi i) V (fun _ => homOfLE inf_le_left)
      (hVcover V) (sf V σ) (hsf_compat V σ)).choose_spec.1 i
  have heInvFun_uniq : ∀ (V : Opens (ComplexPoint Y)) (σ : S.obj.obj (op V))
      (p : P.val.obj (op V)),
      (∀ i : t.I, P.val.map (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op p = sf V σ i) →
      p = eInvFun V σ := by
    intro V σ p hp
    have hspec := (PSheaf.existsUnique_gluing' (fun i => V ⊓ Vi i) V
      (fun _ => homOfLE inf_le_left) (hVcover V) (sf V σ) (hsf_compat V σ)).choose_spec.2
    exact hspec p (fun i => (hp i :
      PSheaf.obj.map (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op p = sf V σ i))
  have hAdd : ∀ (V : Opens (ComplexPoint Y)) (σ₁ σ₂ : S.obj.obj (op V)),
      eInvFun V (σ₁ + σ₂) = eInvFun V σ₁ + eInvFun V σ₂ := by
    intro V σ₁ σ₂
    symm
    refine heInvFun_uniq V (σ₁ + σ₂) (eInvFun V σ₁ + eInvFun V σ₂) fun i => ?_
    rw [hP_map_add, heInvFun_res, heInvFun_res]
    dsimp only [sf]
    erw [← add_smul]
    congr 1
    refine TauCeti.holomorphicStructureSheaf.ext fun x => ?_
    rw [TauCeti.holomorphicStructureSheaf.add_apply,
      hcoordFun_spec i (hW := inf_le_right), hcoordFun_spec i (hW := inf_le_right),
      hcoordFun_spec i (hW := inf_le_right), map_add]
    erw [TauCeti.holomorphicSectionSheaf.add_apply]
    exact (htriv_add i x.1 _ _).symm
  have hRes : ∀ {V W : Opens (ComplexPoint Y)} (h : W ≤ V) (σ : S.obj.obj (op V)),
      eInvFun W (S.obj.map (homOfLE h).op σ) =
        P.val.map (homOfLE h).op (eInvFun V σ) := by
    intro V W h σ
    symm
    refine heInvFun_uniq W (S.obj.map (homOfLE h).op σ)
      (P.val.map (homOfLE h).op (eInvFun V σ)) fun i => ?_
    have hle : W ⊓ Vi i ≤ V ⊓ Vi i := inf_le_inf_right (Vi i) h
    have hcomm : P.val.map (homOfLE (inf_le_left : W ⊓ Vi i ≤ W)).op
        (P.val.map (homOfLE h).op (eInvFun V σ)) =
        P.val.map (homOfLE hle).op
          (P.val.map (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op (eInvFun V σ)) := by
      rw [hP_map_comp, hP_map_comp]
      rfl
    rw [hcomm, heInvFun_res]
    dsimp only [sf]
    erw [hP_map_smul, hP_map_comp]
    change _ • P.val.map (homOfLE inf_le_right).op (ηsec i) = _
    congr 1
    refine TauCeti.holomorphicStructureSheaf.ext fun x => ?_
    rw [hR_map_apply, hcoordFun_spec i (hW := inf_le_right),
      hcoordFun_spec i (hW := inf_le_right)]
    erw [TauCeti.holomorphicSectionSheaf.map_apply,
      TauCeti.holomorphicSectionSheaf.map_apply,
      TauCeti.holomorphicSectionSheaf.map_apply]
  have hScalar : ∀ (V : Opens (ComplexPoint Y))
      (c : R.obj.obj (op V)) (σ τ : S.obj.obj (op V)),
      (∀ z : V, τ z = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ)
        (ComplexPoint Y) (op V) c z • σ z) →
      eInvFun V τ = c • eInvFun V σ := by
    intro V c σ τ hστ
    symm
    refine heInvFun_uniq V τ (c • eInvFun V σ) fun i => ?_
    erw [hP_map_smul, heInvFun_res]
    dsimp only [sf]
    erw [smul_smul]
    congr 1
    refine TauCeti.holomorphicStructureSheaf.ext fun x => ?_
    have hτ : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
          (S.obj.map (homOfLE inf_le_left).op τ) x =
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y) (op V) c
            ⟨x.1, x.2.1⟩ •
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            (S.obj.map (homOfLE inf_le_left).op σ) x := by
      erw [TauCeti.holomorphicSectionSheaf.map_apply,
        TauCeti.holomorphicSectionSheaf.map_apply]
      exact hστ ⟨x.1, x.2.1⟩
    rw [TauCeti.holomorphicStructureSheaf.mul_apply, hR_map_apply,
      hcoordFun_spec i (hW := inf_le_right), hcoordFun_spec i (hW := inf_le_right), hτ,
      htriv_smul]
  refine ⟨fun V σ => eInvFun V σ, hAdd, hRes, hScalar, ?_, ?_⟩
  · intro V σ i
    refine ⟨coordFun i (V ⊓ Vi i) inf_le_right (S.obj.map (homOfLE inf_le_left).op σ),
      fun x => ?_, ?_⟩
    · exact hcoordFun_spec i (hW := inf_le_right) (S.obj.map (homOfLE inf_le_left).op σ) x
    · have hres := heInvFun_res V σ i
      dsimp only [sf] at hres
      exact (hRes inf_le_left σ).trans hres
  · intro U s σ hσ
    symm
    refine heInvFun_uniq ((Opens.map a).obj U) σ (η.val.app (op U) s) fun i => ?_
    let Ui : Y.left.Opens := U ⊓ t.X i
    let sUi : Γ(N.obj, Ui) := N.obj.presheaf.map (infLELeft U (t.X i)).op s
    let ci : Γ(Y.left, Ui) :=
      Scheme.Modules.trivializationCoordinate N.obj (t.iso i) (infLERight U (t.X i)) sUi
    let ciHol : R.obj.obj (op ((Opens.map a).obj U ⊓ Vi i)) := φ.hom.app (op Ui) ci
    have hsUi : sUi = ci • N.obj.presheaf.map (infLERight U (t.X i)).op
        (Scheme.Modules.trivializationGenerator N.obj (t.iso i)) :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        N.obj (t.iso i) (infLERight U (t.X i)) sUi
    have hnat1 := PresheafOfModules.naturality_apply η.val (infLELeft U (t.X i)).op s
    have hnat2 := PresheafOfModules.naturality_apply η.val
      (infLERight U (t.X i)).op (Scheme.Modules.trivializationGenerator N.obj (t.iso i))
    have hsmul := (η.val.app (op Ui)).hom.map_smul ci
      (N.obj.presheaf.map (infLERight U (t.X i)).op
        (Scheme.Modules.trivializationGenerator N.obj (t.iso i)))
    have hL : P.val.map (homOfLE (inf_le_left :
          (Opens.map a).obj U ⊓ Vi i ≤ (Opens.map a).obj U)).op
          (η.val.app (op U) s) =
        ciHol • P.val.map (homOfLE inf_le_right).op (ηsec i) := by
      have h1 : P.val.map (homOfLE (inf_le_left :
            (Opens.map a).obj U ⊓ Vi i ≤ (Opens.map a).obj U)).op
            (η.val.app (op U) s) =
          η.val.app (op Ui) sUi := hnat1.symm
      rw [h1, hsUi]
      let y : P.val.obj (op ((Opens.map a).obj U ⊓ Vi i)) :=
        η.val.app (op Ui)
          (N.obj.presheaf.map (infLERight U (t.X i)).op
            (Scheme.Modules.trivializationGenerator N.obj (t.iso i)))
      have hsmul' : η.val.app (op Ui)
            (ci • N.obj.presheaf.map (infLERight U (t.X i)).op
              (Scheme.Modules.trivializationGenerator N.obj (t.iso i))) =
          ciHol • y := hsmul
      have hnat2' : y = P.val.map (homOfLE inf_le_right).op (ηsec i) := hnat2
      exact hsmul'.trans (congrArg
        (fun x : P.val.obj (op ((Opens.map a).obj U ⊓ Vi i)) => ciHol • x) hnat2')
    rw [hL]
    dsimp only [sf]
    congr 1
    refine TauCeti.holomorphicStructureSheaf.ext fun x => ?_
    have hci_val : TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
        (op ((Opens.map a).obj U ⊓ Vi i)) ciHol x =
      Point.evaluate Ui ci (Point.map (𝟙 Y) x.1) :=
      hφ Ui ci x.1 x.2
    rw [hci_val, hcoordFun_spec i (hW := inf_le_right)]
    erw [TauCeti.holomorphicSectionSheaf.map_apply]
    exact (hσ i ⟨x.1, x.2.1⟩ ((hbase_iff i x.1).mpr x.2.2)).symm

end HodgeAtoms
