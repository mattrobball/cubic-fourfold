module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers
import all TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Isomorphic algebraic invertible sheaves on a smooth complex scheme have the same integral
first Chern class. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant"]
theorem algebraicLineBundleFirstChernClass_eq_of_iso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    {L L' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left} (e : L ≅ L') :
    algebraicLineBundleFirstChernClass Y d L = algebraicLineBundleFirstChernClass Y d L' := by
  have hα : L.obj ≅ L'.obj :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left).ι.mapIso e
  have hLBC : letI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
        (algebraicLineBundleCore_isHolomorphic Y L).1 d
      letI : (generalAnalyticLineBundle Y L').IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
        (algebraicLineBundleCore_isHolomorphic Y L').1 d
      lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y L).Fiber =
        lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y L').Fiber := by
    let L₁ := generalAnalyticLineBundle Y L
    let L₂ := generalAnalyticLineBundle Y L'
    have : L₁.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := (algebraicLineBundleCore_isHolomorphic Y L).1 d
    have : L₂.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := (algebraicLineBundleCore_isHolomorphic Y L').1 d
    have : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) L.obj := L.property
    have : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) L'.obj := L'.property
    let t1 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let t2 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L'.obj
    let t1' : TauCeti.SheafOfModules.LocalTrivializations L'.obj :=
      { I := t1.I
        X := t1.X
        coversTop := t1.coversTop
        iso := fun i => t1.iso i ≪≫ (SheafOfModules.overFunctor Y.left.ringCatSheaf (t1.X i)).mapIso hα }
    have hcoord_core : ∀ (M : Y.left.Modules) (t : TauCeti.SheafOfModules.LocalTrivializations M)
        (i j : t.I) (z : ComplexPoint Y), z ∈ Point.overOpen (t.X i ⊓ t.X j) →
        (topologicalLineBundleOnPoints Y M t).coordChange i j z =
          Point.evaluate (t.X i ⊓ t.X j)
            (Scheme.Modules.trivializationCoordinate M (t.iso j)
              (TopologicalSpace.Opens.infLERight (t.X i) (t.X j))
              (M.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X i) (t.X j)).op
                (Scheme.Modules.trivializationGenerator M (t.iso i)))) z •
            ContinuousLinearMap.id ℂ ℂ := by
      intro M t i j z _
      classical
      dsimp only [topologicalLineBundleOnPoints]
      congr 2
      have hg := (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M
        (t.iso i) (t.iso j) (TopologicalSpace.Opens.infLELeft (t.X i) (t.X j))
        (TopologicalSpace.Opens.infLERight (t.X i) (t.X j))).exists.choose_spec
      have happly := congrArg
        (Scheme.Modules.trivializationCoordinate M (t.iso j)
          (TopologicalSpace.Opens.infLERight (t.X i) (t.X j))) hg
      rw [LinearEquiv.map_smul,
        Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
        smul_eq_mul, mul_one] at happly
      exact happly.symm
    have hcoord_eq : ∀ (i j : t1.I),
        Scheme.Modules.trivializationCoordinate L'.obj (t1'.iso j)
            (TopologicalSpace.Opens.infLERight (t1.X i) (t1.X j))
            (L'.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
              (Scheme.Modules.trivializationGenerator L'.obj (t1'.iso i))) =
          Scheme.Modules.trivializationCoordinate L.obj (t1.iso j)
            (TopologicalSpace.Opens.infLERight (t1.X i) (t1.X j))
            (L.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
              (Scheme.Modules.trivializationGenerator L.obj (t1.iso i))) := by
      intro i j
      have hgen : Scheme.Modules.trivializationGenerator L'.obj (t1'.iso i) =
          (hα.hom.val.app (Opposite.op (t1.X i))).hom
            (Scheme.Modules.trivializationGenerator L.obj (t1.iso i)) := rfl
      have hcoord_app : ∀ (W : Y.left.Opens) (hw : W ⟶ t1.X j) (s : Γ(L'.obj, W)),
          Scheme.Modules.trivializationCoordinate L'.obj (t1'.iso j) hw s =
            Scheme.Modules.trivializationCoordinate L.obj (t1.iso j) hw
              ((hα.inv.val.app (Opposite.op W)).hom s) := fun _ _ _ => rfl
      rw [hgen, hcoord_app]
      congr 1
      have hnat := hα.hom.val.naturality (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
      have hnat_apply := congrArg
        (fun f => f.hom (Scheme.Modules.trivializationGenerator L.obj (t1.iso i))) hnat
      have hcomm : L'.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
          ((hα.hom.val.app (Opposite.op (t1.X i))).hom
            (Scheme.Modules.trivializationGenerator L.obj (t1.iso i))) =
          (hα.hom.val.app (Opposite.op (t1.X i ⊓ t1.X j))).hom
            (L.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
              (Scheme.Modules.trivializationGenerator L.obj (t1.iso i))) :=
        hnat_apply.symm
      rw [hcomm]
      have hinv_app : hα.hom.val.app (Opposite.op (t1.X i ⊓ t1.X j)) ≫
          hα.inv.val.app (Opposite.op (t1.X i ⊓ t1.X j)) = 𝟙 _ := by
        have h := congrArg (fun f : L.obj ⟶ L.obj => f.val.app (Opposite.op (t1.X i ⊓ t1.X j))) hα.hom_inv_id
        exact h
      have hinv := congrArg (fun f => f.hom
        (L.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
          (Scheme.Modules.trivializationGenerator L.obj (t1.iso i)))) hinv_app
      exact hinv
    have hmap_id : ∀ z : ComplexPoint Y, Point.map (𝟙 Y) z = z := fun _ => by simp
    obtain ⟨φ, hφ, _⟩ := generalAnalyticLineBundle_trivialization_independence
      Y Y (𝟙 Y) d L'.obj t1' t2 L₁ L₂
      (fun i => by
        ext z
        simp only [L₁, generalAnalyticLineBundle_eq]
        change z ∈ Point.overOpen (t1.X i) ↔ Point.map (𝟙 Y) z ∈ Point.overOpen (t1.X i)
        rw [hmap_id])
      (fun j => by
        ext z
        simp only [L₂, generalAnalyticLineBundle_eq]
        change z ∈ Point.overOpen (t2.X j) ↔ Point.map (𝟙 Y) z ∈ Point.overOpen (t2.X j)
        rw [hmap_id])
      (fun i j z hz => by
        dsimp only
        rw [hmap_id] at hz ⊢
        rw [hcoord_eq i j]
        simp only [L₁, generalAnalyticLineBundle_eq]
        exact hcoord_core L.obj t1 i j z hz)
      (fun i j z hz => by
        dsimp only
        rw [hmap_id] at hz ⊢
        simp only [L₂, generalAnalyticLineBundle_eq]
        exact hcoord_core L'.obj t2 i j z hz)
    have hproj : ∀ p : Bundle.TotalSpace ℂ L₁.Fiber, (φ p).proj = p.proj := by
      intro p
      let i := L₁.indexAt p.proj
      let j := L₂.indexAt p.proj
      have hi : p.proj ∈ Point.overOpen (t1'.X i) := by
        have h := L₁.mem_baseSet_at p.proj; simp only [i, L₁, generalAnalyticLineBundle_eq] at h ⊢; exact h
      have hj : p.proj ∈ Point.overOpen (t2.X j) := by
        have h := L₂.mem_baseSet_at p.proj; simp only [j, L₂, generalAnalyticLineBundle_eq] at h ⊢; exact h
      have hloc := hφ i j p (by rw [hmap_id]; exact ⟨hi, hj⟩)
      simpa using congrArg Prod.fst hloc
    let ψ (x : ComplexPoint Y) (v : L₁.Fiber x) : L₂.Fiber x :=
      cast (congrArg L₂.Fiber (hproj ⟨x, v⟩)) (φ ⟨x, v⟩).2
    have hφ_eq : ∀ (x : ComplexPoint Y) (v : L₁.Fiber x),
        (⟨x, ψ x v⟩ : Bundle.TotalSpace ℂ L₂.Fiber) = φ ⟨x, v⟩ := by
      intro x v
      refine Bundle.TotalSpace.ext (hproj ⟨x, v⟩).symm ?_
      dsimp only [ψ]
      exact cast_heq _ _
    have hψ_smul : ∀ (x : ComplexPoint Y) (a : ℂ) (v : L₁.Fiber x), ψ x (a • v) = a • ψ x v := by
      intro x a v
      let i := L₁.indexAt x
      let j := L₂.indexAt x
      have hi_base : x ∈ L₁.baseSet i := L₁.mem_baseSet_at x
      have hj_base : x ∈ L₂.baseSet j := L₂.mem_baseSet_at x
      have hi : x ∈ Point.overOpen (t1'.X i) := by
        have h := hi_base; simp only [i, L₁, generalAnalyticLineBundle_eq] at h ⊢; exact h
      have hj : x ∈ Point.overOpen (t2.X j) := by
        have h := hj_base; simp only [j, L₂, generalAnalyticLineBundle_eq] at h ⊢; exact h
      have hp : Point.map (𝟙 Y) x ∈ Point.overOpen (t1'.X i ⊓ t2.X j) := by
        rw [hmap_id]; exact ⟨hi, hj⟩
      have h1 := congrArg Prod.snd (hφ i j ⟨x, a • v⟩ hp)
      have h2 := congrArg Prod.snd (hφ i j ⟨x, v⟩ hp)
      have htriv1 : (L₂.localTriv j ⟨x, ψ x (a • v)⟩).2 = (L₂.localTriv j ⟨x, a • ψ x v⟩).2 := by
        rw [hφ_eq x (a • v), h1]
        have hlin1 : (L₁.localTriv i ⟨x, a • v⟩).2 = a * (L₁.localTriv i ⟨x, v⟩).2 := by
          simpa [smul_eq_mul] using ((L₁.localTriv i).linear ℂ hi_base).map_smul a v
        have hlin2 : (L₂.localTriv j ⟨x, a • ψ x v⟩).2 = a * (L₂.localTriv j ⟨x, ψ x v⟩).2 := by
          simpa [smul_eq_mul] using ((L₂.localTriv j).linear ℂ hj_base).map_smul a (ψ x v)
        rw [hlin1, hlin2, hφ_eq x v, h2]
        ring
      have hsrc1 : (⟨x, ψ x (a • v)⟩ : Bundle.TotalSpace ℂ L₂.Fiber) ∈ (L₂.localTriv j).source :=
        (L₂.mem_localTriv_source j _).mpr hj_base
      have hsrc2 : (⟨x, a • ψ x v⟩ : Bundle.TotalSpace ℂ L₂.Fiber) ∈ (L₂.localTriv j).source :=
        (L₂.mem_localTriv_source j _).mpr hj_base
      have hpair : L₂.localTriv j ⟨x, ψ x (a • v)⟩ = L₂.localTriv j ⟨x, a • ψ x v⟩ :=
        Prod.ext rfl htriv1
      have htot : (⟨x, ψ x (a • v)⟩ : Bundle.TotalSpace ℂ L₂.Fiber) = ⟨x, a • ψ x v⟩ := by
        calc (⟨x, ψ x (a • v)⟩ : Bundle.TotalSpace ℂ L₂.Fiber)
            = (L₂.localTriv j).toOpenPartialHomeomorph.symm (L₂.localTriv j ⟨x, ψ x (a • v)⟩) :=
              ((L₂.localTriv j).toOpenPartialHomeomorph.left_inv hsrc1).symm
          _ = (L₂.localTriv j).toOpenPartialHomeomorph.symm (L₂.localTriv j ⟨x, a • ψ x v⟩) := by
              rw [hpair]
          _ = ⟨x, a • ψ x v⟩ := (L₂.localTriv j).toOpenPartialHomeomorph.left_inv hsrc2
      exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp htot).2
    have hψ_ne : ∀ (x : ComplexPoint Y) (v : L₁.Fiber x), v ≠ 0 → ψ x v ≠ 0 := by
      intro x v hv h0
      have hzero : ψ x 0 = 0 := by simpa using hψ_smul x 0 0
      have heq : φ ⟨x, v⟩ = φ ⟨x, 0⟩ := by rw [← hφ_eq x v, ← hφ_eq x 0, h0, hzero]
      exact hv (eq_of_heq (Bundle.TotalSpace.ext_iff.mp (φ.injective heq)).2)
    let pushFrame (U : TopologicalSpace.Opens (ComplexPoint Y)) (s : LocalFrame d (ComplexPoint Y) L₁.Fiber U) :
        LocalFrame d (ComplexPoint Y) L₂.Fiber U :=
      LocalFrame.mk (fun x => ψ x.1 (s.toSection x))
        (LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := d) (E := L₂.Fiber)
          (fun x => ψ x.1 (s.toSection x))
          (fun x => hψ_ne x.1 (s.toSection x) (s.ne_zero x))
          (by
            have hfun : (fun x : U => (⟨x.1, ψ x.1 (s.toSection x)⟩ : Bundle.TotalSpace ℂ L₂.Fiber)) =
                fun x : U => φ ⟨x.1, s.toSection x⟩ := funext fun x => hφ_eq x.1 (s.toSection x)
            rw [hfun]
            exact φ.contMDiff.comp s.contMDiff))
    let F2 : FrameExtension d (ComplexPoint Y) L₂.Fiber :=
      Classical.choice (frameExtension_class_well_defined d (ComplexPoint Y) L₂.Fiber).1
    let F1 : FrameExtension d (ComplexPoint Y) L₁.Fiber :=
      { extension := F2.extension
        frameSection := fun U s => F2.frameSection U (pushFrame U s)
        degree_one := fun U s => F2.degree_one U (pushFrame U s)
        restrict_frame := fun U V hUV s t hst =>
          F2.restrict_frame U V hUV (pushFrame U s) (pushFrame V t) (fun x => congrArg (ψ x.1) (hst x))
        scale_frame := fun U s t u hstu =>
          F2.scale_frame U (pushFrame U s) (pushFrame U t) u (fun x => by
            dsimp only [pushFrame]
            rw [hstu x, hψ_smul])
        manifold := inferInstance
        vectorBundle := inferInstance
        holomorphicVectorBundle := inferInstance }
    exact (lineBundleClass_eq_extClass d (ComplexPoint Y) L₁.Fiber F1).trans
      (lineBundleClass_eq_extClass d (ComplexPoint Y) L₂.Fiber F2).symm
  dsimp only [algebraicLineBundleFirstChernClass, integralFirstChernClass,
    exponentialChernClass]
  rw [hLBC]

end HodgeAtoms
