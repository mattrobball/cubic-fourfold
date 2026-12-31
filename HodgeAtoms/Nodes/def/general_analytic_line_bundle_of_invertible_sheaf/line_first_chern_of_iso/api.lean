module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points.api
import all TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy
import TauCeti.Geometry.Manifold.VectorBundle.CoordinateHom
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TopologicalSpace.Opens
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- The generator of a rank-one frame that comes from an isomorphism of the unit sheaf with the
restricted module is the image of one, over every smaller open subset. -/
theorem map_trivializationGenerator_of_unit (X : Scheme.{0}) (M : X.Modules) {V W : X.Opens}
    (θ : SheafOfModules.unit (X.ringCatSheaf.over V) ≅ M.over V) (i : W ⟶ V) :
    M.presheaf.map i.op (Scheme.Modules.trivializationGenerator M
        (TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over V) ≪≫ θ)) =
      θ.hom.val.app (.op (Over.mk i)) (1 : X.ringCatSheaf.obj.obj (.op W)) := by
  have hgen : Scheme.Modules.trivializationGenerator M
      (TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over V) ≪≫ θ) =
      θ.hom.val.app (.op (Over.mk (𝟙 V))) (1 : X.ringCatSheaf.obj.obj (.op V)) := by
    change ((TauCeti.SheafOfModules.freePUnitIsoUnit _).inv ≫
      (TauCeti.SheafOfModules.freePUnitIsoUnit _).hom ≫ θ.hom).val.app
        (.op (Over.mk (𝟙 V))) (1 : Γ(X, V)) = _
    rw [Iso.inv_hom_id_assoc]
  rw [hgen]
  have h := PresheafOfModules.naturality_apply θ.hom.val
    (Over.homMk i : Over.mk i ⟶ Over.mk (𝟙 V)).op (1 : X.ringCatSheaf.obj.obj (.op V))
  have h1 : (SheafOfModules.unit (X.ringCatSheaf.over V)).val.map
      (Over.homMk i : Over.mk i ⟶ Over.mk (𝟙 V)).op (1 : X.ringCatSheaf.obj.obj (.op V)) =
        (1 : X.ringCatSheaf.obj.obj (.op W)) := PresheafOfModules.unit_map_one _ _
  rw [h1] at h
  exact h.symm

/-- The change of chart of the topological line bundle of a sheaf with rank-one frames is the
evaluated coordinate of one frame in the other. -/
theorem topologicalLineBundleOnPoints_coordChange_eq_coordinate
    (Y : Over (Spec (CommRingCat.of ℂ))) (M : Y.left.Modules)
    (t : TauCeti.SheafOfModules.LocalTrivializations M) (i j : t.I) (y : ComplexPoint Y) :
    (topologicalLineBundleOnPoints Y M t).coordChange i j y =
      Point.evaluate (t.X i ⊓ t.X j)
        (Scheme.Modules.trivializationCoordinate M (t.iso j) (infLERight (t.X i) (t.X j))
          (M.presheaf.map (infLELeft (t.X i) (t.X j)).op
            (Scheme.Modules.trivializationGenerator M (t.iso i)))) y •
        ContinuousLinearMap.id ℂ ℂ := by
  have h := congrArg (Scheme.Modules.trivializationCoordinate M (t.iso j)
    (infLERight (t.X i) (t.X j))) (topologicalLineBundleOnPointsTransitionUnit_spec Y M t i j)
  rw [LinearEquiv.map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
    smul_eq_mul, mul_one] at h
  rw [h]
  exact ContinuousLinearMap.ext fun v => topologicalLineBundleOnPoints_coordChange_apply Y M t i j y v

/-- An isomorphism of sheaves of modules, each with a chosen atlas of rank-one frames, acts on the
fibres of the two topological line bundles by the evaluated matrix coefficient in the frames chosen
at the point, and this action is continuous on total spaces. -/
theorem topologicalLineBundleOnPoints_iso_frames
    (Y : Over (Spec (CommRingCat.of ℂ))) (M1 M2 : Y.left.Modules)
    (t1 : TauCeti.SheafOfModules.LocalTrivializations M1)
    (t2 : TauCeti.SheafOfModules.LocalTrivializations M2) (αiso : M1 ≅ M2) :
    let Z1 := topologicalLineBundleOnPoints Y M1 t1
    let Z2 := topologicalLineBundleOnPoints Y M2 t2
    let α : M1 ⟶ M2 := αiso.hom
    let ccZ : ∀ (i : t1.I) (j : t2.I), Γ(Y.left, t1.X i ⊓ t2.X j) := fun i j =>
      Scheme.Modules.trivializationCoordinate M2 (t2.iso j) (infLERight (t1.X i) (t2.X j))
        (α.app _ (M1.presheaf.map (infLELeft (t1.X i) (t2.X j)).op
          (Scheme.Modules.trivializationGenerator M1 (t1.iso i))))
    let coeff : t1.I → t2.I → ComplexPoint Y → ℂ := fun i j x =>
      Point.evaluate (t1.X i ⊓ t2.X j) (ccZ i j) x
    ∃ e : ∀ x, Z1.Fiber x ≃L[ℂ] Z2.Fiber x,
      Continuous (fun v : Bundle.TotalSpace ℂ Z1.Fiber =>
        (⟨v.proj, e v.proj v.snd⟩ : Bundle.TotalSpace ℂ Z2.Fiber)) ∧
      ∀ x (v : Z1.Fiber x),
        (show ℂ from e x v) = coeff (Z1.indexAt x) (Z2.indexAt x) x * (show ℂ from v) := by
  classical
  intro Z1 Z2 α ccZ coeff
  have hZ1 : ∀ i, Z1.baseSet i = Point.overOpen (t1.X i) := fun i =>
    topologicalLineBundleOnPoints_baseSet Y M1 t1 i
  have hZ2 : ∀ j, Z2.baseSet j = Point.overOpen (t2.X j) := fun j =>
    topologicalLineBundleOnPoints_baseSet Y M2 t2 j
  have hne : ∀ (i : t1.I) (j : t2.I) (x : ComplexPoint Y),
      x ∈ Z1.baseSet i → x ∈ Z2.baseSet j → coeff i j x ≠ 0 := by
    intro i j x hi hj
    let Ω : Y.left.Opens := t1.X i ⊓ t2.X j
    let β : M1.over (t1.X i) ≅ M2.over (t1.X i) :=
      (SheafOfModules.overFunctor Y.left.ringCatSheaf (t1.X i)).mapIso αiso
    let eα : SheafOfModules.free (R := Y.left.ringCatSheaf.over (t1.X i)) PUnit ≅
        M2.over (t1.X i) :=
      t1.iso i ≪≫ β
    let genα : Γ(M2, t1.X i) :=
      α.app (t1.X i) (Scheme.Modules.trivializationGenerator M1 (t1.iso i))
    have hgen : Scheme.Modules.trivializationGenerator M2 eα = genα := by
      show Scheme.Modules.trivializationGenerator M2 eα =
        α.app (t1.X i) (Scheme.Modules.trivializationGenerator M1 (t1.iso i))
      change ((TauCeti.SheafOfModules.freePUnitIsoUnit _).inv ≫ eα.hom).val.app
          (Opposite.op (Over.mk (𝟙 (t1.X i)))) (1 : Γ(Y.left, t1.X i)) =
        α.app (t1.X i) (((TauCeti.SheafOfModules.freePUnitIsoUnit _).inv ≫
          (t1.iso i).hom).val.app (Opposite.op (Over.mk (𝟙 (t1.X i))))
          (1 : Γ(Y.left, t1.X i)))
      rw [TauCeti.SheafOfModules.freePUnitIsoUnit_inv,
        show eα.hom = (t1.iso i).hom ≫ β.hom from rfl,
        ← CategoryTheory.Category.assoc]
      rfl
    have hnat : α.app Ω (M1.presheaf.map (infLELeft (t1.X i) (t2.X j)).op
          (Scheme.Modules.trivializationGenerator M1 (t1.iso i))) =
        M2.presheaf.map (infLELeft (t1.X i) (t2.X j)).op genα :=
      ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map α).naturality_apply _ _
    have hcc : M2.presheaf.map (infLELeft (t1.X i) (t2.X j)).op genα =
        ccZ i j • M2.presheaf.map (infLERight (t1.X i) (t2.X j)).op
          (Scheme.Modules.trivializationGenerator M2 (t2.iso j)) := by
      rw [← hnat]
      exact Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        M2 (t2.iso j) (infLERight (t1.X i) (t2.X j)) _
    let dd : Γ(Y.left, Ω) := Scheme.Modules.trivializationCoordinate M2 eα
      (infLELeft (t1.X i) (t2.X j))
      (M2.presheaf.map (infLERight (t1.X i) (t2.X j)).op
        (Scheme.Modules.trivializationGenerator M2 (t2.iso j)))
    have hdd : M2.presheaf.map (infLERight (t1.X i) (t2.X j)).op
          (Scheme.Modules.trivializationGenerator M2 (t2.iso j)) =
        dd • M2.presheaf.map (infLELeft (t1.X i) (t2.X j)).op genα := by
      rw [← hgen]
      exact Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        M2 eα (infLELeft (t1.X i) (t2.X j)) _
    have hone : (1 : Γ(Y.left, Ω)) = ccZ i j * dd := by
      have h1 : M2.presheaf.map (infLELeft (t1.X i) (t2.X j)).op genα =
          (ccZ i j * dd) • M2.presheaf.map (infLELeft (t1.X i) (t2.X j)).op
            (Scheme.Modules.trivializationGenerator M2 eα) := by
        have step1 := hcc.trans (congrArg (fun s => ccZ i j • s) hdd)
        rw [step1, smul_smul, ← hgen]
      have h2 : M2.presheaf.map (infLELeft (t1.X i) (t2.X j)).op genα =
          (1 : Γ(Y.left, Ω)) • M2.presheaf.map (infLELeft (t1.X i) (t2.X j)).op
            (Scheme.Modules.trivializationGenerator M2 eα) := by
        rw [one_smul, hgen]
      exact ((Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
          M2 eα (infLELeft (t1.X i) (t2.X j))
          (M2.presheaf.map
            (infLELeft (t1.X i) (t2.X j)).op
            genα)).unique h1 h2).symm
    have hunit : IsUnit (ccZ i j) := isUnit_iff_exists_inv.mpr ⟨dd, hone.symm⟩
    rw [hZ1] at hi
    rw [hZ2] at hj
    have hxΩ : x ∈ Point.overOpen Ω := ⟨hi, hj⟩
    have hbo : x ∈ Point.overOpen (Y.left.basicOpen (ccZ i j)) := by
      rw [Scheme.basicOpen_of_isUnit _ hunit]
      exact hxΩ
    exact ((Point.mem_overOpen_basicOpen_iff_isUnit_evaluate (ccZ i j) x hxΩ).mp hbo).ne_zero
  have hcompat : ∀ (i i' : t1.I) (j j' : t2.I) (x : ComplexPoint Y),
      x ∈ Z1.baseSet i → x ∈ Z1.baseSet i' → x ∈ Z2.baseSet j → x ∈ Z2.baseSet j' →
      ∀ v : ℂ, Z2.coordChange j j' x (coeff i j x * v) =
        coeff i' j' x * Z1.coordChange i i' x v := by
    intro i i' j j' x hi hi' hj hj' v
    let U0 : Y.left.Opens := t1.X i ⊓ t1.X i'
    let A' : Y.left.Opens := U0 ⊓ (t2.X j ⊓ t2.X j')
    let hAU : A' ⟶ U0 := homOfLE inf_le_left
    let hAj : A' ⟶ t2.X j := homOfLE (inf_le_right.trans inf_le_left)
    let hAj' : A' ⟶ t2.X j' := homOfLE (inf_le_right.trans inf_le_right)
    let s0 : Γ(M1, U0) := M1.presheaf.map (infLELeft (t1.X i) (t1.X i')).op
      (Scheme.Modules.trivializationGenerator M1 (t1.iso i))
    let q : Γ(M2, U0) := α.app U0 s0
    rw [hZ1] at hi hi'
    rw [hZ2] at hj hj'
    have hxA : x ∈ Point.overOpen A' := ⟨⟨hi, hi'⟩, hj, hj'⟩
    have hnatq : M2.presheaf.map hAU.op q =
        α.app A' (M1.presheaf.map hAU.op s0) :=
      (((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map α).naturality_apply
        hAU.op s0).symm
    have hevalα2 : ∀ (a : t1.I) (b : t2.I) (hUa : U0 ⟶ t1.X a) (hAb : A' ⟶ t2.X b),
        Point.evaluate A' (Scheme.Modules.trivializationCoordinate M2 (t2.iso b) hAb
          (M2.presheaf.map hAU.op q)) x =
        Point.evaluate U0 (Scheme.Modules.trivializationCoordinate M1 (t1.iso a)
          hUa s0) x * coeff a b x := by
      intro a b hUa hAb
      let a0 := Scheme.Modules.trivializationCoordinate M1 (t1.iso a) hUa s0
      let l : A' ⟶ t1.X a ⊓ t2.X b := homOfLE (le_inf (hAU.le.trans hUa.le) hAb.le)
      have hs : s0 = a0 • M1.presheaf.map hUa.op
          (Scheme.Modules.trivializationGenerator M1 (t1.iso a)) :=
        Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
          M1 (t1.iso a) hUa s0
      have hsec : α.app A' (M1.presheaf.map hAU.op s0) =
          Y.left.presheaf.map hAU.op a0 • M2.presheaf.map l.op
            (α.app _ (M1.presheaf.map (infLELeft (t1.X a) (t2.X b)).op
              (Scheme.Modules.trivializationGenerator M1 (t1.iso a)))) := by
        conv_lhs => rw [hs]
        rw [Scheme.Modules.map_smul, Scheme.Modules.Hom.app_smul]
        congr 1
        have e2 : (l ≫ infLELeft (t1.X a) (t2.X b)) = (hAU ≫ hUa) :=
          Subsingleton.elim _ _
        have hnat2 : M2.presheaf.map l.op
              (α.app _ (M1.presheaf.map (infLELeft (t1.X a) (t2.X b)).op
                (Scheme.Modules.trivializationGenerator M1 (t1.iso a)))) =
            α.app A' (M1.presheaf.map l.op
              (M1.presheaf.map (infLELeft (t1.X a) (t2.X b)).op
                (Scheme.Modules.trivializationGenerator M1 (t1.iso a)))) :=
          (((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
            α).naturality_apply l.op _).symm
        rw [hnat2]
        congr 1
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, e2]
      have hc := Scheme.Modules.trivializationCoordinate_map M2 (t2.iso b)
        (infLERight (t1.X a) (t2.X b)) l
        (α.app _ (M1.presheaf.map (infLELeft (t1.X a) (t2.X b)).op
          (Scheme.Modules.trivializationGenerator M1 (t1.iso a))))
      rw [show l ≫ infLERight (t1.X a) (t2.X b) = hAb from Subsingleton.elim _ _] at hc
      have hmul (bb c : Γ(Y.left, A')) :
          Point.evaluate A' (bb * c) x =
            Point.evaluate A' bb x * Point.evaluate A' c x := by
        simp only [← Point.evaluationHom_apply A' ⟨x, hxA⟩, map_mul]
      have hres₁ := Point.evaluate_res (show A' ≤ U0 from hAU.le) a0 x hxA
      have hres₂ := Point.evaluate_res (show A' ≤ t1.X a ⊓ t2.X b from l.le)
        (Scheme.Modules.trivializationCoordinate M2 (t2.iso b)
          (infLERight (t1.X a) (t2.X b))
          (α.app _ (M1.presheaf.map (infLELeft (t1.X a) (t2.X b)).op
            (Scheme.Modules.trivializationGenerator M1 (t1.iso a))))) x hxA
      calc Point.evaluate A' (Scheme.Modules.trivializationCoordinate M2 (t2.iso b)
              hAb (M2.presheaf.map hAU.op q)) x
          = Point.evaluate A' (Scheme.Modules.trivializationCoordinate M2 (t2.iso b)
              hAb (α.app A' (M1.presheaf.map hAU.op s0))) x := by
            rw [hnatq]
        _ = Point.evaluate A' (Y.left.presheaf.map hAU.op a0 *
              Y.left.presheaf.map l.op
                (Scheme.Modules.trivializationCoordinate M2 (t2.iso b)
                  (infLERight (t1.X a) (t2.X b))
                  (α.app _ (M1.presheaf.map (infLELeft (t1.X a) (t2.X b)).op
                    (Scheme.Modules.trivializationGenerator M1 (t1.iso a)))))) x := by
            congr 1
            rw [hsec, LinearEquiv.map_smul, hc, smul_eq_mul]
        _ = _ := by
            rw [hmul]
            exact congrArg₂ (· * ·) hres₁.symm hres₂.symm
    have k1 := hevalα2 i j (infLELeft (t1.X i) (t1.X i')) hAj
    have k1' := hevalα2 i' j' (infLERight (t1.X i) (t1.X i')) hAj'
    have k2 := evaluate_frameCoordinate_change M2 (t2.iso j) (t2.iso j') hAj hAj'
      (M2.presheaf.map hAU.op q) x hxA
    have hone : Point.evaluate U0 (Scheme.Modules.trivializationCoordinate M1
        (t1.iso i) (infLELeft (t1.X i) (t1.X i')) s0) x = 1 := by
      have hxU0 : x ∈ Point.overOpen U0 := ⟨hi, hi'⟩
      simp only [s0]
      rw [Scheme.Modules.trivializationCoordinate_map_trivializationGenerator]
      exact (Point.evaluationHom_apply U0 ⟨x, hxU0⟩ 1).symm.trans
        (map_one (Point.evaluationHom U0 ⟨x, hxU0⟩).hom)
    rw [hone, one_mul] at k1
    have key := k2.symm.trans k1'
    rw [k1] at key
    refine (congrArg (fun T : ℂ →L[ℂ] ℂ => T (coeff i j x * v))
      (topologicalLineBundleOnPoints_coordChange_eq_coordinate Y M2 t2 j j' x)).trans ?_
    refine Eq.trans ?_ (congrArg (fun T : ℂ →L[ℂ] ℂ => coeff i' j' x * T v)
      (topologicalLineBundleOnPoints_coordChange_eq_coordinate Y M1 t1 i i' x)).symm
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * v) key).trans
      ((congrArg (· * v) (mul_comm _ _)).trans (mul_assoc _ _ _)))
  have hcap : ∀ (i : t1.I) (j : t2.I),
      Z1.baseSet i ∩ Z2.baseSet j = Point.overOpen (t1.X i ⊓ t2.X j) := by
    intro i j
    rw [hZ1 i, hZ2 j]
    ext x
    simp only [Set.mem_inter_iff, Point.overOpen, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      TopologicalSpace.Opens.mem_inf]
  have hcont : ∀ (i : t1.I) (j : t2.I),
      ContinuousOn (coeff i j) (Z1.baseSet i ∩ Z2.baseSet j) := by
    intro i j
    rw [hcap i j]
    show ContinuousOn (fun x => Point.evaluate (t1.X i ⊓ t2.X j) (ccZ i j) x)
      (Point.overOpen (t1.X i ⊓ t2.X j))
    rw [continuousOn_iff']
    intro V hV
    refine ⟨Point.overOpen (t1.X i ⊓ t2.X j) ∩
      (fun z => Point.evaluate (t1.X i ⊓ t2.X j) (ccZ i j) z) ⁻¹' V,
      Point.isOpen_overOpen_inter_preimage _ _ _ hV, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Point.overOpen, TopologicalSpace.Opens.mem_inf,
      Set.mem_ofPred_eq]
    tauto
  let a : VectorBundleCore.CoordinateHom Z1 Z2 :=
    { operator := fun i j =>
        ⟨(Z1.baseSet i ∩ Z2.baseSet j).domRestrict
          (fun x => coeff i j x • ContinuousLinearMap.id ℂ ℂ),
         ((hcont i j).smul continuousOn_const).domRestrict⟩,
      compatible := by
        intro i i' j j' x hi hi' hj hj' v
        exact hcompat i i' j j' x hi hi' hj hj' v }
  have ha_bij : ∀ x, Function.Bijective (a.fiberMap x) := by
    intro x
    have hne' := hne (Z1.indexAt x) (Z2.indexAt x) x (Z1.mem_baseSet_at x)
      (Z2.mem_baseSet_at x)
    have hfm : a.fiberMap x =
        coeff (Z1.indexAt x) (Z2.indexAt x) x • ContinuousLinearMap.id ℂ ℂ := by
      rw [VectorBundleCore.CoordinateHom.fiberMap_def]; rfl
    rw [hfm]
    have hScale : (⇑(coeff (Z1.indexAt x) (Z2.indexAt x) x •
        ContinuousLinearMap.id ℂ ℂ) : ℂ → ℂ) =
        ⇑(LinearEquiv.smulOfNeZero ℂ ℂ _ hne') := by
      funext v
      simp only [smul_apply, ContinuousLinearMap.id_apply, LinearEquiv.smulOfNeZero_apply]
    rw [hScale]
    exact (LinearEquiv.smulOfNeZero ℂ ℂ _ hne').bijective
  refine ⟨a.fiberEquiv ha_bij, ?_, ?_⟩
  · have hfun : (fun v : Bundle.TotalSpace ℂ Z1.Fiber =>
        (⟨v.proj, a.fiberEquiv ha_bij v.proj v.snd⟩ :
          Bundle.TotalSpace ℂ Z2.Fiber)) =
        a.totalSpaceMap := by
      funext ⟨x, v⟩
      rw [VectorBundleCore.CoordinateHom.totalSpaceMap_mk,
        VectorBundleCore.CoordinateHom.fiberEquiv_apply]
    rw [hfun]
    exact a.continuous_totalSpaceMap
  · intro x v
    rw [VectorBundleCore.CoordinateHom.fiberEquiv_apply,
      VectorBundleCore.CoordinateHom.fiberMap_def]
    rfl

/-- Invertible sheaf isomorphisms act on analytic fibres by the evaluated
matrix coefficient in the frames chosen at the point. -/
theorem generalAnalyticLineBundle_iso_frames
    (Y : Over (Spec (CommRingCat.of ℂ)))
    (M1 M2 : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) (αiso : M1.obj ≅ M2.obj) :
    let Z1 := generalAnalyticLineBundle Y M1
    let Z2 := generalAnalyticLineBundle Y M2
    let t1 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M1.obj
    let t2 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M2.obj
    let α : M1.obj ⟶ M2.obj := αiso.hom
    let ccZ : ∀ (i : t1.I) (j : t2.I), Γ(Y.left, t1.X i ⊓ t2.X j) := fun i j =>
      Scheme.Modules.trivializationCoordinate M2.obj (t2.iso j) (infLERight (t1.X i) (t2.X j))
        (α.app _ (M1.obj.presheaf.map (infLELeft (t1.X i) (t2.X j)).op
          (Scheme.Modules.trivializationGenerator M1.obj (t1.iso i))))
    let coeff : t1.I → t2.I → ComplexPoint Y → ℂ := fun i j x =>
      Point.evaluate (t1.X i ⊓ t2.X j) (ccZ i j) x
    ∃ e : ∀ x, Z1.Fiber x ≃L[ℂ] Z2.Fiber x,
      Continuous (fun v : Bundle.TotalSpace ℂ Z1.Fiber =>
        (⟨v.proj, e v.proj v.snd⟩ : Bundle.TotalSpace ℂ Z2.Fiber)) ∧
      ∀ x (v : Z1.Fiber x),
        (show ℂ from e x v) = coeff (Z1.indexAt x) (Z2.indexAt x) x * (show ℂ from v) := by
  rw [generalAnalyticLineBundle_eq, generalAnalyticLineBundle_eq]
  exact topologicalLineBundleOnPoints_iso_frames Y M1.obj M2.obj _ _ αiso

/-- Isomorphic invertible sheaves on a complex scheme have the same integral line
first Chern class of their analytic line bundles on complex points: the sheaf
isomorphism induces a bundle isomorphism by the evaluated frame coordinates. -/
theorem generalAnalyticLineBundle_lineFirstChernClass_eq_of_iso
    (Y : Over (Spec (CommRingCat.of ℂ)))
    {M1 M2 : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left} (e : M1 ≅ M2) :
    TauCeti.lineFirstChernClass ℂ (generalAnalyticLineBundle Y M1).Fiber
        (Module.finrank_self ℂ) =
      TauCeti.lineFirstChernClass ℂ (generalAnalyticLineBundle Y M2).Fiber
        (Module.finrank_self ℂ) := by
  classical
  let Z1 := generalAnalyticLineBundle Y M1
  let Z2 := generalAnalyticLineBundle Y M2
  let αiso : M1.obj ≅ M2.obj :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left).ι.mapIso e
  obtain ⟨φ, hφ, _⟩ := generalAnalyticLineBundle_iso_frames Y M1 M2 αiso
  have hfc : TauCeti.firstChernClass ℂ Z1.Fiber =
      TauCeti.firstChernClass ℂ Z2.Fiber :=
    TauCeti.firstChernClass_eq_of_fiberwise (φ := φ) hφ
  rw [TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ),
    TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ)] at hfc
  exact hfc

end HodgeAtoms
