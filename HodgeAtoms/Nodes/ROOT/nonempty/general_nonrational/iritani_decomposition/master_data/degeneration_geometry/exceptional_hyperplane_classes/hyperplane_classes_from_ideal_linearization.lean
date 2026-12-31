module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.def.projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_linearization_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_analytic_pullback_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.dual_linearization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.scheme_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api


@[expose] public section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj
namespace HodgeAtoms
set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "," e "]" =>
  ((Over.homMk (I).subschemeι rfl :
    Over.mk ((I).subschemeι ≫ (X).hom) ⟶ X) ⊗ₘ e).left.ker
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => Bl[X ⊗ Pline, masterBlowupCentre X I]
local notation "E[" X "," I "]" => (masterBlowupCentre X I).exceptionalDivisor
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "D̂[" X "," I "]" =>
  Over.mk ((E[X,I]).subschemeι ≫ (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)



/-- Given the pointwise coheight shift from `Z` to `X` by `r`, a linearization `lin`
commuting with the exceptional ideal inclusion into the structure sheaf extends to
ordinary and equivariant exceptional hyperplane class data with ideal linearization `lin`. -/
@[blueprint "hyperplane_classes_from_ideal_linearization"]
theorem hyperplaneClassesFromIdealLinearization
    (X : Over S)
    (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [AlgebraicGeometry.IsIntegral Z.subscheme]
    [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z))
    (g : degenerationGeometry X Z
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (lin :
      let act : ModObj (Grp.X T) W[X,Z] :=
        letI := g.action
        letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
        ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X Z)
      @CoherentLinearizationGeneral S (Grp.X T) inferInstance (W[X,Z]).left (W[X,Z]).hom act
      g.deformationCartier.toInvertibleSheaf.obj)
    (hlin :
      let act : ModObj (Grp.X T) W[X,Z] :=
        letI := g.action
        letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
        ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X Z)
      letI := act
      let a := (ModObj.smul (M := (T).X) (X := W[X,Z])).left
      let q := (snd (T).X W[X,Z]).left
      let i : g.deformationCartier.toInvertibleSheaf.obj ⟶ 𝟙_ (W[X,Z]).left.Modules :=
        eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ (E[X,Z]).sheafι
      let linIso := @CoherentLinearizationGeneral.pullbackIso _ _ _ _ _ act _ lin
      linIso.hom ≫ (Scheme.Modules.pullback q).map i ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom =
        (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom) :
    ∃ c : DegenerationHyperplaneClasses g, c.idealLinearization = lin := by
  letI : AlgebraicGeometry.IsIntegral X.left := hX.1
  letI : IsProjective X.hom := hX.2
  obtain ⟨n, hnDsm, hnWsm, hnDproj, hnWproj⟩ :=
    degenerationExceptionalAndBlowupProjectiveSmooth X hX Z r hr hcodim
  letI := hnDproj
  letI := hnWproj
  letI := hnDsm
  letI := hnWsm
  haveI : LocallyOfFiniteType (masterBlowup X Z).hom := inferInstance
  have hWhom : (W[X,Z]).hom =
      (masterBlowupIso X Z).inv.left ≫ (masterBlowup X Z).hom :=
    ((masterBlowupIso X Z).inv.w).symm
  haveI : LocallyOfFiniteType (W[X,Z]).hom := by
    rw [hWhom]; infer_instance
  haveI : LocallyOfFiniteType (D̂[X,Z]).hom := inferInstance
  haveI : IsLocallyNoetherian (W[X,Z]).left :=
    LocallyOfFiniteType.isLocallyNoetherian (W[X,Z]).hom
  haveI : IsLocallyNoetherian (D̂[X,Z]).left :=
    LocallyOfFiniteType.isLocallyNoetherian (D̂[X,Z]).hom
  let actW : ModObj (Grp.X T) W[X,Z] :=
    letI := g.action
    letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X Z)
  letI := actW
  letI : ModObj (Grp.X T) (Over.mk (W[X,Z]).hom) := actW
  letI := g.exceptionalAction
  letI : ModObj (Grp.X T) (Over.mk (D̂[X,Z]).hom) := g.exceptionalAction
  obtain ⟨dl, hdl⟩ := dualLinearization_exists (W[X,Z]).hom
    g.deformationCartier.toInvertibleSheaf lin
  let jOver : D̂[X,Z] ⟶ W[X,Z] := Over.homMk (E[X,Z]).subschemeι rfl
  have hjOver : jOver = masterBlowupExceptionalι X Z ≫ (masterBlowupIso X Z).hom :=
    (masterBlowupExceptionalι_comp_iso X Z).symm
  have hjF : ((Grp.X T) ◁ jOver).left ≫ (fst (Grp.X T) W[X,Z]).left =
      (fst (Grp.X T) D̂[X,Z]).left :=
    congrArg (fun f => f.left)
      (CartesianMonoidalCategory.whiskerLeft_fst (Grp.X T) jOver)
  have hjQ : ((Grp.X T) ◁ jOver).left ≫ (snd (Grp.X T) W[X,Z]).left =
      (snd (Grp.X T) D̂[X,Z]).left ≫ (E[X,Z]).subschemeι :=
    congrArg (fun f => f.left)
      (CartesianMonoidalCategory.whiskerLeft_snd (Grp.X T) jOver)
  letI : ModObj (Grp.X T) (masterBlowup X Z) := g.action
  haveI hmaster : IsModHom (Grp.X T) (masterBlowupExceptionalι X Z) :=
    g.exceptional_equivariant
  have hW : ModObj.smul (M := Grp.X T) (X := W[X,Z]) =
      ((Grp.X T) ◁ (masterBlowupIso X Z).inv) ≫
        (ModObj.smul (M := Grp.X T) (X := masterBlowup X Z)) ≫
        (masterBlowupIso X Z).hom := by
    simp only [actW, ModObj.ofIso_smul]
    simp [MonoidalLeftActionStruct.actionHom]
  have hjAOver : (ModObj.smul (M := Grp.X T) (X := D̂[X,Z])) ≫ jOver =
      ((Grp.X T) ◁ jOver) ≫ (ModObj.smul (M := Grp.X T) (X := W[X,Z])) := by
    rw [hjOver, hW]
    simp only [CategoryTheory.MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [IsModHom.smul_hom_assoc]
    simp [MonoidalLeftActionStruct.actionHomRight,
      CategoryTheory.MonoidalCategory.whiskerLeft_comp]
  have hjA : (ModObj.smul (M := Grp.X T) (X := Over.mk (D̂[X,Z]).hom)).left ≫
        (E[X,Z]).subschemeι =
      ((Grp.X T) ◁ jOver).left ≫
        (ModObj.smul (M := Grp.X T) (X := Over.mk (W[X,Z]).hom)).left :=
    congrArg (fun f => f.left) hjAOver
  obtain ⟨jl, hjl⟩ := hyperplaneLinearization_pullback (W[X,Z]).hom (D̂[X,Z]).hom
    g.deformationCartier.toInvertibleSheaf lin (E[X,Z]).subschemeι rfl
    ((Grp.X T) ◁ jOver).left hjA hjQ hjF
  have hanalytic :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Grp.X T)) (ComplexPoint (masterBlowup X Z)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X Z)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (Grp.X T)) (ComplexPoint D̂[X,Z]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,Z]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,Z]),
      Point.continuousMap (masterBlowupExceptionalι X Z) (t • y) =
        t • Point.continuousMap (masterBlowupExceptionalι X Z) y := by
    intro t y
    letI : MulAction (𝟙_ (Over S) ⟶ (Grp.X T)) (ComplexPoint D̂[X,Z]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,Z]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    change (t • y) ≫ masterBlowupExceptionalι X Z =
      lift (ClosedPointAction.pointsEquiv.symm t) (y ≫ masterBlowupExceptionalι X Z) ≫
        g.action.smul
    exact IsModHom.map_smul _ _ _
  have heq :
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (Over.mk (D̂[X,Z]).hom)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (D̂[X,Z]).hom)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (Over.mk (W[X,Z]).hom)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (W[X,Z]).hom)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk (D̂[X,Z]).hom)),
      Point.continuousMap
          (Over.homMk (E[X,Z]).subschemeι rfl :
            Over.mk (D̂[X,Z]).hom ⟶ Over.mk (W[X,Z]).hom) (t • y) =
        t • Point.continuousMap
          (Over.homMk (E[X,Z]).subschemeι rfl :
            Over.mk (D̂[X,Z]).hom ⟶ Over.mk (W[X,Z]).hom) y := by
    intro t y
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (Over.mk (D̂[X,Z]).hom)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (D̂[X,Z]).hom)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (Over.mk (W[X,Z]).hom)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (W[X,Z]).hom)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    have hj : (Over.homMk (E[X,Z]).subschemeι rfl :
        Over.mk (D̂[X,Z]).hom ⟶ Over.mk (W[X,Z]).hom) =
        masterBlowupExceptionalι X Z ≫ (masterBlowupIso X Z).hom :=
      (masterBlowupExceptionalι_comp_iso X Z).symm
    change (t • y) ≫ (Over.homMk (E[X,Z]).subschemeι rfl :
        Over.mk (D̂[X,Z]).hom ⟶ Over.mk (W[X,Z]).hom) =
      lift (ClosedPointAction.pointsEquiv.symm t)
        (y ≫ (Over.homMk (E[X,Z]).subschemeι rfl :
          Over.mk (D̂[X,Z]).hom ⟶ Over.mk (W[X,Z]).hom)) ≫
        ((𝟙 (Grp.X T) ⊗ₘ (masterBlowupIso X Z).inv) ≫ g.action.smul ≫
          (masterBlowupIso X Z).hom)
    rw [hj, ← Category.assoc]
    have h' : (t • y) ≫ masterBlowupExceptionalι X Z =
        lift (ClosedPointAction.pointsEquiv.symm t) (y ≫ masterBlowupExceptionalι X Z) ≫
          g.action.smul := hanalytic t y
    rw [h', Category.assoc, ← Category.assoc (lift _ (y ≫ masterBlowupExceptionalι X Z ≫ _))]
    congr 1
    rw [lift_map, Category.comp_id, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  obtain ⟨aD, aH, hclass⟩ := hyperplaneAnalyticPullbackDual (D̂[X,Z]).hom (W[X,Z]).hom
    g.deformationCartier.toInvertibleSheaf lin dl hdl (E[X,Z]).subschemeι rfl
    ((Grp.X T) ◁ jOver).left hjA hjQ hjF jl hjl heq
  obtain ⟨hCart, hN, hrank, e, dX, dD, hXs, hDs, hXt2, hDt2, hXc, hDc, -, -⟩ :=
    ordinary_exceptional_hyperplane_identity Z X.hom (Z.subschemeι ≫ X.hom) rfl r hr hcodim
  letI := hXs
  letI := hDs
  letI := hXt2
  letI := hDt2
  letI := hXc
  letI := hDc
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (Over.mk (D̂[X,Z]).hom)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (D̂[X,Z]).hom)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (Over.mk (D̂[X,Z]).hom)
  refine ⟨{
    idealLinearization := lin
    idealLinearization_inclusion := hlin
    divisorLinearization := dl
    divisorLinearization_dual := ?_
    hyperplaneLinearization := jl
    hyperplaneLinearization_pullback := ?_
    analyticDivisor := aD
    analyticHyperplane := aH
    analyticInclusion_equivariant := hanalytic
    ordinaryAmbientDimension := dX
    ordinaryDivisorDimension := dD
    ordinaryAmbientSmooth := hXs
    ordinaryDivisorSmooth := hDs
    ordinaryAmbientHausdorff := hXt2
    ordinaryAmbientSecondCountable := hXc
    ordinaryDivisorHausdorff := hDt2
    ordinaryDivisorSecondCountable := hDc
    p := complexIntegralClass (TopCat.of (ComplexPoint D[X,Z])) 2
      (algebraicLineBundleFirstChernClass D[X,Z] dD
        ((InvertibleSheaf.pullback Z.exceptionalDivisor.subschemeι).obj
          g.ordinaryCartier.toInvertibleSheaf))
    p_firstChern := rfl
    p_restriction := ?_
    pHat := equivariantFirstChernClass (ComplexPoint (Over.mk (D̂[X,Z]).hom))
      (topologicalLineBundleOnPoints (Over.mk (D̂[X,Z]).hom)
        ((InvertibleSheaf.pullback (E[X,Z]).subschemeι).obj
          g.deformationCartier.toInvertibleSheaf).obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
      aH.lift aH.lift_one aH.lift_mul aH.lift_continuous
    pHat_firstChern := rfl
    pHat_restriction := ?_ }, rfl⟩
  · exact hdl
  · refine ⟨hjA, hjQ.symm, ?_⟩
    dsimp only
    exact hjl
  · dsimp only
    have h1 : algebraicLineBundleFirstChernClass D[X,Z] dD
        ((InvertibleSheaf.pullback Z.exceptionalDivisor.subschemeι).obj
          g.ordinaryCartier.toInvertibleSheaf) =
      AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap
          (Over.homMk Z.exceptionalDivisor.subschemeι rfl : D[X,Z] ⟶ Bl[X,Z])))
        (algebraicLineBundleFirstChernClass Bl[X,Z] dX
          g.ordinaryCartier.toInvertibleSheaf) :=
      (algebraicLineBundleFirstChernClass_pullback D[X,Z] Bl[X,Z] dD dX
        (Over.homMk Z.exceptionalDivisor.subschemeι rfl : D[X,Z] ⟶ Bl[X,Z])
        g.ordinaryCartier.toInvertibleSheaf).symm
    rw [complexIntegralClass_singularCohomologyMap, algebraicLineBundleFirstChernClass_dual,
      map_neg, complexIntegralClass_neg, neg_neg, h1]
  · exact hclass

end HodgeAtoms
