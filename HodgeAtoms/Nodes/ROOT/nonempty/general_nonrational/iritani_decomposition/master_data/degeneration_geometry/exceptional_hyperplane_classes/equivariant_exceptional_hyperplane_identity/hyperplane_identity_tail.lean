module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_analytic_pullback_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_analytic_pullback_dual.analytic_pullback_chern_restrict
import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty
import Hironaka.Scheme.BlowUp.Composite
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action
public import HodgeAtoms.Nodes.def.analytic_line_linearization
public import HodgeAtoms.Nodes.def.general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import Mathlib.Data.Finsupp.Interval
import Mathlib.Topology.Sheaves.Flasque
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.CategoryTheory.Monoidal.Limits

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonObj MonoidalCategory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "pback" => Scheme.Modules.pullback

/-- The pulled-back comparison of an invertible sheaf's dual, written through the finite
locally free dual, is the internal-Hom base-change comparison followed by the unit identification. -/
theorem dualCompare_hom_eq {U V : Scheme} (b : V ⟶ U) (Q : InvertibleSheaf U) :
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b
        ((InvertibleSheaf.toFiniteLocallyFree U).obj Q).dual).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree V).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso b ((InvertibleSheaf.toFiniteLocallyFree U).obj Q)) ≪≫
      eqToIso (congrArg SheafOfModules.dual
        (FiniteLocallyFreeSheaf.pullback_obj_obj b
          ((InvertibleSheaf.toFiniteLocallyFree U).obj Q)))).hom =
    ((pback b).ihomComparison Q.obj).app (𝟙_ U.Modules) ≫
      (ihom ((pback b).obj Q.obj)).map (pullbackObjUnitIso b).hom := by
  change (eqToIso _).hom ≫ ((Scheme.Modules.isFiniteLocallyFree V).ι.mapIso _).hom ≫
      (eqToIso _).hom = _
  simp only [Functor.mapIso_hom, ObjectProperty.ι_map, eqToIso.hom]
  erw [eqToIso.hom]
  rw [FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom]
  refine (eqToHom_comp_iff _ _ _).mpr ?_
  refine (comp_eqToHom_iff _ _ _).mpr ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- Analytic tail of the exceptional hyperplane identity: for objects `D'` and `W'` of
`Over S` with explicit torus actions and an equivariant map `j` over `S` into a linearized
invertible sheaf `L` with dual linearization `dl`, and an equivariant isomorphism of
`j^* L` with a linearized line `O1`, the equivariant first Chern class of an analytic
realization of `O1` is minus the Borel restriction of that of `L^∨`. -/
theorem ehypAnalyticTail {D' W' : Over S} (instD : ModObj T D') (instW : ModObj T W')
    (L : InvertibleSheaf W'.left)
    (lin : @CoherentLinearizationGeneral S T inferInstance W'.left W'.hom instW L.obj)
    (dl : @CoherentLinearizationGeneral S T inferInstance W'.left W'.hom instW L.dual.obj)
    (hdual :
      let a := (ModObj.smul (M := T) (X := Over.mk W'.hom) (self := instW)).left
      let q := (snd T (Over.mk W'.hom)).left
      let unit := 𝟙_ ((Over.forget S).obj (T ⊗ Over.mk W'.hom)).Modules
      let dualAt (b : (Over.forget S).obj (T ⊗ Over.mk W'.hom) ⟶ W'.left) :=
        (Scheme.Modules.pullback b).map (eqToHom (InvertibleSheaf.dual_obj L)) ≫
          ((Scheme.Modules.pullback b).ihomComparison L.obj).app (𝟙_ W'.left.Modules) ≫
          (ihom ((Scheme.Modules.pullback b).obj L.obj)).map
            (Scheme.Modules.pullbackObjUnitIso b).hom
      dualAt a ≫ (MonoidalClosed.pre (@CoherentLinearizationGeneral.pullbackIso S T _ W'.left W'.hom instW _ lin).inv).app unit =
        (@CoherentLinearizationGeneral.pullbackIso S T _ W'.left W'.hom instW _ dl).hom ≫ dualAt q)
    (j : D'.left ⟶ W'.left) (hj : j ≫ W'.hom = D'.hom)
    (hmod : IsModHom T (Over.homMk j hj : D' ⟶ W'))
    (ha : (ModObj.smul (M := T) (X := D')).left ≫ j =
      (T ◁ (Over.homMk j hj : D' ⟶ W')).left ≫ (ModObj.smul (M := T) (X := W')).left)
    (hq : (snd T D').left ≫ j = (T ◁ (Over.homMk j hj : D' ⟶ W')).left ≫ (snd T W').left)
    (jl : @CoherentLinearizationGeneral S T inferInstance D'.left D'.hom instD
      ((InvertibleSheaf.pullback j).obj L).obj)
    (hjl :
      let aD := (ModObj.smul (M := T) (X := D')).left
      let qD := (snd T D').left
      let aW := (ModObj.smul (M := T) (X := W')).left
      let qW := (snd T W').left
      let tj := (T ◁ (Over.homMk j hj : D' ⟶ W')).left
      (@CoherentLinearizationGeneral.pullbackIso S T inferInstance D'.left D'.hom instD _ jl).hom =
        (pullbackComp aD j).hom.app L.obj ≫
        (pullbackCongr ha).hom.app L.obj ≫ (pullbackComp tj aW).inv.app L.obj ≫
        (pback tj).map (@CoherentLinearizationGeneral.pullbackIso S T inferInstance W'.left W'.hom instW _ lin).hom ≫ (pullbackComp tj qW).hom.app L.obj ≫
        (pullbackCongr hq.symm).hom.app L.obj ≫ (pullbackComp qD j).inv.app L.obj)
    (O1 : InvertibleSheaf D'.left)
    (linO1 : @CoherentLinearizationGeneral S T inferInstance D'.left D'.hom instD O1.obj)
    (iso : ((InvertibleSheaf.pullback j).obj L).obj ≅ O1.obj)
    (hiso : (pback (ModObj.smul (M := T) (X := D')).left).map iso.hom ≫
        (@CoherentLinearizationGeneral.pullbackIso S T inferInstance D'.left D'.hom instD _ linO1).hom =
      (@CoherentLinearizationGeneral.pullbackIso S T inferInstance D'.left D'.hom instD _ jl).hom ≫
        (pback (snd T D').left).map iso.hom) :
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint W') :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W') :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W') := complexPoint_continuousSMul W'
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint D') :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D') :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint D') := complexPoint_continuousSMul D'
    ∃ (hj' : ∀ (t : ℂˣ) (y : ComplexPoint D'),
        Point.continuousMap (Over.homMk j hj : D' ⟶ W') (t • y) =
          t • Point.continuousMap (Over.homMk j hj : D' ⟶ W') y)
      (analyticDiv : @AnalyticLineLinearization W'.left W'.hom instW L.dual dl)
      (analyticO1 : @AnalyticLineLinearization D'.left D'.hom instD O1 linO1),
      let coreDiv := topologicalLineBundleOnPoints W' L.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)
      let coreO1 := topologicalLineBundleOnPoints D' O1.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible O1.obj)
      let divClass := @equivariantFirstChernClass (ComplexPoint W') _ _ _ coreDiv.Fiber
        _ _ _ _ coreDiv.fiberBundle coreDiv.vectorBundle
        analyticDiv.lift analyticDiv.lift_one analyticDiv.lift_mul analyticDiv.lift_continuous
      let pHat := @equivariantFirstChernClass (ComplexPoint D') _ _ _ coreO1.Fiber
        _ _ _ _ coreO1.fiberBundle coreO1.vectorBundle
        analyticO1.lift analyticO1.lift_one analyticO1.lift_mul analyticO1.lift_continuous
      pHat = -(ConcreteCategory.hom
        (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (Over.homMk j hj : D' ⟶ W')) hj' 2) divClass) := by
  obtain ⟨D'l, ⟨⟨⟩⟩, pD⟩ := D'
  obtain ⟨W'l, ⟨⟨⟩⟩, pW⟩ := W'
  letI : ModObj T (Over.mk pD : Over S) := instD
  letI : ModObj T (Over.mk pW : Over S) := instW
  let _ : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pW : Over S)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint (Over.mk pW : Over S)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ := complexPoint_continuousSMul (Over.mk pW : Over S)
  let _ : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pD : Over S)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint (Over.mk pD : Over S)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ := complexPoint_continuousSMul (Over.mk pD : Over S)
  have hjF : (T ◁ (Over.homMk j hj : (Over.mk pD : Over S) ⟶ (Over.mk pW : Over S))).left ≫
      (fst T (Over.mk pW : Over S)).left = (fst T (Over.mk pD : Over S)).left :=
    by rw [← Over.comp_left, CartesianMonoidalCategory.whiskerLeft_fst]
  have hjp : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk pD : Over S)),
      Point.continuousMap (Over.homMk j hj : (Over.mk pD : Over S) ⟶ (Over.mk pW : Over S)) (t • y) =
        t • Point.continuousMap (Over.homMk j hj : (Over.mk pD : Over S) ⟶ (Over.mk pW : Over S)) y := by
    intro t y
    change (t • y) ≫ (Over.homMk j hj : (Over.mk pD : Over S) ⟶ (Over.mk pW : Over S)) =
      CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t)
        (y ≫ (Over.homMk j hj : (Over.mk pD : Over S) ⟶ (Over.mk pW : Over S))) ≫
        ModObj.smul (M := T) (X := (Over.mk pW : Over S))
    exact IsModHom.map_smul _ _ _
  obtain ⟨aD, aM, hdual'⟩ := hyperplaneAnalyticPullbackDual pD pW L lin dl hdual j hj _
    ha hq.symm hjF jl hjl hjp
  obtain ⟨aA⟩ := analyticLineLinearization_nonempty pD inferInstance O1 linO1
  have hclass := analyticLinearization_iso_chern pD ((InvertibleSheaf.pullback j).obj L)
    O1 jl linO1 iso hiso aM aA
  exact ⟨hjp, aD, aA, hclass.symm.trans hdual'⟩

/-- The dual-tautological linearization clause in the dual-comparison form implies the same
clause written with the internal-Hom base-change comparison. -/
theorem ehypDualTautTransfer {U V : Scheme} (aD qD : V ⟶ U) (A : InvertibleSheaf U)
    {Bo : U.Modules} (dB : Bo ⟶ SheafOfModules.dual A.obj)
    (linA : (pback aD).obj A.obj ≅ (pback qD).obj A.obj)
    (linB : (pback aD).obj Bo ≅ (pback qD).obj Bo)
    (h : ((pback aD).map dB ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj aD
              ((InvertibleSheaf.toFiniteLocallyFree U).obj A).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree V).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso aD ((InvertibleSheaf.toFiniteLocallyFree U).obj A)) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj aD
                ((InvertibleSheaf.toFiniteLocallyFree U).obj A)))).hom) ≫
        (MonoidalClosed.pre linA.inv).app (𝟙_ V.Modules) =
      linB.hom ≫ (pback qD).map dB ≫
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj qD
            ((InvertibleSheaf.toFiniteLocallyFree U).obj A).dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree V).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso qD ((InvertibleSheaf.toFiniteLocallyFree U).obj A)) ≪≫
          eqToIso (congrArg SheafOfModules.dual
            (FiniteLocallyFreeSheaf.pullback_obj_obj qD
              ((InvertibleSheaf.toFiniteLocallyFree U).obj A)))).hom) :
    ((pback aD).map dB ≫ ((pback aD).ihomComparison A.obj).app (𝟙_ U.Modules) ≫
        (ihom ((pback aD).obj A.obj)).map (pullbackObjUnitIso aD).hom) ≫
        (MonoidalClosed.pre linA.inv).app (𝟙_ V.Modules) =
      linB.hom ≫ ((pback qD).map dB ≫ ((pback qD).ihomComparison A.obj).app (𝟙_ U.Modules) ≫
        (ihom ((pback qD).obj A.obj)).map (pullbackObjUnitIso qD).hom) := by
  rw [dualCompare_hom_eq, dualCompare_hom_eq] at h
  exact h

/-- The blowup of `X × P¹` along `Z × {0}` is locally Noetherian. -/
theorem ehypBlowupLocallyNoetherian (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    (Z : X.left.IdealSheafData) :
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let Y : Over S := X ⊗ P
    let Zover : Over S := Over.mk (Z.subschemeι ≫ X.hom)
    let zero := scalingActionEndpoint (B := S) (0 : Fin 2)
    let i : Zover ⊗ 𝟙_ (Over S) ⟶ Y := Over.homMk Z.subschemeι rfl ⊗ₘ zero
    IsLocallyNoetherian i.left.ker.blowUp := by
  intro P Y Zover zero i
  let _ : IsProjective X.hom := hX.2
  have : IsProjective P.hom := by
    refine ⟨⟨{ ambientDimension := 1
               immersion := 𝟙 P.left
               immersion_toBase := by simp; rfl }⟩⟩
  have : IsProper P.hom := IsProjective.isProper
  have hY : LocallyOfFiniteType Y.hom := by
    change LocallyOfFiniteType (pullback.fst X.hom P.hom ≫ X.hom)
    infer_instance
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  exact Scheme.IdealSheafData.blowUp.isLocallyNoetherian _

end HodgeAtoms
