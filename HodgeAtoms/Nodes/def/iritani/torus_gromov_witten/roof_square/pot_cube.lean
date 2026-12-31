module

public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.strong_slice
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.target_cube.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.forget_base.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.target
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.cube
import HodgeAtoms.Nodes.Concepts.two_cartesian_square_cancellation
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.iso.api
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SpecC" => Spec (CommRingCat.of ℂ)

/-- A compatible cube of universal targets over Cartesian base squares
identifies the relative obstruction theories. -/
theorem stableMapRelativePOTData_of_cube {B B' : Scheme.{0}}
    (Y : Over B) (Y' : Over B') (b : B' ⟶ B) (u : Y'.left ⟶ Y.left)
    (sq : IsPullback u Y'.hom Y.hom b) (n : ℕ)
    [Smooth Y.hom] [Smooth Y'.hom] (curveDim curveDim' : ℤ)
        {X X' : StackOver SpecC} (hX' : IsSeparatedDMFiniteType X')
        (bm : StackInGroupoids.Hom X.X (schemeStack B))
        (bm' : StackInGroupoids.Hom X'.X (schemeStack B'))
    (Φ₁ : X.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀₁ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (Φ₂ : X'.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y'.hom n))
    (p₀₂ : stableMapSlicePseudofunctor Y'.hom n ⟶ prestableCurveStack n B')
    (mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B' ≅ forgetfulMorphism Y'.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    (hBG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid ((prestableCurveStack n B').obj ⟨V⟩))
    (hBS' : (prestableCurveStack n B').IsStack (Scheme.fppfTopology.over B'))
    (hCG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B').obj ⟨V⟩))
    (hCS' : ((universalPrestableCurve.{0} n).over B').IsStack (Scheme.fppfTopology.over B'))
    (τ : StackInGroupoids.Hom X'.X X.X)
    (t : (τ ≫ bm : X'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅ bm' ≫ schemeStackMap b)
    (hjFlat : IsRepresentableWith (HoldsViaSome @Flat) (schemeStackMap b))
    (sqT : IsTwoCartesianWithCell bm (schemeStackMap b) τ bm' t) :
  let moduli : StackOver B := ⟨X.X, bm⟩
  let moduli' : StackOver B' := ⟨X'.X, bm'⟩
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let pp₁ : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₁ (sliceExtensionMap p₀₁)
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
  let qq : StackInGroupoids.Hom CC.X BB.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  let BB' := StackOver.ofSlice (prestableCurveStack n B') hBG' hBS'
  let pp₂ : StackInGroupoids.Hom moduli'.X BB'.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₂ (sliceExtensionMap p₀₂)
  let CC' := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B') hCG' hCS'
  let qq' : StackInGroupoids.Hom CC'.X BB'.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B')
  ∀ (D₁ : StableMapRelativePOTData (U := twoFibreProductStack pp₁ qq) Y.hom curveDim
        moduli pp₁ qq (TauCeti.Stack.twoFiberProduct.fst pp₁ qq)
        (TauCeti.Stack.twoFiberProduct.snd pp₁ qq) (twoFibreProductComm pp₁ qq)
        (fun _ F => IsMixedStableMapTargetMap Y n Φ₁ p₀₁ mp₁ F))
     (D₂ : StableMapRelativePOTData (U := twoFibreProductStack pp₂ qq') Y'.hom curveDim'
        moduli' pp₂ qq' (TauCeti.Stack.twoFiberProduct.fst pp₂ qq')
        (TauCeti.Stack.twoFiberProduct.snd pp₂ qq') (twoFibreProductComm pp₂ qq')
        (fun _ F => IsMixedStableMapTargetMap Y' n Φ₂ p₀₂ mp₂ F)),
    D₁.b = BB.toBase → D₂.b = BB'.toBase →
    ∀ (g : StackInGroupoids.Hom BB'.X BB.X) (c : StackInGroupoids.Hom CC'.X CC.X)
      (w : (g ≫ BB.toBase : BB'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
        BB'.toBase ≫ schemeStackMap b)
      (v : (c ≫ CC.toBase : CC'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
        CC'.toBase ≫ schemeStackMap b)
      (_hw : IsTwoCartesianWithCell BB.toBase (schemeStackMap b) g BB'.toBase w)
      (_hv : IsTwoCartesianWithCell CC.toBase (schemeStackMap b) c CC'.toBase v)
      (E : (τ ≫ pp₁ : X'.X.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor) ≅ pp₂ ≫ g)
      (d : (c ≫ qq : CC'.X.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor) ≅ qq' ≫ g),
      Nonempty ((twoFiberProductCubeMap pp₁ qq pp₂ qq' τ c g E d ≫ D₁.F :
        (twoFibreProductStack pp₂ qq').toSchPseudofunctor ⟶ (schemeStack Y.left).toSchPseudofunctor) ≅
        D₂.F ≫ schemeStackMap u) →
    ∃ (i : StackInGroupoids.Hom BB'.X BB.X)
      (_ : IsRepresentableWith (HoldsViaSome @Flat) i)
      (_ : (i ≫ BB.toBase : BB'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
        BB'.toBase ≫ schemeStackMap b)
      (e : (τ ≫ pp₁ : X'.X.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor) ≅ pp₂ ≫ i),
      IsTwoCartesianWithCell pp₁ i τ pp₂ e ∧
      D₁.pot.IsBaseChangeCompatible D₂.pot τ i e := by
  intro moduli moduli' BB pp₁ CC qq BB' pp₂ CC' qq' D₁ D₂ hb₁ hb₂ g c w v hw hv E d hd
  let C := universalPrestableCurve.{0} n
  have gg := isTwoCartesian_of_withCell hw
  have cc := isTwoCartesian_of_withCell hv
  have fg := isRepresentableWith_fst_of_isTwoCartesian gg hjFlat
  have fc := isRepresentableWith_fst_of_isTwoCartesian cc hjFlat
  have hp₁ : pp₁.vcomp BB.toBase = bm := by
    rw [← hb₁]
    exact HodgeAtoms.hom_schemeStack_eq_of_iso D₁.valid.2.2.1.some
  have hp₂ : pp₂.vcomp BB'.toBase = bm' := by
    rw [← hb₂]
    exact HodgeAtoms.hom_schemeStack_eq_of_iso D₂.valid.2.2.1.some
  have hq₁ : qq.vcomp BB.toBase = CC.toBase := by
    refine strongTrans_eq_of_pt (P := yoneda.obj B) ?_
    exact fun T x => sliceExtensionMap_app_g (C.projectionOver B) T x
  have hq₂ : qq'.vcomp BB'.toBase = CC'.toBase := by
    refine strongTrans_eq_of_pt (P := yoneda.obj B') ?_
    exact fun T x => sliceExtensionMap_app_g (C.projectionOver B') T x
  obtain ⟨sp, hsp⟩ := HodgeAtoms.exists_squareAt_of_outer
    (A := X'.X) (B := BB'.X) (X := X.X) (Y := BB.X) (D := schemeStack B')
    τ pp₂ pp₁ g BB'.toBase BB.toBase (schemeStackMap b) gg bm' hp₂ bm hp₁
    (isTwoCartesian_of_withCell sqT) E
  obtain ⟨sc, hsc⟩ := HodgeAtoms.exists_squareAt_of_outer
    (A := CC'.X) (B := BB'.X) (X := CC.X) (Y := BB.X) (D := schemeStack B')
    c qq' qq g BB'.toBase BB.toBase (schemeStackMap b) gg CC'.toBase hq₂ CC.toBase hq₁ cc d
  refine ⟨g, fg, w, E, IsTwoCartesianWithCell.of_square sp.square sp.apex_eq sp.fst_heq sp.snd_heq
    (sp.comm_heq.symm.trans (heq_of_eq ((cartesianSquareCell_eq_comm sp).symm.trans hsp))), ?_⟩
  obtain ⟨su, eρ, sr, hr, hpt⟩ :=
    twoCartesianSquareAt_cubeBaseChange pp₁ qq pp₂ qq' τ c g E d sp hsp sc hsc
  obtain ⟨hU, hdiag, hs, hf⟩ := twoFibreProductFst_nodal_inputs_of_slice Y' n hX' Φ₂ p₀₂
    mp₂ hBG' hBS' hCG' hCS'
  obtain ⟨sy, hy, hy₁, hy₂⟩ := schemePullbackIsTwoCartesian sq
  refine StableMapRelativePOTData.isBaseChangeCompatible_of_targetSquare Y Y' curveDim curveDim'
    moduli moduli' X'.toBase pp₁ qq _ _ _ pp₂ qq' _ _ _ D₁ D₂ τ
    (twoFiberProductCubeMap pp₁ qq pp₂ qq' τ c g E d) g c su E d eρ hpt
    hU (isSeparatedDMFiniteType_compactSpace hX') hdiag (isSeparatedDMFiniteType_hasQcqsDiagonal hX')
    hs hf (schemeStackMap u) (schemeStackMap b) hjFlat
    (TwoCartesianSquareAt.mk sy hy hy₁ hy₂) fg fc sp hsp sr hr ?_ hd.some
  have w₁ := D₁.valid.2.1.some
  have w₂ := D₂.valid.2.1.some
  rw [hb₁] at w₁
  rw [hb₂] at w₂
  have h₁ := HodgeAtoms.hom_schemeStack_eq_of_iso w₁
  have h₂ := HodgeAtoms.hom_schemeStack_eq_of_iso w₂
  apply eqToIso
  change c.vcomp D₁.h = D₂.h.vcomp (schemeStackMap b)
  have hw' : g.vcomp BB.toBase = BB'.toBase.vcomp (schemeStackMap b) :=
    HodgeAtoms.hom_schemeStack_eq_of_iso w
  have hd' : (c.vcomp qq).vcomp BB.toBase = (qq'.vcomp g).vcomp BB.toBase :=
    HodgeAtoms.hom_schemeStack_eq_of_iso (whiskerRightIso (B := SchPseudofunctor.{0}) d BB.toBase)
  rw [← h₁, ← h₂, ← strongTrans_vcomp_assoc, hd', strongTrans_vcomp_assoc, hw', strongTrans_vcomp_assoc]

end HodgeAtoms.Stack
