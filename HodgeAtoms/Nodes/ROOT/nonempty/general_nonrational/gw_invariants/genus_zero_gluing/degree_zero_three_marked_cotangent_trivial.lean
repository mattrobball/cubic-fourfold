module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.degree_zero_three_first_chern_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.degree_zero_single_power
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.cotangent_iso_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.product_section_cotangent_iso_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.lifted_scheme_stack_pullback_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.point_on_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.discrete_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_presentation_equiv
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PerfectnessAlongADenseSubsite

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Over the slice extension of the three-pointed degree-zero tautological curve, the unique
projective-line coordinate gives a strong transformation to the hom-lifted scheme stack of `ℙ¹_ℂ`
sending the three universal sections to `0, 1, ∞`. -/
theorem degreeZero_threePoint_sliceExtension_to_projectiveLine
    (Y : SmoothProjectiveComplexVariety)
    [(degreeStableMapProperty Y 3 0).IsClosedUnderMapObj] :
    let S : Scheme.{0} := Spec (.of ℂ)
    let M₀ := (degreeStableMapProperty Y 3 0).fullsubcategory
    let U₀ := tautologicalCurve Y 3 0
    let z : Fin 3 → (S ⟶ projectiveLine ℂ) :=
      ![projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 0,
        projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 1,
        projectiveLine.infinitySection ℂ]
    ∃ (g : ∀ (T : Over S) (_ : U₀.1.obj ⟨op T⟩), T.left ⟶ projectiveLine ℂ)
      (q_eU_snd : sliceExtension U₀.1 ⟶
        (schemeStack (projectiveLine ℂ)).toSchPseudofunctor.comp catULift.{1}),
      (∀ T x, g T x ≫ (projectiveLine ℂ ↘ S) = T.hom) ∧
      (∀ T (x y : U₀.1.obj ⟨op T⟩) (φ ψ : x ⟶ y),
        (U₀.2.app ⟨op T⟩).toFunctor.map φ = (U₀.2.app ⟨op T⟩).toFunctor.map ψ → φ = ψ) ∧
      (∀ T (x y : U₀.1.obj ⟨op T⟩), g T x = g T y →
        ∀ φ : (U₀.2.app ⟨op T⟩).toFunctor.obj x ⟶ (U₀.2.app ⟨op T⟩).toFunctor.obj y,
          ∃ ψ : x ⟶ y, (U₀.2.app ⟨op T⟩).toFunctor.map ψ = φ) ∧
      (∀ T (q : T.left ⟶ projectiveLine ℂ), q ≫ (projectiveLine ℂ ↘ S) = T.hom →
        ∀ ξ : (M₀.comp catULift.{1}).obj ⟨op T⟩,
          ∃ x : U₀.1.obj ⟨op T⟩, g T x = q ∧
            Nonempty ((U₀.2.app ⟨op T⟩).toFunctor.obj x ≅ ξ)) ∧
      (∀ (j : Fin 3) T (ξ : (M₀.comp catULift.{1}).obj ⟨op T⟩),
        g T (((universalSections Y 3 0 j).app ⟨op T⟩).toFunctor.obj ξ) = T.hom ≫ z j) ∧
      (∀ (T : Scheme.{0}) (h : T ⟶ S) (x : U₀.1.obj ⟨op (Over.mk h)⟩),
        (q_eU_snd.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk h x) =
          (⟨⟨g (Over.mk h) x⟩⟩ : ULift (Discrete (T ⟶ projectiveLine ℂ)))) := by
  intro S M₀ U₀ z
  obtain ⟨g, gBase, gHom, gMap, gInj, gFull, gEss, gMark⟩ :=
    exists_point_projectiveLine_of_tautologicalCurve Y
  let fib {T : Scheme.{0}} (a : (sliceExtension U₀.1).obj ⟨op T⟩) :
      U₀.1.obj ⟨op (Over.mk (SliceExtension.g a))⟩ :=
    (SliceExtension.base_eq a).symm ▸ a.1.fiber
  have exists_mk : ∀ {T : Scheme.{0}} (a : (sliceExtension U₀.1).obj ⟨op T⟩),
      ∃ (h : T ⟶ S) (x : U₀.1.obj ⟨op (Over.mk h)⟩), SliceExtension.mk h x = a :=
    fun a => ⟨SliceExtension.g a, fib a, SliceExtension.mk_eta a⟩
  let gAbs (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (a : (sliceExtension U₀.1).obj V) :
      (yoneda.obj (projectiveLine ℂ)).obj V.as :=
    g (Over.mk (SliceExtension.g a)) (fib a)
  have hgAbs_mk : ∀ (T : Scheme.{0}) (h : T ⟶ S) (x : U₀.1.obj ⟨op (Over.mk h)⟩),
      gAbs ⟨op T⟩ (SliceExtension.mk h x) = g (Over.mk h) x :=
    fun _ _ _ => rfl
  have hgAbs_map : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (a b : (sliceExtension U₀.1).obj V), (a ⟶ b) → gAbs V a = gAbs V b := by
    rintro ⟨⟨T⟩⟩ a b φ
    obtain ⟨ha, xa, rfl⟩ := exists_mk a
    obtain ⟨hb, xb, rfl⟩ := exists_mk b
    have hEq : ha = hb := SliceExtension.g_eq_of_hom φ
    subst hEq
    have φ' : (inclFibre (F := U₀.1) T ha).obj xa ⟶ (inclFibre (F := U₀.1) T ha).obj xb := φ
    obtain ⟨ψ, -⟩ := (inclFibre (F := U₀.1) T ha).map_surjective φ'
    exact gHom (Over.mk ha) xa xb ψ
  have hgAbs_nat : ∀ {V W : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : V ⟶ W)
      (a : (sliceExtension U₀.1).obj V),
      gAbs W (((sliceExtension U₀.1).map f).toFunctor.obj a) =
        (yoneda.obj (projectiveLine ℂ)).map f.as (gAbs V a) := by
    rintro ⟨⟨T⟩⟩ ⟨⟨T'⟩⟩ ⟨⟨u⟩⟩ a
    obtain ⟨h, x, rfl⟩ := exists_mk a
    let fOver : Over.mk (u ≫ h) ⟶ Over.mk h := Over.homMk u rfl
    have hpull : (((sliceExtension U₀.1).map (⟨⟨u⟩⟩ : LocallyDiscrete.mk (op T) ⟶
        LocallyDiscrete.mk (op T'))).toFunctor.obj (SliceExtension.mk h x)) =
        SliceExtension.mk (u ≫ h) ((U₀.1.map fOver.op.toLoc).toFunctor.obj x) :=
      (pullObj_mk fOver x).symm
    rw [hpull, hgAbs_mk, hgAbs_mk]
    exact gMap fOver x
  obtain ⟨q_eU_snd, hq_eU_snd⟩ := exists_strongTrans_liftedPresheaf
    (M := sliceExtension U₀.1) (P := yoneda.obj (projectiveLine ℂ)) gAbs hgAbs_map hgAbs_nat
  exact ⟨g, q_eU_snd, gBase, gInj, gFull, gEss, gMark, fun T h x =>
    (hq_eU_snd ⟨op T⟩ (SliceExtension.mk h x)).trans
      (congrArg (fun u => (⟨⟨u⟩⟩ : ULift (Discrete (T ⟶ projectiveLine ℂ)))) (hgAbs_mk T h x))⟩

/-- Abstract pairing lemma: given a slice stack `M = StackOver.ofSlice M₀`, a curve pseudofunctor
`pr : U₀ ⟶ M₀.comp catULift` with a presentation `(pU, pπ, peU)` over `M`, and a scheme-valued
coordinate map `q_eU_snd : sliceExtension U₀ ⟶ (schemeStack P).comp catULift` that identifies the
fibres of `pr` with points of `P`, the paired map `q_eU` into the hom-lifted 2-fibre product
`M ×_S P` is a fibrewise equivalence compatible with the projections and second component. -/
theorem sliceExtension_product_eU
    {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hMG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (M₀.obj ⟨U⟩))
    (hMS : M₀.IsStack (Scheme.fppfTopology.over S))
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (pr : U₀ ⟶ M₀.comp catULift.{1})
    {P : Scheme.{0}} (projP : P ⟶ S)
    {pU : StackInGroupoids.{0}}
    (pπ : pU.toSchPseudofunctor ⟶ (StackOver.ofSlice M₀ hMG hMS).X.toSchPseudofunctor)
    {iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀)}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    {jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1})}
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    {iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀)}
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U₀ iU)
    (peU : sliceExtension U₀ ⟶ pU.toSchPseudofunctor.comp catULift.{1})
    (hPp : (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft peU) ≫
      (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} pπ) ≅ pr ≫ jM)
    (g : ∀ (T : Over S) (_ : U₀.obj ⟨op T⟩), T.left ⟶ P)
    (q_eU_snd : sliceExtension U₀ ⟶ (schemeStack P).toSchPseudofunctor.comp catULift.{1})
    (gBase : ∀ T x, g T x ≫ projP = T.hom)
    (gInj : ∀ T (x y : U₀.obj ⟨op T⟩) (φ ψ : x ⟶ y),
      (pr.app ⟨op T⟩).toFunctor.map φ = (pr.app ⟨op T⟩).toFunctor.map ψ → φ = ψ)
    (gFull : ∀ T (x y : U₀.obj ⟨op T⟩), g T x = g T y →
      ∀ φ : (pr.app ⟨op T⟩).toFunctor.obj x ⟶ (pr.app ⟨op T⟩).toFunctor.obj y,
        ∃ ψ : x ⟶ y, (pr.app ⟨op T⟩).toFunctor.map ψ = φ)
    (gEss : ∀ T (q : T.left ⟶ P), q ≫ projP = T.hom →
      ∀ ξ : (M₀.comp catULift.{1}).obj ⟨op T⟩,
        ∃ x : U₀.obj ⟨op T⟩, g T x = q ∧ Nonempty ((pr.app ⟨op T⟩).toFunctor.obj x ≅ ξ))
    (hq_eU_snd_mk : ∀ (T : Scheme.{0}) (h : T ⟶ S) (x : U₀.obj ⟨op (Over.mk h)⟩),
      (q_eU_snd.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk h x) =
        (⟨⟨g (Over.mk h) x⟩⟩ : ULift (Discrete (T ⟶ P)))) :
    let M := StackOver.ofSlice M₀ hMG hMS
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let pS := HodgeAtoms.schemeStackMap projP
    let qU := twoFibreProductStack M.toBase pS
    let qπ := TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.toBase pS
    ∃ q_eU : sliceExtension U₀ ⟶ qU.toSchPseudofunctor.comp catULift.{1},
      (∀ T : Scheme.{0}, (q_eU.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty ((iU ≫ abs.whiskerLeft q_eU) ≫ abs.whiskerLeft (liftStrongTrans.{1} qπ) ≅
        pr ≫ jM) ∧
      (∀ (O : Over S) (x : U₀.obj ⟨op O⟩),
        ((q_eU.app ⟨op O.left⟩).toFunctor.obj ((iU.app ⟨op O⟩).toFunctor.obj x)).snd =
          (⟨⟨g O x⟩⟩ : ULift (Discrete (O.left ⟶ P)))) := by
  intro M abs pS qU qπ
  let q_eU_fst : sliceExtension U₀ ⟶ M.X.toSchPseudofunctor.comp catULift.{1} :=
    peU ≫ liftStrongTrans.{1} pπ
  have hiU_eq := hiU.choose
  have hiM_eq := hiM.choose
  let natFst (O : Over S) :
      inclFibre (F := U₀) O.left O.hom ⋙ (q_eU_fst.app ⟨op O.left⟩).toFunctor ≅
        (pr.app ⟨op O⟩).toFunctor ⋙
          (catULift.{1}.map (inclFibre (F := M₀) O.left O.hom).toCatHom).toFunctor :=
    let hPpO : ((iU.app ⟨op O⟩).toFunctor ⋙ (q_eU_fst.app ⟨op O.left⟩).toFunctor) ≅
        ((pr.app ⟨op O⟩).toFunctor ⋙ (jM.app ⟨op O⟩).toFunctor) :=
      Cat.Hom.toNatIso
        { hom := hPp.hom.as.app ⟨op O⟩
          inv := hPp.inv.as.app ⟨op O⟩
          hom_inv_id := congrArg (fun m => m.as.app ⟨op O⟩) hPp.hom_inv_id
          inv_hom_id := congrArg (fun m => m.as.app ⟨op O⟩) hPp.inv_hom_id }
    Functor.isoWhiskerRight (eqToIso (hiU_eq O).symm) _ ≪≫
      hPpO ≪≫
      Functor.isoWhiskerLeft (pr.app ⟨op O⟩).toFunctor (Cat.Hom.toNatIso (eM ⟨op O⟩)) ≪≫
      Functor.isoWhiskerLeft (pr.app ⟨op O⟩).toFunctor
        (eqToIso (congrArg (fun F : M₀.obj ⟨op O⟩ ⥤ M.X.toSchPseudofunctor.obj ⟨op O.left⟩ =>
          (catULift.{1}.map F.toCatHom).toFunctor) (hiM_eq O)))
  have exists_mk : ∀ {T : Scheme.{0}} (a : (sliceExtension U₀).obj ⟨op T⟩),
      ∃ (h : T ⟶ S) (x : U₀.obj ⟨op (Over.mk h)⟩), SliceExtension.mk h x = a :=
    fun a => ⟨SliceExtension.g a, (SliceExtension.base_eq a).symm ▸ a.1.fiber, SliceExtension.mk_eta a⟩
  have hBaseAgree : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (a : (sliceExtension U₀).obj V),
      ((M.toBase.app V).toFunctor.obj ((q_eU_fst.app V).toFunctor.obj a)).down.as =
        ((pS.app V).toFunctor.obj ((q_eU_snd.app V).toFunctor.obj a)).down.as := by
    rintro ⟨⟨T⟩⟩ a
    obtain ⟨h, x, rfl⟩ := exists_mk a
    have hL : ((M.toBase.app ⟨op T⟩).toFunctor.obj
        ((q_eU_fst.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk h x))).down.as = h :=
      SliceExtension.g_eq_of_hom ((natFst (Over.mk h)).hom.app x).down
    have hR : ((pS.app ⟨op T⟩).toFunctor.obj
        ((q_eU_snd.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk h x))).down.as = h := by
      rw [hq_eU_snd_mk]
      change g (Over.mk h) x ≫ projP = h
      exact gBase (Over.mk h) x
    exact hL.trans hR.symm
  obtain ⟨q_eU, hq_obj, hq_map, ⟨hq_fst⟩, -⟩ :=
    exists_liftedSchemeStackPullbackPair q_eU_fst q_eU_snd hBaseAgree
  have hq_equiv : ∀ T : Scheme.{0}, (q_eU.app ⟨op T⟩).toFunctor.IsEquivalence := by
    intro T
    have hFaith : (q_eU.app ⟨op T⟩).toFunctor.Faithful := ⟨fun {a b} φ ψ hEq => by
      have hfstEq : ((q_eU_fst.app ⟨op T⟩).toFunctor.map φ).down =
          ((q_eU_fst.app ⟨op T⟩).toFunctor.map ψ).down := by
        have h1 : HEq ((q_eU.app ⟨op T⟩).toFunctor.map φ).down.fst
            ((q_eU.app ⟨op T⟩).toFunctor.map ψ).down.fst := by rw [hEq]
        exact eq_of_heq ((hq_map ⟨op T⟩ φ).1.symm.trans (h1.trans (hq_map ⟨op T⟩ ψ).1))
      obtain ⟨ha, xa, rfl⟩ := exists_mk a
      obtain ⟨hb, xb, rfl⟩ := exists_mk b
      have hgEq : ha = hb := SliceExtension.g_eq_of_hom φ
      subst hgEq
      obtain ⟨φ₀, hφ₀⟩ := (inclFibre (F := U₀) T ha).map_surjective φ
      obtain ⟨ψ₀, hψ₀⟩ := (inclFibre (F := U₀) T ha).map_surjective ψ
      have hnatφ := (natFst (Over.mk ha)).hom.naturality φ₀
      have hnatψ := (natFst (Over.mk ha)).hom.naturality ψ₀
      have hfst' : (q_eU_fst.app ⟨op T⟩).toFunctor.map ((inclFibre (F := U₀) T ha).map φ₀) =
          (q_eU_fst.app ⟨op T⟩).toFunctor.map ((inclFibre (F := U₀) T ha).map ψ₀) := by
        rw [hφ₀, hψ₀]
        exact ULift.ext hfstEq
      have hTargetEq : (catULift.{1}.map (inclFibre (F := M₀) T ha).toCatHom).toFunctor.map
            ((pr.app ⟨op (Over.mk ha)⟩).toFunctor.map φ₀) =
          (catULift.{1}.map (inclFibre (F := M₀) T ha).toCatHom).toFunctor.map
            ((pr.app ⟨op (Over.mk ha)⟩).toFunctor.map ψ₀) :=
        (cancel_epi ((natFst (Over.mk ha)).hom.app xa)).mp
          (hnatφ.symm.trans ((congrArg (· ≫ (natFst (Over.mk ha)).hom.app xb) hfst').trans hnatψ))
      have hU2Eq : ((pr.app ⟨op (Over.mk ha)⟩).toFunctor.map φ₀).down =
          ((pr.app ⟨op (Over.mk ha)⟩).toFunctor.map ψ₀).down :=
        (inclFibre (F := M₀) T ha).map_injective (congrArg ULift.down hTargetEq)
      have hφψ₀ : φ₀ = ψ₀ := gInj (Over.mk ha) xa xb φ₀ ψ₀ (ULift.ext hU2Eq)
      rw [← hφ₀, ← hψ₀, hφψ₀]⟩
    have hFull : (q_eU.app ⟨op T⟩).toFunctor.Full := ⟨fun {a b} F => by
      obtain ⟨ha, xa, rfl⟩ := exists_mk a
      obtain ⟨hb, xb, rfl⟩ := exists_mk b
      have hBaseA : SliceExtension.g ((q_eU_fst.app ⟨op T⟩).toFunctor.obj
          (SliceExtension.mk ha xa)) = ha :=
        SliceExtension.g_eq_of_hom ((natFst (Over.mk ha)).hom.app xa).down
      have hBaseB : SliceExtension.g ((q_eU_fst.app ⟨op T⟩).toFunctor.obj
          (SliceExtension.mk hb xb)) = hb :=
        SliceExtension.g_eq_of_hom ((natFst (Over.mk hb)).hom.app xb).down
      let aFst : (totalProj M₀).Fiber T :=
        (q_eU_fst.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk ha xa)
      let bFst : (totalProj M₀).Fiber T :=
        (q_eU_fst.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk hb xb)
      let hFstHom : aFst ⟶ bFst :=
        eqToHom (hq_obj ⟨op T⟩ (SliceExtension.mk ha xa)).1.symm ≫
          F.down.fst ≫
          eqToHom (hq_obj ⟨op T⟩ (SliceExtension.mk hb xb)).1
      have hgEq : ha = hb :=
        hBaseA.symm.trans ((SliceExtension.g_eq_of_hom hFstHom).trans hBaseB)
      subst hgEq
      let aSnd : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ :=
        (q_eU_snd.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk ha xa)
      let bSnd : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ :=
        (q_eU_snd.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk ha xb)
      have hSndHom : aSnd ⟶ bSnd :=
        eqToHom (hq_obj ⟨op T⟩ (SliceExtension.mk ha xa)).2.symm ≫
          F.down.snd ≫ eqToHom (hq_obj ⟨op T⟩ (SliceExtension.mk ha xb)).2
      have hgeq : g (Over.mk ha) xa = g (Over.mk ha) xb :=
        (congrArg (fun u : ULift (Discrete (T ⟶ P)) => u.down.as) (hq_eU_snd_mk T ha xa)).symm.trans
          ((Discrete.eq_of_hom hSndHom).trans
            (congrArg (fun u : ULift (Discrete (T ⟶ P)) => u.down.as) (hq_eU_snd_mk T ha xb)))
      let mM : (inclFibre (F := M₀) T ha).obj ((pr.app ⟨op (Over.mk ha)⟩).toFunctor.obj xa) ⟶
          (inclFibre (F := M₀) T ha).obj ((pr.app ⟨op (Over.mk ha)⟩).toFunctor.obj xb) :=
        (((natFst (Over.mk ha)).inv.app xa).down ≫ hFstHom ≫ ((natFst (Over.mk ha)).hom.app xb).down)
      obtain ⟨u, hu⟩ := (inclFibre (F := M₀) T ha).map_surjective mM
      obtain ⟨ψ₀, hψ₀⟩ := gFull (Over.mk ha) xa xb hgeq (ULift.up u)
      refine ⟨(inclFibre (F := U₀) T ha).map ψ₀, ?_⟩
      apply ULift.ext
      apply CategoricalPullback.hom_ext
      · have hnat := (natFst (Over.mk ha)).hom.naturality ψ₀
        have hFstMap : ((q_eU_fst.app ⟨op T⟩).toFunctor.map
            ((inclFibre (F := U₀) T ha).map ψ₀)).down = hFstHom := by
          let eA := (natFst (Over.mk ha)).hom.app xa
          let eAi := (natFst (Over.mk ha)).inv.app xa
          let eB := (natFst (Over.mk ha)).hom.app xb
          let eBi := (natFst (Over.mk ha)).inv.app xb
          have h1 : (q_eU_fst.app ⟨op T⟩).toFunctor.map ((inclFibre (F := U₀) T ha).map ψ₀) =
              eA ≫
                (catULift.{1}.map (inclFibre (F := M₀) T ha).toCatHom).toFunctor.map
                  ((pr.app ⟨op (Over.mk ha)⟩).toFunctor.map ψ₀) ≫ eBi :=
            ((Category.comp_id _).symm.trans
              (congrArg (_ ≫ ·) ((natFst (Over.mk ha)).hom_inv_id_app xb).symm)).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ eBi) hnat).trans (Category.assoc _ _ _)))
          have h2 : ((catULift.{1}.map (inclFibre (F := M₀) T ha).toCatHom).toFunctor.map
              ((pr.app ⟨op (Over.mk ha)⟩).toFunctor.map ψ₀)).down = mM := by
            change (inclFibre (F := M₀) T ha).map ((pr.app ⟨op (Over.mk ha)⟩).toFunctor.map ψ₀).down = mM
            rw [hψ₀]
            exact hu
          have h3 : ((q_eU_fst.app ⟨op T⟩).toFunctor.map
              ((inclFibre (F := U₀) T ha).map ψ₀)).down =
              eA.down ≫ mM ≫ eBi.down :=
            (congrArg ULift.down h1).trans
              (congrArg (fun k => eA.down ≫ k ≫ eBi.down) h2)
          have hhiA : eA.down ≫ eAi.down = 𝟙 _ :=
            congrArg ULift.down ((natFst (Over.mk ha)).hom_inv_id_app xa)
          have hhiB : eB.down ≫ eBi.down = 𝟙 _ :=
            congrArg ULift.down ((natFst (Over.mk ha)).hom_inv_id_app xb)
          have hstep1 : eA.down ≫ (eAi.down ≫ hFstHom ≫ eB.down) ≫ eBi.down =
              (eA.down ≫ eAi.down) ≫ (hFstHom ≫ (eB.down ≫ eBi.down)) :=
            (congrArg (eA.down ≫ ·) ((Category.assoc _ _ _).trans
              (congrArg (eAi.down ≫ ·) (Category.assoc _ _ _)))).trans
              (Category.assoc _ _ _).symm
          have hstep2 : (eA.down ≫ eAi.down) ≫ (hFstHom ≫ (eB.down ≫ eBi.down)) = hFstHom :=
            (congrArg (· ≫ _) hhiA).trans ((Category.id_comp _).trans
              ((congrArg (hFstHom ≫ ·) hhiB).trans (Category.comp_id _)))
          exact h3.trans (hstep1.trans hstep2)
        have hFstHEq : HEq ((q_eU.app ⟨op T⟩).toFunctor.map
            ((inclFibre (F := U₀) T ha).map ψ₀)).down.fst hFstHom :=
          (hq_map ⟨op T⟩ ((inclFibre (F := U₀) T ha).map ψ₀)).1.trans (heq_of_eq hFstMap)
        have heq_conj : ∀ {X₁ X₂ Y₁ Y₂ : (totalProj M₀).Fiber T}
            (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : X₁ ⟶ Y₁),
            HEq (eqToHom hX.symm ≫ f ≫ eqToHom hY) f := by
          rintro X₁ _ Y₁ _ rfl rfl f
          exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))
        have hFstHomHEq : HEq hFstHom F.down.fst :=
          heq_conj (hq_obj ⟨op T⟩ (SliceExtension.mk ha xa)).1
            (hq_obj ⟨op T⟩ (SliceExtension.mk ha xb)).1 F.down.fst
        exact eq_of_heq (hFstHEq.trans hFstHomHEq)
      · exact Discrete.hom_eq⟩
    have hEss : (q_eU.app ⟨op T⟩).toFunctor.EssSurj := ⟨fun Z => by
      let h : T ⟶ S := SliceExtension.g Z.fst
      let ξ : M₀.obj ⟨op (Over.mk h)⟩ := (SliceExtension.base_eq Z.fst).symm ▸ Z.fst.1.fiber
      have hZfst : SliceExtension.mk h ξ = Z.fst := SliceExtension.mk_eta Z.fst
      let qPt : T ⟶ P := Z.snd.down.as
      have hqPt : qPt ≫ projP = h := Discrete.eq_of_hom Z.iso.inv
      obtain ⟨x, hx, ⟨eξ⟩⟩ := gEss (Over.mk h) qPt hqPt ξ
      let a : (sliceExtension U₀).obj ⟨op T⟩ := SliceExtension.mk h x
      refine ⟨a, ⟨?_⟩⟩
      let e1 : ((q_eU.app ⟨op T⟩).toFunctor.obj a).fst ≅ Z.fst :=
        eqToIso (hq_obj ⟨op T⟩ a).1 ≪≫
          ULiftHom.down.mapIso ((natFst (Over.mk h)).app x) ≪≫
          (inclFibre (F := M₀) T h).mapIso (ULiftHom.down.mapIso eξ) ≪≫
          eqToIso hZfst
      let e2 : ((q_eU.app ⟨op T⟩).toFunctor.obj a).snd ≅ Z.snd :=
        eqToIso ((hq_obj ⟨op T⟩ a).2.trans ((hq_eU_snd_mk T h x).trans
          (ULift.ext (Discrete.ext hx))))
      let eC := CategoricalPullback.mkIso e1 e2 Discrete.hom_eq
      exact ⟨ULift.up eC.hom, ULift.up eC.inv, ULift.ext eC.hom_inv_id, ULift.ext eC.inv_hom_id⟩⟩
    exact { }
  let whiskerAbs {F G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}} {η θ : F ⟶ G} (e : η ≅ θ) :
      abs.whiskerLeft η ≅ abs.whiskerLeft θ :=
    { hom := abs.whiskerLeft₂ e.hom
      inv := abs.whiskerLeft₂ e.inv
      hom_inv_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, e.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
      inv_hom_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, e.inv_hom_id, Pseudofunctor.whiskerLeft₂_id] }
  have hq_proj_comp :
      Nonempty ((iU ≫ abs.whiskerLeft q_eU) ≫ abs.whiskerLeft (liftStrongTrans.{1} qπ) ≅
        pr ≫ jM) := by
    have h1 : abs.whiskerLeft q_eU ≫ abs.whiskerLeft (liftStrongTrans.{1} qπ) ≅
        abs.whiskerLeft (q_eU ≫ liftStrongTrans.{1} qπ) := Iso.refl _
    have h2 : abs.whiskerLeft (q_eU ≫ liftStrongTrans.{1} qπ) ≅
        abs.whiskerLeft (peU ≫ liftStrongTrans.{1} pπ) := whiskerAbs hq_fst
    have h3 : abs.whiskerLeft (peU ≫ liftStrongTrans.{1} pπ) ≅
        abs.whiskerLeft peU ≫ abs.whiskerLeft (liftStrongTrans.{1} pπ) := Iso.refl _
    exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso iU (h1 ≪≫ h2 ≪≫ h3) ≪≫ (α_ _ _ _).symm ≪≫ hPp⟩
  have hq_obj_snd : ∀ (O : Over S) (x : U₀.obj ⟨op O⟩),
      ((q_eU.app ⟨op O.left⟩).toFunctor.obj ((iU.app ⟨op O⟩).toFunctor.obj x)).snd =
        (⟨⟨g O x⟩⟩ : ULift (Discrete (O.left ⟶ P))) := by
    intro O x
    have h1 := (hq_obj ⟨op O.left⟩ ((iU.app ⟨op O⟩).toFunctor.obj x)).2
    have hiU_obj : (iU.app ⟨op O⟩).toFunctor.obj x = SliceExtension.mk O.hom x := by
      rw [hiU_eq O]
      rfl
    rw [h1, hiU_obj, hq_eU_snd_mk]
    rfl
  exact ⟨q_eU, hq_equiv, hq_proj_comp, hq_obj_snd⟩

/-- Abstract section-compatibility lemma for a product presentation `M ×_S P` of a slice curve
`pr : U₀ ⟶ M₀.comp catULift`: a constant section `qσ` induced by `zPt : S ⟶ P` matches a section
`us` of `pr` as soon as `q_eU` sends `us` to `O.hom ≫ zPt` in the second factor. -/
theorem sliceExtension_product_sec_comp
    {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hMG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (M₀.obj ⟨U⟩))
    (hMS : M₀.IsStack (Scheme.fppfTopology.over S))
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (pr : U₀ ⟶ M₀.comp catULift.{1})
    (us : M₀.comp catULift.{1} ⟶ U₀)
    (hus : us ≫ pr = 𝟙 (M₀.comp catULift.{1}))
    {P : Scheme.{0}} (projP : P ⟶ S) (zPt : S ⟶ P)
    {iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀)}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    {jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1})}
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    {iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀)}
    (q_eU : sliceExtension U₀ ⟶
      (twoFibreProductStack (StackOver.ofSlice M₀ hMG hMS).toBase
        (HodgeAtoms.schemeStackMap projP)).toSchPseudofunctor.comp catULift.{1})
    (qσ : StackInGroupoids.Hom (StackOver.ofSlice M₀ hMG hMS).X
      (twoFibreProductStack (StackOver.ofSlice M₀ hMG hMS).toBase
        (HodgeAtoms.schemeStackMap projP)))
    (hqσ_fst : qσ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0}
        (StackOver.ofSlice M₀ hMG hMS).toBase (HodgeAtoms.schemeStackMap projP)) =
      Pseudofunctor.StrongTrans.id (StackOver.ofSlice M₀ hMG hMS).X.toSchPseudofunctor)
    (hqσ_snd : qσ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (StackOver.ofSlice M₀ hMG hMS).toBase (HodgeAtoms.schemeStackMap projP)) =
      (StackOver.ofSlice M₀ hMG hMS).toBase.vcomp (HodgeAtoms.schemeStackMap zPt))
    (hq_proj_comp :
      let abs := (Over.forget S).op.toPseudofunctor
      let qπ := TauCeti.Stack.twoFiberProduct.fst.{1, 0}
        (StackOver.ofSlice M₀ hMG hMS).toBase (HodgeAtoms.schemeStackMap projP)
      Nonempty ((iU ≫ abs.whiskerLeft q_eU) ≫ abs.whiskerLeft (liftStrongTrans.{1} qπ) ≅
        pr ≫ jM))
    (hq_mark_snd : ∀ (O : Over S) (ξ : (M₀.comp catULift.{1}).obj ⟨op O⟩),
      ((q_eU.app ⟨op O.left⟩).toFunctor.obj
        ((iU.app ⟨op O⟩).toFunctor.obj ((us.app ⟨op O⟩).toFunctor.obj ξ))).snd =
        (⟨⟨O.hom ≫ zPt⟩⟩ : ULift (Discrete (O.left ⟶ P)))) :
    let abs := (Over.forget S).op.toPseudofunctor
    Nonempty (jM ≫ abs.whiskerLeft (liftStrongTrans.{1} qσ) ≅
      us ≫ (iU ≫ abs.whiskerLeft q_eU)) := by
  intro abs
  let M := StackOver.ofSlice M₀ hMG hMS
  let pS := HodgeAtoms.schemeStackMap projP
  let qU := twoFibreProductStack M.toBase pS
  let qπ := TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.toBase pS
  let qP := TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase pS
  let L₁ : M₀.comp catULift.{1} ⟶ abs.comp (qU.toSchPseudofunctor.comp catULift.{1}) :=
    jM ≫ abs.whiskerLeft (liftStrongTrans.{1} qσ)
  let L₂ : M₀.comp catULift.{1} ⟶ abs.comp (qU.toSchPseudofunctor.comp catULift.{1}) :=
    us ≫ (iU ≫ abs.whiskerLeft q_eU)
  let whiskerAbs {F G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}} {η θ : F ⟶ G} (e : η ≅ θ) :
      abs.whiskerLeft η ≅ abs.whiskerLeft θ :=
    { hom := abs.whiskerLeft₂ e.hom
      inv := abs.whiskerLeft₂ e.inv
      hom_inv_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, e.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
      inv_hom_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, e.inv_hom_id, Pseudofunctor.whiskerLeft₂_id] }
  obtain ⟨hvcomp⟩ := liftStrongTrans_vcomp_iso.{1} qσ qπ
  have hlid : Nonempty (liftStrongTrans.{1} (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) ≅
      𝟙 (M.X.toSchPseudofunctor.comp catULift.{1})) := by
    refine ⟨Pseudofunctor.StrongTrans.isoMk (fun V => Iso.refl _) (fun {V W} v => ?_)⟩
    apply Cat.Hom₂.ext
    ext x
    apply ULift.ext
    have hnat := liftStrongTrans_naturality_hom_down
      (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) v x
    let y := ((M.X.toSchPseudofunctor.comp catULift.{1}).map v).toFunctor.obj x
    let y0 : M.X.toSchPseudofunctor.obj W := (M.X.toSchPseudofunctor.map v).toFunctor.obj x
    have hL : (((M.X.toSchPseudofunctor.comp catULift.{1}).map v ◁
          (Iso.refl ((liftStrongTrans.{1} (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor)).app W)).hom ≫
        ((Pseudofunctor.StrongTrans.id (M.X.toSchPseudofunctor.comp catULift.{1})).naturality v).hom).toNatTrans.app x).down =
        𝟙 y0 := by
      change (𝟙 y ≫ (𝟙 y ≫ 𝟙 y)).down = 𝟙 y0
      exact (Category.id_comp _).trans (Category.id_comp _)
    have hR : ((((liftStrongTrans.{1} (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor)).naturality
          v).hom ≫
        (Iso.refl ((liftStrongTrans.{1} (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor)).app V)).hom ▷
          (M.X.toSchPseudofunctor.comp catULift.{1}).map v).toNatTrans.app x).down =
        𝟙 y0 := by
      have hmap : ((M.X.toSchPseudofunctor.comp catULift.{1}).map v).toFunctor.map (𝟙 x) = 𝟙 y :=
        CategoryTheory.Functor.map_id _ _
      change (((liftStrongTrans.{1} (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor)).naturality
        v).hom.toNatTrans.app x ≫
        ((M.X.toSchPseudofunctor.comp catULift.{1}).map v).toFunctor.map (𝟙 x)).down = 𝟙 y0
      exact (congrArg (fun m =>
          (((liftStrongTrans.{1} (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor)).naturality
            v).hom.toNatTrans.app x ≫ m).down) hmap).trans
        ((congrArg ULift.down (Category.comp_id _)).trans (hnat.trans (Category.comp_id _)))
    exact hL.trans hR.symm
  obtain ⟨hlid⟩ := hlid
  have hqσπ_lift : liftStrongTrans.{1} qσ ≫ liftStrongTrans.{1} qπ ≅
      𝟙 (M.X.toSchPseudofunctor.comp catULift.{1}) :=
    hvcomp.symm ≪≫ eqToIso (congrArg liftStrongTrans.{1} hqσ_fst) ≪≫ hlid
  have hL1_fst : L₁ ≫ abs.whiskerLeft (liftStrongTrans.{1} qπ) ≅ jM := by
    have h1 : abs.whiskerLeft (liftStrongTrans.{1} qσ) ≫ abs.whiskerLeft (liftStrongTrans.{1} qπ) ≅
        abs.whiskerLeft (liftStrongTrans.{1} qσ ≫ liftStrongTrans.{1} qπ) := Iso.refl _
    have h2 : abs.whiskerLeft (liftStrongTrans.{1} qσ ≫ liftStrongTrans.{1} qπ) ≅
        abs.whiskerLeft (𝟙 (M.X.toSchPseudofunctor.comp catULift.{1})) := whiskerAbs hqσπ_lift
    have h3 : abs.whiskerLeft (𝟙 (M.X.toSchPseudofunctor.comp catULift.{1})) ≅
        𝟙 (abs.comp (M.X.toSchPseudofunctor.comp catULift.{1})) := Iso.refl _
    exact α_ _ _ _ ≪≫ whiskerLeftIso jM (h1 ≪≫ h2 ≪≫ h3) ≪≫ ρ_ jM
  obtain ⟨hProjIso⟩ := hq_proj_comp
  have hL2_fst : L₂ ≫ abs.whiskerLeft (liftStrongTrans.{1} qπ) ≅ jM :=
    α_ _ _ _ ≪≫ whiskerLeftIso us hProjIso ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (eqToIso hus) jM ≪≫ λ_ jM
  have hiM_eq := hiM.choose
  have hL12_snd : L₁ ≫ abs.whiskerLeft (liftStrongTrans.{1} qP) ≅
      L₂ ≫ abs.whiskerLeft (liftStrongTrans.{1} qP) := by
    have hObjEq : ∀ (a : LocallyDiscrete (Over S)ᵒᵖ) (ξ : (M₀.comp catULift.{1}).obj a),
        ((L₁ ≫ abs.whiskerLeft (liftStrongTrans.{1} qP)).app a).toFunctor.obj ξ =
          ((L₂ ≫ abs.whiskerLeft (liftStrongTrans.{1} qP)).app a).toFunctor.obj ξ := by
      rintro ⟨⟨O⟩⟩ ξ
      have hL1_obj : ((L₁ ≫ abs.whiskerLeft (liftStrongTrans.{1} qP)).app ⟨op O⟩).toFunctor.obj ξ =
          (⟨⟨O.hom ≫ zPt⟩⟩ : ULift (Discrete (O.left ⟶ P))) := by
        have hqσP : ((qP.app ⟨op O.left⟩).toFunctor.obj
            ((qσ.app ⟨op O.left⟩).toFunctor.obj ((jM.app ⟨op O⟩).toFunctor.obj ξ))) =
            (((M.toBase.vcomp (HodgeAtoms.schemeStackMap zPt)).app ⟨op O.left⟩).toFunctor.obj
              ((jM.app ⟨op O⟩).toFunctor.obj ξ)) :=
          congrArg (fun τ : M.X.toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor =>
            (τ.app ⟨op O.left⟩).toFunctor.obj ((jM.app ⟨op O⟩).toFunctor.obj ξ)) hqσ_snd
        have hBaseJM : ((M.toBase.app ⟨op O.left⟩).toFunctor.obj
            ((jM.app ⟨op O⟩).toFunctor.obj ξ)).down.as = O.hom := by
          have hg1 : SliceExtension.g ((jM.app ⟨op O⟩).toFunctor.obj ξ) =
              SliceExtension.g ((iM.app ⟨op O⟩).toFunctor.obj ξ) :=
            SliceExtension.g_eq_of_hom ((eM ⟨op O⟩).hom.toNatTrans.app ξ).down
          have hg2 : SliceExtension.g ((iM.app ⟨op O⟩).toFunctor.obj ξ) = O.hom := by
            rw [hiM_eq O]
            rfl
          exact hg1.trans hg2
        change ((qP.app ⟨op O.left⟩).toFunctor.obj
          ((qσ.app ⟨op O.left⟩).toFunctor.obj ((jM.app ⟨op O⟩).toFunctor.obj ξ))) = _
        rw [hqσP]
        apply ULift.ext
        apply Discrete.ext
        change ((M.toBase.app ⟨op O.left⟩).toFunctor.obj
          ((jM.app ⟨op O⟩).toFunctor.obj ξ)).down.as ≫ zPt = O.hom ≫ zPt
        rw [hBaseJM]
      exact hL1_obj.trans (hq_mark_snd O ξ).symm
    exact Pseudofunctor.StrongTrans.isoMk
      (fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (hObjEq a x))
        (fun _ => ULift.ext Discrete.hom_eq)))
      (fun {a b} f => by
        apply Cat.Hom₂.ext
        ext x
        exact ULift.ext Discrete.hom_eq)
  exact liftedSchemeStackPullback_iso_of_proj L₁ L₂ (hL1_fst ≪≫ hL2_fst.symm) hL12_snd

/-- Abstract trivialization lemma: if a slice curve `pr : U₀ ⟶ M₀.comp catULift` over a
Deligne–Mumford slice stack `M = StackOver.ofSlice M₀` over `Spec K` (`K` algebraically closed)
admits a coordinate map into a smooth relative-dimension-1 `K`-scheme `P` sending the sections
`us j` to constant points `z j : Spec K ⟶ P`, then for any presentation `(pU, pπ, pσ, peU)` of
the curve, each marked cotangent line is isomorphic to the unit sheaf of modules on `M`. -/
theorem sliceExtension_product_markedCotangent_iso_unit
    (K : Type 0) [Field K] [IsAlgClosed K]
    {M₀ : LocallyDiscrete (Over (Spec (.of K)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hMG : ∀ U : (Over (Spec (.of K)))ᵒᵖ, IsGroupoid (M₀.obj ⟨U⟩))
    (hMS : M₀.IsStack (Scheme.fppfTopology.over (Spec (.of K))))
    (M : StackOver (Spec (.of K)))
    (hM_eq : M = StackOver.ofSlice M₀ hMG hMS)
    (hM : IsDeligneMumford M.X)
    {U₀ : LocallyDiscrete (Over (Spec (.of K)))ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (pr : U₀ ⟶ M₀.comp catULift.{1})
    {I : Type} [Nonempty I]
    (us : I → (M₀.comp catULift.{1} ⟶ U₀))
    (hus : ∀ j, us j ≫ pr = 𝟙 (M₀.comp catULift.{1}))
    (P : Scheme.{0}) (projP : P ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 projP]
    (z : I → (Spec (.of K) ⟶ P)) (hz : ∀ j, z j ≫ projP = 𝟙 (Spec (.of K)))
    {pU : StackInGroupoids.{0}} (hpU : IsDeligneMumford pU)
    (pπ : StackInGroupoids.Hom pU M.X)
    (pσ : I → StackInGroupoids.Hom M.X pU)
    {iM : M₀ ⟶ (Over.forget (Spec (.of K))).op.toPseudofunctor.comp (sliceExtension M₀)}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    {jM : M₀.comp catULift.{1} ⟶
      (Over.forget (Spec (.of K))).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1})}
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    (heM : ∀ {a b : LocallyDiscrete (Over (Spec (.of K)))ᵒᵖ} (f : a ⟶ b),
      (M₀.comp catULift.{1}).map f ◁ (eM b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
        (jM.naturality f).hom ≫ (eM a).hom ▷
          ((Over.forget (Spec (.of K))).op.toPseudofunctor.comp
            ((sliceExtension M₀).comp catULift.{1})).map f)
    {iU : U₀ ⟶ (Over.forget (Spec (.of K))).op.toPseudofunctor.comp (sliceExtension U₀)}
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U₀ iU)
    (peU : sliceExtension U₀ ⟶ pU.toSchPseudofunctor.comp catULift.{1})
    (hpeU : ∀ T : Scheme.{0}, (peU.app ⟨op T⟩).toFunctor.IsEquivalence)
    (πp : pU.toSchPseudofunctor ⟶ sliceExtension M₀) (hπp : HEq πp pπ)
    (hPp : Nonempty ((iU ≫ (Over.forget (Spec (.of K))).op.toPseudofunctor.whiskerLeft peU) ≫
      (Over.forget (Spec (.of K))).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} πp) ≅
        pr ≫ jM))
    (σp : I → (sliceExtension M₀ ⟶ pU.toSchPseudofunctor)) (hσp : ∀ j, HEq (σp j) (pσ j))
    (hsp : ∀ j, Nonempty (jM ≫
      (Over.forget (Spec (.of K))).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} (σp j)) ≅
        us j ≫ (iU ≫ (Over.forget (Spec (.of K))).op.toPseudofunctor.whiskerLeft peU)))
    (g : ∀ (T : Over (Spec (.of K))) (_ : U₀.obj ⟨op T⟩), T.left ⟶ P)
    (q_eU_snd : sliceExtension U₀ ⟶ (schemeStack P).toSchPseudofunctor.comp catULift.{1})
    (gBase : ∀ T x, g T x ≫ projP = T.hom)
    (gInj : ∀ T (x y : U₀.obj ⟨op T⟩) (φ ψ : x ⟶ y),
      (pr.app ⟨op T⟩).toFunctor.map φ = (pr.app ⟨op T⟩).toFunctor.map ψ → φ = ψ)
    (gFull : ∀ T (x y : U₀.obj ⟨op T⟩), g T x = g T y →
      ∀ φ : (pr.app ⟨op T⟩).toFunctor.obj x ⟶ (pr.app ⟨op T⟩).toFunctor.obj y,
        ∃ ψ : x ⟶ y, (pr.app ⟨op T⟩).toFunctor.map ψ = φ)
    (gEss : ∀ T (q : T.left ⟶ P), q ≫ projP = T.hom →
      ∀ ξ : (M₀.comp catULift.{1}).obj ⟨op T⟩,
        ∃ x : U₀.obj ⟨op T⟩, g T x = q ∧ Nonempty ((pr.app ⟨op T⟩).toFunctor.obj x ≅ ξ))
    (gMark : ∀ (j : I) T (ξ : (M₀.comp catULift.{1}).obj ⟨op T⟩),
      g T (((us j).app ⟨op T⟩).toFunctor.obj ξ) = T.hom ≫ z j)
    (hq_eU_snd_mk : ∀ (T : Scheme.{0}) (h : T ⟶ Spec (.of K)) (x : U₀.obj ⟨op (Over.mk h)⟩),
      (q_eU_snd.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk h x) =
        (⟨⟨g (Over.mk h) x⟩⟩ : ULift (Discrete (T ⟶ P))))
    (i : I) :
    Nonempty ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M.X).inv).obj
        (stackSectionCotangentModule hM hpU pπ (pσ i)) ≅
      SheafOfModules.unit (structureSheaf M.X.toSchPseudofunctor)) := by
  subst hM_eq
  have hπp_eq : πp = pπ := eq_of_heq hπp
  have hσp_eq : ∀ j, σp j = pσ j := fun j => eq_of_heq (hσp j)
  obtain ⟨hPp⟩ := hPp
  have hPp' : (iU ≫ (Over.forget (Spec (.of K))).op.toPseudofunctor.whiskerLeft peU) ≫
      (Over.forget (Spec (.of K))).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} pπ) ≅
        pr ≫ jM := by
    rw [← hπp_eq]
    exact hPp
  have hsp' : ∀ j, Nonempty (jM ≫
      (Over.forget (Spec (.of K))).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} (pσ j)) ≅
        us j ≫ (iU ≫ (Over.forget (Spec (.of K))).op.toPseudofunctor.whiskerLeft peU)) := fun j => by
    rw [← hσp_eq j]
    exact hsp j
  let S : Scheme.{0} := Spec (.of K)
  let M' : StackOver S := StackOver.ofSlice M₀ hMG hMS
  let abs := (Over.forget S).op.toPseudofunctor
  let pS := HodgeAtoms.schemeStackMap projP
  let qU := twoFibreProductStack M'.toBase pS
  let qπ : StackInGroupoids.Hom qU M'.X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} M'.toBase pS
  choose hU_fn qσ hqσ_fst hqσ_snd hqσ_unit _ using fun j : I =>
    productStackSectionCotangent_iso_unit_of_smooth_spec_algClosed K M' hM P projP (z j) (hz j)
  have hU : IsDeligneMumford qU := hU_fn (Classical.arbitrary I)
  obtain ⟨q_eU, hq_equiv, hq_proj_comp, hq_obj_snd⟩ :=
    sliceExtension_product_eU hMG hMS pr projP pπ hiM eM hiU peU hPp' g q_eU_snd gBase gInj
      gFull gEss hq_eU_snd_mk
  have hq_sec_comp : ∀ j : I,
      Nonempty (jM ≫ abs.whiskerLeft (liftStrongTrans.{1} (qσ j)) ≅
        us j ≫ (iU ≫ abs.whiskerLeft q_eU)) := fun j =>
    sliceExtension_product_sec_comp hMG hMS pr (us j) (hus j) projP (z j) hiM eM q_eU (qσ j)
      (hqσ_fst j) (hqσ_snd j) hq_proj_comp (fun O ξ =>
        (hq_obj_snd O (((us j).app ⟨op O⟩).toFunctor.obj ξ)).trans
          (ULift.ext (Discrete.ext (gMark j O ξ))))
  obtain ⟨φ, hφ, ⟨eπ⟩, hσ_cmp⟩ := exists_equiv_of_slice_presentations
    pr us hiM hiU jM eM heM peU (fun a => hpeU a.as.unop) pπ pσ ⟨hPp'⟩ hsp'
    hiM hiU jM eM heM q_eU (fun a => hq_equiv a.as.unop) qπ qσ hq_proj_comp hq_sec_comp
  have hφ' : StackInGroupoids.Hom.IsFiberwiseEquiv (X := pU) (Y := qU) φ :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 hφ
  obtain ⟨eσ⟩ := hσ_cmp i
  obtain ⟨isoPQ⟩ := markedCotangentIsoOfEquiv hM hpU hU pπ qπ (pσ i) (qσ i) φ hφ'
    (eπ ≪≫ (ρ_ (show pU.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor from pπ)).symm) eσ
  obtain ⟨eUnit⟩ := hqσ_unit i
  have eUnit' : stackSectionCotangentModule hM hU qπ (qσ i) ≅
      SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing M'.X.toSchPseudofunctor)) := eUnit
  rw [stackSectionCotangentModule_eq hM hU qπ (qσ i), HodgeAtoms.dmModulePullback_def] at eUnit'
  have isoTotal : stackSectionCotangentModule hM hpU pπ (pσ i) ≅
      SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing M'.X.toSchPseudofunctor)) := by
    rw [stackSectionCotangentModule_eq, HodgeAtoms.dmModulePullback_def]
    exact isoPQ ≪≫ eUnit'
  exact ⟨(SheafOfModules.restrictScalars.{1} (structureSheafComparison M'.X).inv).mapIso isoTotal ≪≫
    Stacks.AlgebraicGeometry.RingedSite.restrictScalarsUnitIsoOfIso
      (structureSheafComparison M'.X).symm⟩

/-- Over the three-pointed degree-zero genus-zero stable-map stack `M_{0,3}(Y, 0)`, every
presentation of the marked cotangent line at each marking `i : Fin 3` is isomorphic to the unit
sheaf of modules on the small étale site of `M_{0,3}(Y, 0)`. -/
theorem degreeZero_threePoint_markedCotangent_iso_unit
    (Y : SmoothProjectiveComplexVariety)
    (hM : IsDeligneMumford (stableMapDMRealization Y 3 0).X)
    (p : StableMapMarkedCotangentPresentation Y 3 0 hM) (i : Fin 3) :
    Nonempty (stableMapPsiPowerCotangentModule Y 3 0 hM p i ≅
      SheafOfModules.unit (structureSheaf (stableMapDMRealization Y 3 0).X.toSchPseudofunctor)) := by
  have := degreeStableMapProperty_isClosed Y 3 0
  have : (Iso.refl (projectiveLine ℂ)).hom.IsOver (Spec (.of ℂ)) := ⟨Category.id_comp _⟩
  have : SmoothOfRelativeDimension 1 (projectiveLine ℂ ↘ Spec (.of ℂ)) :=
    (Iso.refl (projectiveLine ℂ)).smoothOfRelativeDimension_one_of_projectiveLine
  let z : Fin 3 → (Spec (.of ℂ) ⟶ projectiveLine ℂ) :=
    ![projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 0,
      projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 1,
      projectiveLine.infinitySection ℂ]
  have hz : ∀ j : Fin 3, z j ≫ (projectiveLine ℂ ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) := by
    intro j
    fin_cases j
    · change projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 0 ≫
          (projectiveLine ℂ ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ))
      rw [projectiveLine.polynomialPoint_def, Category.assoc, projectiveLine.polynomialChartι_over,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hc : (Polynomial.eval₂RingHom (RingHom.id ℂ) (0 : ℂ)).comp
          (algebraMap ℂ (Polynomial ℂ)) = RingHom.id ℂ := by
        ext r
        simp [Polynomial.algebraMap_eq]
      rw [hc]
      exact Spec.map_id _
    · change projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 1 ≫
          (projectiveLine ℂ ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ))
      rw [projectiveLine.polynomialPoint_def, Category.assoc, projectiveLine.polynomialChartι_over,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hc : (Polynomial.eval₂RingHom (RingHom.id ℂ) (1 : ℂ)).comp
          (algebraMap ℂ (Polynomial ℂ)) = RingHom.id ℂ := by
        ext r
        simp [Polynomial.algebraMap_eq]
      rw [hc]
      exact Spec.map_id _
    · exact projectiveLine.infinitySection_over ℂ
  obtain ⟨g, q_eU_snd, gBase, gInj, gFull, gEss, gMark, hq_eU_snd_mk⟩ :=
    degreeZero_threePoint_sliceExtension_to_projectiveLine Y
  obtain ⟨πp, hπp, hPp⟩ := p.exists_projection_iso
  choose σp hσp hsp using p.exists_section_iso
  obtain ⟨eM, heM⟩ := p.exists_jM_iso_liftStrongTrans
  rw [stableMapPsiPowerCotangentModule_def p i]
  exact sliceExtension_product_markedCotangent_iso_unit ℂ
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y 3 0)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y 3 0)
    (stableMapDMRealization Y 3 0) rfl
    hM (tautologicalCurve Y 3 0).2 (universalSections Y 3 0)
    (fun j => universalSections_comp_proj Y 3 0 j)
    (projectiveLine ℂ) (projectiveLine ℂ ↘ Spec (.of ℂ)) z hz
    p.hU p.π p.σ p.isSliceInclusion_iM eM heM p.isSliceInclusion_iU p.eU p.eU_isEquivalence
    πp hπp hPp σp hσp hsp g q_eU_snd gBase gInj gFull gEss gMark hq_eU_snd_mk i

end HodgeAtoms.Stack

namespace HodgeAtoms

/-- The first Chern Chow operation of every marked cotangent line `ψ_i` on the three-pointed
degree-zero genus-zero stable-map stack `M_{0,3}(Y, 0)` vanishes identically. -/
theorem degreeZero_threePoint_firstChern_eq_zero
    (Y : SmoothProjectiveComplexVariety) (i : Fin 3) (m : ℤ)
    (x : Stack.rationalChowGroup (Stack.stableMapDMRealization Y 3 0).X m) :
    @Stack.firstChernChowOperation ℂ _ (Stack.stableMapDMRealization Y 3 0)
      ⟨(Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1,
       (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.2.1,
       (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.1⟩
      (Stack.stableMapPsiPowerCotangentModule Y 3 0
        (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1
        (Stack.chosenStableMapMarkedCotangentPresentation Y 3 0
          (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1) i)
      (Stack.stableMapPsiPowerCotangentModule_isInvertible Y 3 0
        (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1
        (Stack.chosenStableMapMarkedCotangentPresentation Y 3 0
          (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1) i)
      m x = 0 := by
  let hM := (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1
  let p := Stack.chosenStableMapMarkedCotangentPresentation Y 3 0 hM
  obtain ⟨e⟩ := Stack.degreeZero_threePoint_markedCotangent_iso_unit Y hM p i
  have hInvP : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
      (Stack.stableMapPsiPowerCotangentModule Y 3 0 hM p i) :=
    Stack.stableMapPsiPowerCotangentModule_isInvertible Y 3 0 hM p i
  have hInvU : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
      (SheafOfModules.unit (Stack.structureSheaf (Stack.stableMapDMRealization Y 3 0).X.toSchPseudofunctor)) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} (h := hInvP) e
  have hiso := @Stack.firstChernChowOperation_iso ℂ _ (Stack.stableMapDMRealization Y 3 0)
    ⟨(Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1,
     (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.2.1,
     (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.1⟩
    (Stack.stableMapPsiPowerCotangentModule Y 3 0 hM p i)
    (SheafOfModules.unit (Stack.structureSheaf (Stack.stableMapDMRealization Y 3 0).X.toSchPseudofunctor))
    hInvP hInvU e m
  rw [hiso]
  exact @Stack.firstChernChowOperation_unit_eq_zero ℂ _ (Stack.stableMapDMRealization Y 3 0)
    ⟨(Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1,
     (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.2.1,
     (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.1⟩ hInvU m x

/-- Unconditional single-power degree-zero genus-zero descendant correlators: for `n ≥ 1`, a
single descendant power `b` at the last marking (and zero at the remaining `n + 1` markings)
evaluates to the rational cup pairing when `b = n - 1` and zero otherwise. -/
theorem degreeZero_descendantCorrelators_single_power_unconditional
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) :
    let TY := TopCat.of (ComplexPoint Y.over)
    let piece : ℕ → Type := fun r => ↥(TY.singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let H := ⨁ r : ℕ, piece r
    let comp :
        (DirectSum ℕ fun d => (AlgebraicTopology.Singular.Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun d => (cochainModelComparison ℚ TY d).toLinearEquiv
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let rationalIntegrationH : H →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp comp.symm.toLinearMap
    let BQ : LinearMap.BilinForm ℚ H :=
      (LinearMap.mul ℚ H).compr₂ rationalIntegrationH
    let powers : ℕ → Fin (n + 2) → ℕ := fun b i =>
      if i = Fin.last (n + 1) then b else 0
    1 ≤ n → ∀ (b : ℕ) (w : Fin n → H) (α β : H),
      (descendantCorrelators Y (n + 2) (powers b)).1 0 (Fin.cons α (Fin.snoc w β)) =
        if b = n - 1 then BQ (α * (List.ofFn w).prod) β else 0 :=
  degreeZero_descendantCorrelators_single_power Y n
    (degreeZero_descendantCorrelators_three_zero_of_firstChern_zero Y
      (degreeZero_threePoint_firstChern_eq_zero Y (Fin.last 2)))

end HodgeAtoms
