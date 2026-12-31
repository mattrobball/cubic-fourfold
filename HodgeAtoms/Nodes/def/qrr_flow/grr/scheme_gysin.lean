module

public import HodgeAtoms.Nodes.def.chow.bivariant_cap.scheme_chow
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_total
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.def.qrr_flow.grr.scheme_smooth
import HodgeAtoms.Nodes.def.qrr_flow.grr.scheme_tau
import HodgeAtoms.Nodes.def.qrr_flow.grr.regular_square
import HodgeAtoms.Nodes.def.qrr_flow.grr.gysin_presentation
import HodgeAtoms.Nodes.def.chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.def.chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.def.chow.bivariant_cap.scheme_map
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.def.chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.def.qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.def.scheme_grr.operations.map.api
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

/-! # The Gysin map of a regular immersion of stacks on a flat scheme chart -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

set_option backward.isDefEq.respectTransparency false

/-- The homogeneous component of the comparison is the inverse of the
rational Chow equivalence. -/
theorem qrrFlowGRRScheme_lof_symm (X : Over B₀) [IsLocallyNoetherian X.left]
    [LocallyOfFiniteType X.hom] (m : ℤ) (x : rationalChowGroup (schemeOverStack X).X m) :
    qrrFlowGRRScheme X X.hom rfl (DirectSum.lof ℚ ℤ _ m x) =
      DirectSum.lof ℚ ℤ _ m ((schemeRationalChow X m).symm x) := by
  have : LocallyOfFiniteType (X.left ↘ B₀) := ‹LocallyOfFiniteType X.hom›
  rw [qrrFlowGRRScheme_lof, schemeRationalChow_symm_apply]

/-- Let `i : N ⟶ M` be a regular closed immersion of stacks of codimension `r`, which becomes the
closed immersion `inc : Z ⟶ X` of schemes over a flat map `a` from a smooth scheme `X`. For a map
`k : Y ⟶ X` of schemes the refined Gysin map of `i` on `Y` is the Gysin map of `inc` along `k`. -/
theorem qrrFlowGRRScheme_gysin {N M : StackOver B₀} (hN : IsSeparatedDMFiniteType N)
    (hM : IsSeparatedDMFiniteType M) (i : StackOver.Hom N M) (r : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension r i.left) (X Y : Over B₀)
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Y.left] (sX : X.left ⟶ B₀)
    [LocallyOfFiniteType sX] [Smooth X.hom] (eX : X.hom = sX)
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
    (a : StackOver.Hom (schemeOverStack X) M) (ha : IsFlatMorphismDMStacks a.left)
    (k : Y.left ⟶ X.left) [LocallyOfFiniteType k] (eY : Y.hom = k ≫ sX)
    (g : StackOver.Hom (schemeOverStack Y) M)
    (eg : Nonempty ((show (schemeStack Y.left).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from
      g.left) ≅ (schemeStackMap k : (schemeStack Y.left).toSchPseudofunctor ⟶
      (schemeStack X.left).toSchPseudofunctor) ≫ a.left))
    {Z : Scheme.{0}} (inc : Z ⟶ X.left) [AlgebraicGeometry.IsClosedImmersion inc]
    (hreg : IsRegularClosedImmersionOfCodim inc r)
    (u : (schemeStack Z).toSchPseudofunctor ⟶ N.X.toSchPseudofunctor)
    (sq : IsTwoCartesian u (schemeStackMap inc) i.left a.left)
    [IsLocallyNoetherian (Over.mk (pullback.fst inc k ≫ inc ≫ sX)).left]
    (hW : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (pullback.fst inc k ≫ inc ≫ sX))))
    (hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)) :
    ∃ (τ : StackOver.Hom (schemeOverStack (Over.mk (pullback.fst inc k ≫ inc ≫ sX)))
        (StackOver.twoFibreProduct g i)) (hτ : IsProperMorphismDMStacks hW hP τ),
      Nonempty ((τ.left ≫ (StackOver.twoFibreProductFst g i).left :
        (schemeStack (pullback inc k)).toSchPseudofunctor ⟶ (schemeStack Y.left).toSchPseudofunctor) ≅
          schemeStackMap (pullback.snd inc k)) ∧
      Nonempty ((τ.left ≫ (StackOver.twoFibreProductSnd g i).left :
        (schemeStack (pullback inc k)).toSchPseudofunctor ⟶ N.X.toSchPseudofunctor) ≅
          (schemeStackMap (pullback.fst inc k) : (schemeStack (pullback inc k)).toSchPseudofunctor ⟶
            (schemeStack Z).toSchPseudofunctor) ≫ u) ∧
      ∀ z : CH[schemeOverStack Y],
        ∃ w : CH[schemeOverStack (Over.mk (pullback.fst inc k ≫ inc ≫ sX))],
          qrrFlowGRRPush hW hP τ hτ w = qrrFlowGRRGysin hN hM hY i g r hi z ∧
          qrrFlowGRRScheme (Over.mk (pullback.fst inc k ≫ inc ≫ sX)) (pullback.fst inc k ≫ inc ≫ sX)
              rfl w =
            SchemeGRR.regularGysinAlong C₀ sX inc hreg k (qrrFlowGRRScheme Y (k ≫ sX) eY z) := by
  subst sX
  obtain ⟨T,b,rfl⟩ : ∃ (T : Scheme.{0}) (b : T ⟶ B₀), Y = Over.mk b := ⟨Y.left,Y.hom,rfl⟩
  change T ⟶ X.left at k
  have eb : b = k ≫ X.hom := eY
  subst eb
  let Y : Over B₀ := Over.mk (k ≫ X.hom)
  let W : Over B₀ := Over.mk (pullback.fst inc k ≫ inc ≫ X.hom)
  have : LocallyOfFiniteType Y.hom := locallyOfFiniteType_of_schemeOverStack hY
  have : LocallyOfFiniteType W.hom := locallyOfFiniteType_of_schemeOverStack hW
  have : LocallyOfFiniteType (Over.mk (k ≫ X.hom)).hom := locallyOfFiniteType_of_schemeOverStack hY
  have : LocallyOfFiniteType (Over.mk (pullback.fst inc k ≫ inc ≫ X.hom)).hom :=
    locallyOfFiniteType_of_schemeOverStack hW
  have hZ' := schemeStack_dm_comp (Q := Over.mk (inc ≫ X.hom)) hX inc rfl
  let iH : StackOver.Hom (schemeOverStack (Over.mk (inc ≫ X.hom))) (schemeOverStack X) :=
    schemeOverStackMap (Over.homMk inc rfl)
  have hiH : iH.left = schemeStackMap inc := schemeOverStackMap_left _
  have hi_sch : IsStackRegularClosedImmersionOfCodimension r iH.left := by
    rw [hiH]
    exact regularClosedImmersion_flat_square hM.1 hX i hi a ha (D := schemeStack Z)
      (schemeStackMap inc) (schemeStackMap_isClosedImmersion inc) u sq
  let sndH : StackOver.Hom (schemeOverStack (Over.mk (pullback.fst inc k ≫ inc ≫ X.hom)))
      (schemeOverStack Y) :=
    schemeOverStackMap (Over.homMk (pullback.snd inc k)
      (by change pullback.snd inc k ≫ k ≫ X.hom = pullback.fst inc k ≫ inc ≫ X.hom; rw [← Category.assoc, ← pullback.condition, Category.assoc]))
  have hsndH : sndH.left = schemeStackMap (pullback.snd inc k) := schemeOverStackMap_left _
  let fstH : StackOver.Hom (schemeOverStack (Over.mk (pullback.fst inc k ≫ inc ≫ X.hom)))
      (schemeOverStack (Over.mk (inc ≫ X.hom))) :=
    schemeOverStackMap (Over.homMk (pullback.fst inc k) rfl)
  have hfstH : fstH.left = schemeStackMap (pullback.fst inc k) := schemeOverStackMap_left _
  have hu_over : u ≫ N.toBase =
      (schemeOverStack (Over.mk (inc ≫ X.hom))).toBase := by
    obtain ⟨c⟩ := sq.twoCell
    have e : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (u.vcomp N.toBase) (schemeStackMap (inc ≫ X.hom)) :=
      (eqToIso (congrArg (Pseudofunctor.StrongTrans.vcomp u) (Over.w i).symm)) ≪≫
      (eqToIso (vcomp_assoc_schemeStack u i.left M.toBase)) ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c M.toBase) ≪≫
      (eqToIso (vcomp_assoc_schemeStack (schemeStackMap inc) a.left M.toBase).symm) ≪≫
      (eqToIso (congrArg (Pseudofunctor.StrongTrans.vcomp (schemeStackMap inc)) (Over.w a))) ≪≫
      (eqToIso (schemeStackMap_comp_eq inc X.hom).symm)
    exact hom_schemeStack_eq_of_iso e
  let uH : StackOver.Hom (schemeOverStack (Over.mk (inc ≫ X.hom))) N :=
    Over.homMk u hu_over
  have huH : uH.left = u := rfl
  let kH : StackOver.Hom (schemeOverStack Y) (schemeOverStack X) :=
    schemeOverStackMap (Over.homMk k rfl)
  have hkH : kH.left = schemeStackMap k := schemeOverStackMap_left _
  obtain ⟨τ,hτ,σ,hσ,hs,⟨sf⟩,⟨ss⟩,⟨tf⟩,⟨ts⟩,he⟩ :=
    qrrFlowGRRScheme_tau hN hM hZ' hX hY i iH g kH r a uH ha
      (by rw [hiH,huH]; exact sq) (by rw [hkH]; exact eg) hi hi_sch hW sndH fstH
      (by rw [hsndH,hfstH,hkH,hiH]; exact schemePullbackIsTwoCartesian (IsPullback.of_hasPullback inc k).flip)
  refine ⟨τ,hτ,⟨tf ≪≫ eqToIso hsndH⟩,⟨ts ≪≫ eqToIso ?_⟩,?_⟩
  · exact congrArg (fun l => l.vcomp u) hfstH
  ·
    have key : ∀ (m : ℤ) (zm : rationalChowGroup (schemeOverStack Y).X m),
        ∃ wm : rationalChowGroup
            (schemeOverStack (Over.mk (pullback.fst inc k ≫ inc ≫ X.hom))).X (m - (r : ℤ)),
          chowProperPushforward ℂ (m - (r : ℤ)) hW hP τ hτ wm =
            refinedGysin hN hM hY i g r hi m zm ∧
          qrrFlowGRRScheme (Over.mk (pullback.fst inc k ≫ inc ≫ X.hom))
              (pullback.fst inc k ≫ inc ≫ X.hom) rfl
              (DirectSum.lof ℚ ℤ _ (m - (r : ℤ)) wm) =
            SchemeGRR.regularGysinAlong C₀ X.hom inc hreg k
              (qrrFlowGRRScheme Y (k ≫ X.hom) rfl (DirectSum.lof ℚ ℤ _ m zm)) := by
      intro m zm
      let z := (schemeRationalChow Y m).symm zm
      let w := ((Stacks.Chow.regularNormalGysinClass C₀ (inc ≫ X.hom) X.hom inc rfl hreg).cap k m).toIntLinearMap.baseChange ℚ z
      refine ⟨schemeRationalChow W (m-r) w, he m zm _ ?_, ?_⟩
      · have e := refinedGysin_scheme_smooth (P := X) k inc hX hY hZ' iH hiH r hi_sch hreg
          σ hs hW _ hσ ((hom_schemeStack_eq_of_iso sf).trans hsndH)
          ((hom_schemeStack_eq_of_iso ss).trans hfstH) m z
        unfold z at e
        erw [LinearEquiv.apply_symm_apply] at e
        exact e
      · rw [SchemeGRR.regularGysinAlong_eq_map]
        erw [qrrFlowGRRScheme_lof_symm W, LinearEquiv.symm_apply_apply,
          qrrFlowGRRScheme_lof_symm Y, Stacks.Chow.rationalChowMap_lof]
        rfl
    intro z
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, by simp, by simp⟩
    | of m zm =>
      obtain ⟨wm, h1, h2⟩ := key m zm
      refine ⟨DirectSum.lof ℚ ℤ _ (m - (r : ℤ)) wm, ?_, h2⟩
      rw [qrrFlowGRRPush_lof hW hP τ hτ (m - (r : ℤ)) wm, h1,
        show DirectSum.of (rationalChowGroup (schemeOverStack Y).X) m zm =
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (schemeOverStack Y).X d) m zm from rfl,
        qrrFlowGRRGysin_lof hN hM hY i g r hi m zm]
    | add x y hx hy =>
      obtain ⟨wx, hx1, hx2⟩ := hx
      obtain ⟨wy, hy1, hy2⟩ := hy
      exact ⟨wx + wy, by rw [map_add, map_add, hx1, hy1], by rw [map_add, map_add, map_add, hx2, hy2]⟩

end HodgeAtoms
