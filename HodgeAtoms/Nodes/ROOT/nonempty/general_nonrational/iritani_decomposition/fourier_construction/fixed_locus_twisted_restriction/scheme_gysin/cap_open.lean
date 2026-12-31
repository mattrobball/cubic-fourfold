module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_pullback_tauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_assembly
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».stack_layer.pure_dim_fppf_descent
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ExteriorProductIntersection
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFlat
import StacksFrontier.AlgebraicGeometry.Chow.BivariantComposition.Class

import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc

public section

open CategoryTheory AlgebraicGeometry
open Stacks.WeilCohomology
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ

open Stack TauCeti.AlgebraicGeometry

/-- The operational cap on the total deformation restricts to the pullback on the punctured family. -/
theorem bigJFixed_cap_open (Y : Over S) [IsLocallyNoetherian Y.left]
    (n : ℕ) [SmoothOfRelativeDimension n Y.hom] [Smooth Y.hom]
    (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
    {W : StackOver S} {w : StackOver.Hom W (schemeOverStack Y)}
    (D : StackDeformationSpace w) (hD : IsSeparatedDMFiniteType D.total)
    (ht : IsFlatMorphismDMStacks D.parameter)
    (ho : IsFlatMorphismDMStacks D.openProjection.left)
    (hr : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (T : Over S) [IsLocallyNoetherian T.left] [IsSeparated T.hom]
    [QuasiCompact T.hom] [LocallyOfFiniteType T.hom]
    (hT : IsSeparatedDMFiniteType (schemeOverStack T))
    (p : StackOver.Hom (schemeOverStack T) D.total)
    (he : p.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hT hD p)
    (u : T ⟶ Y) [LocallyOfFiniteType u.left]
    (hu : p.left.vcomp D.projection.left = schemeStackMap u.left)
    (hdim : Stacks.Chow.schemeDeltaDimension C₀ T.hom ≤ (((n : ℤ) + 1 : ℤ) : EInt))
    [LocallyOfFiniteType (Y.left ↘ S)] (c a : ℕ) (h : 2 * c + 2 * a = 2 * n)
    (α : Stacks.Chow.chowCohomologyComponent C₀ G₀ Y.hom c)
    (x : rationalChowGroup (schemeOverStack Y).X a)
    (hx : (chowGroupSchemeStackHom ℂ Y.left a).toIntLinearMap.baseChange ℚ x =
      (1 : ℚ) ⊗ₜ[ℤ] (tauCeti_chowEquiv Y.hom a).symm
        (Stacks.Chow.chowGroupDegreeEquiv C₀ Y.hom (show (n : ℤ) - c = a by omega)
          (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ Y.hom n c α))) :
    letI : T.left.Over S := ⟨T.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ S) := inferInstanceAs (LocallyOfFiniteType T.hom)
    let b := (tauCeti_chowEquiv T.hom (a + 1)).symm
      (Stacks.Chow.chowGroupDegreeEquiv C₀ T.hom (show (n : ℤ) + 1 - c = a + 1 by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ T.hom ((n : ℤ) + 1) c
          (Stacks.Chow.chowCohomologyRestrictionOfEq C₀ T.hom Y.hom (Over.w u) G₀
            (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α)))
    let eT := (exists_addEquiv_chowGroup_schemeStack ℂ T.left (a + 1)).choose
    let y : rationalChowGroup (schemeOverStack T).X (a + 1) := (1 : ℚ) ⊗ₜ[ℤ] eT.symm b
    let U := (D.zero.openComplement D.total).1
    let j := (D.zero.openComplement D.total).2
    ∀ (hU : IsSeparatedDMFiniteType U) (hj : IsFlatMorphismDMStacks j.left)
      (hjdim : IsPureRelativeDimensionDMStacks j.left 0),
      rationalChowReindex (Int.add_zero ((a : ℤ) + 1))
        (rationalChowFlatPullback hU hD j hj 0 hjdim ((a : ℤ) + 1)
          (chowProperPushforward ℂ _ hT hD p hp y)) =
        rationalChowFlatPullback hU hY D.openProjection ho 1 hr a x := by
  intro b eT y U j hU hj hjdim
  obtain ⟨V, i, φ, hi, hφ, -, ⟨cell⟩⟩ :=
    representableOpenImmersion_pullback_representation («S» := T.left) (V := U.X)
      (Y := D.total.X) p.left j.left (chowLocalizationOpenComplementRepresentable D.total D.zero)
  let r : StackInGroupoids.Hom (schemeStack V) U.X :=
    φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} j.left p.left)
  have hrq : r.IsFiberwiseEquiv := by
    apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff r).mpr
    intro L
    have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff p.left).mp he L
    have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).mp hφ L
    have := catPullback_fst_isEquiv (j.left.app ⟨Opposite.op L⟩).toFunctor
      (p.left.app ⟨Opposite.op L⟩).toFunctor
    change ((φ.app ⟨Opposite.op L⟩).toFunctor ⋙ Limits.CategoricalPullback.π₁
      (j.left.app ⟨Opposite.op L⟩).toFunctor (p.left.app ⟨Opposite.op L⟩).toFunctor).IsEquivalence
    exact (inferInstanceAs (((φ.app ⟨Opposite.op L⟩).toFunctor.asEquivalence.trans
      (Limits.CategoricalPullback.π₁ (j.left.app ⟨Opposite.op L⟩).toFunctor
        (p.left.app ⟨Opposite.op L⟩).toFunctor).asEquivalence).functor.IsEquivalence))
  let v := i ≫ u.left
  have hv : r.vcomp D.openProjection.left = schemeStackMap v := by
    rw [show v = i ≫ u.left from rfl, schemeStackMap_comp_eq, ← hu]
    rw [D.openProjection_left]
    refine (vcomp_assoc_schemeStack (X := schemeStack V) (Y := U.X) (Z := D.total.X)
      (A := Y.left) r j.left D.projection.left).trans (Eq.trans ?_
        (vcomp_assoc_schemeStack (X := schemeStack V) (Y := schemeStack T.left) (Z := D.total.X)
          (A := Y.left) (schemeStackMap i) p.left D.projection.left).symm)
    exact hom_schemeStack_eq_of_iso (X := schemeStack V) («S» := Y.left)
      (Bicategory.whiskerRightIso cell.symm D.projection.left)
  let R : Over S := Over.mk (i ≫ T.hom)
  let : V.Over S := ⟨i ≫ T.hom⟩
  have : LocallyOfFiniteType (V ↘ S) := inferInstanceAs (LocallyOfFiniteType (i ≫ T.hom))
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
  have wv : v ≫ Y.hom = V ↘ S := by dsimp [v]; rw [Category.assoc, Over.w]; rfl
  have : i.IsOver S := ⟨rfl⟩
  have : v.IsOver S := ⟨wv⟩
  let q : StackOver.Hom (schemeOverStack R) U := Over.homMk r (by
    rw [← Over.w D.openProjection]
    change r.vcomp (D.openProjection.left.vcomp (schemeStackMap Y.hom)) = schemeStackMap (i ≫ T.hom)
    refine (vcomp_assoc_schemeStack (X := schemeStack V) (Y := U.X) (Z := schemeStack Y.left)
      (A := S) r D.openProjection.left (schemeStackMap Y.hom)).trans ?_
    exact (congrArg (fun f : StackInGroupoids.Hom (schemeStack V) (schemeStack Y.left) =>
      f.vcomp (schemeStackMap Y.hom)) hv).trans
        ((schemeStackMap_comp_eq v Y.hom).symm.trans (congrArg schemeStackMap wv)))
  obtain ⟨qi, hqi, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv q hrq
  have hR := isSeparatedDMFiniteType_of_isFiberwiseEquiv qi hqi hU
  obtain ⟨hq, -, -⟩ := equiv_isProper_flat_pureDimensionZero hR hU q hrq
  obtain ⟨het, hsur⟩ := cartier_repEtaleSurj_of_fiberwiseEquiv (G := U.X) r
    (fun L => (StackInGroupoids.Hom.isFiberwiseEquiv_iff r).mp hrq L.unop)
  have : Flat v := flat_of_isFlatMorphismDMStacks (F := U.X) (L := Y.left)
    D.openProjection.left ho r het hsur v hv
  have : PureRelativeDimension 1 v := by
    obtain ⟨e, heE, heS, heq⟩ := exists_atlas_twoFiberProduct (F := U.X)
      D.openProjection.left r het hsur v hv (𝟙 Y.left)
    have : PureRelativeDimension 1 (Limits.pullback.snd v (𝟙 Y.left)) :=
      heq ▸ (hr Y.left (schemeStackMap (𝟙 Y.left))).2 _ e heE heS
    exact pureRelativeDimension_of_pullback_snd v (𝟙 Y.left) 1
  let I : StackOver.Hom (schemeOverStack R) (schemeOverStack T) := Over.homMk (schemeStackMap i)
    (schemeStackMap_comp_eq i T.hom).symm
  let P : StackOver.Hom (schemeOverStack R) (schemeOverStack Y) := Over.homMk (schemeStackMap v)
    (by exact (schemeStackMap_comp_eq v Y.hom).symm.trans (congrArg schemeStackMap wv))
  have hif : IsFlatMorphismDMStacks I.left := schemeStackMap_isFlatMorphismDMStacks (φ := i)
  have hid : IsPureRelativeDimensionDMStacks I.left 0 :=
    schemeStackMap_isPureRelativeDimensionDMStacks (φ := i)
  have hvf : IsFlatMorphismDMStacks P.left := schemeStackMap_isFlatMorphismDMStacks (φ := v)
  have hvd : IsPureRelativeDimensionDMStacks P.left 1 :=
    schemeStackMap_isPureRelativeDimensionDMStacks (φ := v)
  obtain ⟨-, hpf, hpd⟩ := equiv_isProper_flat_pureDimensionZero hT hD p he
  obtain ⟨hf, hd, hcomp⟩ := rationalChowFlatPullback_comp_zero hR hT hD I p hif hpf 0 hid hpd
  let ip : StackOver.Hom (schemeOverStack R) D.total :=
    Over.homMk (I.left ≫ p.left) (by rw [Category.assoc, Over.w p, Over.w I])
  rw [rationalChowFlatPullback_eq_pushforward_of_equiv hR hU hD q hrq hq j
        ip ⟨cell.symm⟩ hj hf 0 hjdim hd,
      rationalChowFlatPullback_eq_pushforward_of_equiv hR hU hY q hrq hq D.openProjection
        P ⟨eqToIso hv⟩ ho hvf 1 hr hvd]
  refine (chowProperPushforward_reindex hR hU q hq (Int.add_zero ((a : ℤ) + 1))
    (rationalChowFlatPullback hR hD ip hf 0 hd ((a : ℤ) + 1)
      (chowProperPushforward ℂ _ hT hD p hp y))).symm.trans ?_
  apply congrArg (chowProperPushforward ℂ _ hR hU q hq)
  have hpy := rationalChowFlatPullback_comp_pushforward_of_isEquivalence hT hD p
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff p.left).mp he) hp hpf hpd _ y
  have hleft :
      rationalChowReindex (Int.add_zero ((a : ℤ) + 1))
        (rationalChowFlatPullback hR hD ip hf 0 hd ((a : ℤ) + 1)
          (chowProperPushforward ℂ _ hT hD p hp y)) =
      rationalChowReindex (Int.add_zero ((a : ℤ) + 1))
        (rationalChowFlatPullback hR hT I hif 0 hid ((a : ℤ) + 1) y) := by
    have hc := hcomp ((a : ℤ) + 1) (chowProperPushforward ℂ _ hT hD p hp y)
    apply congrArg
    refine hc.trans ?_
    exact (rationalChowFlatPullback_degree_transport hR hT I hif 0 hid
      (Int.add_zero ((a : ℤ) + 1)) (Int.add_zero _)
      (rationalChowFlatPullback hT hD p hpf 0 hpd _ (chowProperPushforward ℂ _ hT hD p hp y))).symm.trans
      (congrArg (rationalChowFlatPullback hR hT I hif 0 hid _) hpy)
  refine hleft.trans ?_
  have : LocallyOfFiniteType (T.left ↘ S) := inferInstanceAs (LocallyOfFiniteType T.hom)
  have hy : (chowGroupSchemeStackHom ℂ T.left ((a : ℤ) + 1)).toIntLinearMap.baseChange ℚ y =
      (1 : ℚ) ⊗ₜ[ℤ] b := by
    rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom]
    change (1 : ℚ) ⊗ₜ[ℤ] eT (eT.symm b) = _
    rw [AddEquiv.apply_symm_apply]
  have compare {k l : ℤ} (hkl : k = l)
      (z : rationalChowGroup (schemeStack V) k) (z' : rationalChowGroup (schemeStack V) l)
      (t : TauCeti.AlgebraicGeometry.Chow.ChowGroup V k)
      (t' : TauCeti.AlgebraicGeometry.Chow.ChowGroup V l)
      (hz : (chowGroupSchemeStackHom ℂ V k).toIntLinearMap.baseChange ℚ z = (1 : ℚ) ⊗ₜ[ℤ] t)
      (hz' : (chowGroupSchemeStackHom ℂ V l).toIntLinearMap.baseChange ℚ z' = (1 : ℚ) ⊗ₜ[ℤ] t')
      (ht : tauCeti_chowEquiv (i ≫ T.hom) k t ≍ tauCeti_chowEquiv (i ≫ T.hom) l t') :
      rationalChowReindex hkl z = z' := by
    subst l
    have htt := (tauCeti_chowEquiv (i ≫ T.hom) k).injective (eq_of_heq ht)
    rw [htt] at hz
    have hh := hz.trans hz'.symm
    rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom] at hh
    exact (eq_of_heq (rationalChowReindex_heq rfl z)).trans
      ((LinearEquiv.baseChange ℤ ℚ _ _
        (exists_addEquiv_chowGroup_schemeStack ℂ V k).choose.toIntLinearEquiv).injective hh)
  let t := (tauCeti_chowEquiv Y.hom a).symm
    (Stacks.Chow.chowGroupDegreeEquiv C₀ Y.hom (show (n : ℤ) - c = a by omega)
      (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ Y.hom n c α))
  refine compare (Int.add_zero ((a : ℤ) + 1)) _ _
    (Chow.ChowGroup.flatPullback ℂ i 0 b) (Chow.ChowGroup.flatPullback ℂ v 1 t) ?_ ?_ ?_
  · rw [LinearMap.baseChange_eq_lTensor] at hy ⊢
    refine (chowGroupSchemeStackHom_flatPullback ℂ i 0 _ hR hT I rfl hif hid y).trans ?_
    exact congrArg (LinearMap.lTensor ℚ (Chow.ChowGroup.flatPullback ℂ i 0
      (n := (a : ℤ) + 1)).toIntLinearMap) hy
  · rw [LinearMap.baseChange_eq_lTensor] at hx ⊢
    refine (chowGroupSchemeStackHom_flatPullback ℂ v 1 _ hR hY P rfl hvf hvd x).trans ?_
    exact congrArg (LinearMap.lTensor ℚ (Chow.ChowGroup.flatPullback ℂ v 1
      (n := (a : ℤ))).toIntLinearMap) hx
  · have hdimY := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension n Y.hom
    have hres := Stacks.Chow.chowGroupRestrict_capFundamentalClass_restrictionOfEq (C := C₀)
      Y.hom T.hom (i ≫ T.hom) u.left (Over.w u) i rfl ((n : ℤ) + 1) hdim c α
    have hflat := Stacks.Chow.flatPullbackChow_chowCohomologyCapFundamentalClass'
      Y.hom (i ≫ T.hom) v wv (stacksRelativeDimension_of_pureRelativeDimension v 1) hdimY c α
    rw [show ((1 + n : ℕ) : ℤ) = (n : ℤ) + 1 by omega] at hflat
    refine HEq.trans (heq_of_eq (tauCeti_chowEquiv_flatPullback (k := ℂ) i 0 _ b))
      (HEq.trans ?_ (heq_of_eq (tauCeti_chowEquiv_flatPullback (k := ℂ) v 1 _ t).symm))
    dsimp only [b, t]
    erw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    unfold Stacks.Chow.flatPullbackChowOfRelativeDimension
    refine HEq.trans (Stacks.Chow.flatPullbackChow_heq_of_degree C₀ (i ≫ T.hom) T.hom
      i rfl 0 _ (show (a : ℤ) + 1 = n + 1 - (c : ℤ) by omega) _
      (Stacks.Chow.flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
      (Stacks.Chow.chowGroupDegreeEquiv_heq _ _ _ _)) ?_
    refine HEq.trans (Stacks.Chow.chowGroupRestrict_heq_flatPullbackChow T.hom
      (i ≫ T.hom) i rfl _ _).symm ?_
    refine HEq.trans (heq_of_eq hres) (HEq.symm ?_)
    exact HEq.trans (Stacks.Chow.flatPullbackChow_heq_of_degree C₀ (i ≫ T.hom) Y.hom
      v wv 1 _ (show (a : ℤ) = n - (c : ℤ) by omega) _
      (Stacks.Chow.flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
      (Stacks.Chow.chowGroupDegreeEquiv_heq _ _ _ _)) hflat

end HodgeAtoms
