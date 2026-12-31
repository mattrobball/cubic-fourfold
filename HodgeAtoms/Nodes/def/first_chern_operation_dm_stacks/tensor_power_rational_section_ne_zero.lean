module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_representative.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_eqvgen
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_representative.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.rational_section_nonzero_affine_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_framed_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_frame_scalar
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_scalar_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_chart_reduced
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.nfold_pure_tensor_frame_over
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.nfold_pure_tensor_smul
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_hom_closed
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The pure tensor power of a nonzero rational section of an invertible sheaf of modules
on an integral Deligne–Mumford stack (exponent at least one) is again nonzero. -/
@[blueprint "tensor_power_rational_section_ne_zero"]
theorem tensorPowerRationalSection_ne_zero
    {B : Scheme.{u}} {T : StackOver B} (V : IntegralSubstack.IntegralClosedSubstack T)
    (hwhole : V.W.objects.prop = ⊤)
    (F : SheafOfModules.{u + 1} (structureSheaf T.X.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf T.X.toSchPseudofunctor) F)
    (k : ℕ) (hk : 1 ≤ k)
    (s : rationalSection T.X F) (hs : s ≠ zeroRationalSection T.X F) :
    tensorPowerRationalSection F k s ≠
      zeroRationalSection T.X
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison T.X).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing T.X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison T.X).hom).obj F) k).1) := by
  classical
  have hDM : IsDeligneMumford T.X := V.isDeligneMumford
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf T.X.toSchPseudofunctor) F := hF
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set Rc : Sheaf (etaleTopology T.X.toSchPseudofunctor) CommRingCat.{u + 1} :=
    structureSheafCommRing T.X.toSchPseudofunctor with hRc
  set Fc : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf Rc) :=
    (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison T.X).hom).obj F with hFc
  set Mt : SheafOfModules.{u + 1} (structureSheaf T.X.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison T.X).inv).obj
      (TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc (n + 1)).1 with hMt
  haveI : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf Rc) Fc :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison T.X).hom F
  revert hs
  refine rationalSection.inductionOn s fun r hr => ?_
  intro hzero
  rw [tensorPowerRationalSection_mk F (n + 1) r] at hzero
  -- The zero representative on the whole point space.
  let zrep : rationalSectionRepresentative T.X Mt :=
    ⟨⟨Set.univ, @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology T.X),
      @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology T.X)⟩,
     ⟨fun W => (0 : Mt.val.presheaf.obj (Opposite.op W.unop.1)),
      fun _ => map_zero (Mt.val.presheaf.map _).hom⟩⟩
  have hzero' : rationalSection.mk (tensorPowerRepresentative F (n + 1) r) =
      rationalSection.mk zrep := hzero
  have hrel := rationalSectionGerm_eqvgen T.X Mt _ zrep
    (rationalSection.mk_eq_mk.mp hzero')
  obtain ⟨B, hBA, hagree⟩ := hrel
  have hBsub : B.val ⊆ r.denseOpen.val := by
    intro x hx
    rw [← tensorPowerRepresentative_denseOpen F (n + 1) r]
    exact (hBA hx).1
  -- The restriction of `r` to `B` is still nonzero.
  have hrB : rationalSection.mk (r.restrict B hBsub) ≠
      zeroRationalSection T.X F := by
    intro hcon
    apply hr
    rw [← hcon]
    apply rationalSection.sound
    refine ⟨B, ?_, fun V =>
      (rationalSectionRepresentative.restrict_apply r B hBsub V.unop).symm⟩
    rw [rationalSectionRepresentative.restrict_denseOpen]
    exact Set.subset_inter hBsub subset_rfl
  obtain ⟨W0, -, hxW0⟩ := exists_affine_value_ne_zero_of_mk_ne_zero hDM F
    (r.restrict B hBsub) hrB
  have hW0B : ∀ (T' : Scheme.{u}) (g : AlgSpace.ofScheme.obj T' ⟶ W0.obj.V)
      (t : T'),
      dmFiniteTypeProperStacks.pointOfScheme T.X T'
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) W0.obj.v) t ∈ B.val := by
    intro T' g t
    have hval : (r.restrict B hBsub).denseOpen.val = B.val :=
      congrArg Subtype.val
        (rationalSectionRepresentative.restrict_denseOpen r B hBsub)
    rw [← hval]
    exact W0.property T' g t
  let W0r : denseOpenEtaleSubcategory T.X r.denseOpen :=
    ⟨W0.obj, fun T' g t => hBsub (hW0B T' g t)⟩
  have hx_r : r.sectionData.val (op W0r) ≠ (0 : F.val.presheaf.obj (op W0.obj)) := by
    rw [← rationalSectionRepresentative.restrict_apply r B hBsub ⟨W0.obj, hW0B⟩]
    exact hxW0
  let xc : Fc.val.obj (op W0.obj) := r.sectionData.val (op W0r)
  have hxc : xc ≠ 0 := hx_r
  -- A framed chart keeping the value nonzero.
  obtain ⟨D, p, hp, g, hy, ⟨e⟩⟩ :=
    exists_framedSchemeChart_sectionRestrict_ne_zero T.X hDM Fc W0.obj xc hxc
  let y : Fc.val.obj (op (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
      AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)) :=
    Stacks.SheafOfModules.ChangeOfRings.sectionRestrict Fc xc g
  have hy' : y ≠ 0 := hy
  have hhall : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : T.X.toSchPseudofunctor.obj S), V.W.objects.prop S x := by
    intro S x
    rw [hwhole]
    trivial
  haveI : IsReduced D :=
    etaleChart_isReduced_of_integralClosedSubstack T V hhall p hp
  obtain ⟨c, hcne, hgen⟩ := exists_frameScalar_existsUnique_smul Fc _ e y hy'
  obtain ⟨U, hq, f, -, hUne, hunit⟩ :=
    exists_isUnit_restrict_of_ne_zero_reducedChart T.X hDM D p hp c hcne
  have hunit' : IsUnit (((TauCeti.SheafOfModules.ringCatSheaf Rc).obj.map f.op).hom c) := hunit
  let Uobj : AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj U.toScheme,
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p, hq⟩
  let mU : Fc.val.obj (op Uobj) := (Fc.val.map f.op).hom y
  have hmUgen : ∀ m : Fc.val.obj (op Uobj),
      ∃! rr : (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj (op Uobj), rr • mU = m :=
    fun m => hgen f hunit' m
  let Uobjr : denseOpenEtaleSubcategory T.X r.denseOpen :=
    ⟨Uobj, denseOpenEtale_mem_of_hom r.denseOpen.val (f ≫ g) W0r.property⟩
  have hmU : mU = r.sectionData.val (op Uobjr) := by
    have hsec : (ConcreteCategory.hom (F.val.map (f ≫ g).op))
        (r.sectionData.val (op W0r)) = r.sectionData.val (op Uobjr) := by
      exact Functor.sections_property r.sectionData (j := op W0r) (j' := op Uobjr)
        ((ObjectProperty.homMk (X := Uobjr) (Y := W0r) (f ≫ g))).op
    change (Fc.val.map f.op).hom ((Fc.val.map g.op).hom xc) = _
    rw [← PresheafOfModules.map_comp_apply, ← op_comp]
    exact hsec
  -- The frame at `U`, and its tensor power frame.
  obtain ⟨isoPow, hisoPow⟩ :=
    nFoldSheafTensorPower_frame_over_of_unitIso Rc Fc _ e n
  let frameU : Fc.val.obj (op Uobj) :=
    (show Fc.val.obj (op Uobj) from
      e.hom.val.app (op (Over.mk f))
        (1 : ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
          AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
            (op (Over.mk f)))))
  let pureFrame : ((TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc (n + 1)).1).val.obj
      (op Uobj) :=
    (TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc (n + 1)).2 (op Uobj)
      (fun _ => frameU)
  let purem : ((TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc (n + 1)).1).val.obj
      (op Uobj) :=
    (TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc (n + 1)).2 (op Uobj)
      (fun _ => mU)
  have hframe_gen : ∀ m : Fc.val.obj (op Uobj),
      ∃! rr : (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj (op Uobj), rr • frameU = m := by
    intro m
    have h1 : e.hom.val.app (op (Over.mk f))
        (1 : ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
          AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
            (op (Over.mk f)))) = frameU := rfl
    have hhom_inv : ∀ x : (Fc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
          AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).val.obj
          (op (Over.mk f)),
        (e.hom.val.app (op (Over.mk f))).hom
          (e.inv.val.app (op (Over.mk f)) x) = x := by
      intro x
      have h : e.inv ≫ e.hom = 𝟙 _ := Iso.inv_hom_id e
      have h2 := congrArg (fun f' : _ ⟶ _ =>
        (f'.val.app (op (Over.mk f))).hom x) h
      exact h2
    have hinv_hom : ∀ y : ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
          AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
          (op (Over.mk f))),
        (e.inv.val.app (op (Over.mk f))).hom
          (e.hom.val.app (op (Over.mk f)) y) = y := by
      intro y
      have h : e.hom ≫ e.inv = 𝟙 _ := Iso.hom_inv_id e
      have h2 := congrArg (fun f' : _ ⟶ _ =>
        (f'.val.app (op (Over.mk f))).hom y) h
      exact h2
    refine ⟨(show (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj (op Uobj) from
      e.inv.val.app (op (Over.mk f)) m), ?_, ?_⟩
    · have hsm := (e.hom.val.app (op (Over.mk f))).hom.map_smul
        (show ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
            AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
            (op (Over.mk f))) from
          e.inv.val.app (op (Over.mk f)) m)
        (1 : ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
            AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
            (op (Over.mk f))))
      rw [h1] at hsm
      have hmul : (show ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
              AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
              (op (Over.mk f))) from
            e.inv.val.app (op (Over.mk f)) m) •
            (1 : ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
              AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
              (op (Over.mk f)))) =
          (show ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
              AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
              (op (Over.mk f))) from
            e.inv.val.app (op (Over.mk f)) m) := by
        rw [smul_eq_mul, mul_one]
      have hcan : (e.hom.val.app (op (Over.mk f))).hom
          ((show ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
                AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
                (op (Over.mk f))) from
              e.inv.val.app (op (Over.mk f)) m) •
            (1 : ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
                AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
                (op (Over.mk f))))) = m :=
        (congrArg (e.hom.val.app (op (Over.mk f))).hom hmul).trans (hhom_inv m)
      exact hsm.symm.trans hcan
    · intro r hr
      have h2 := congrArg (fun z : (Fc.over
          (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
            AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).val.obj
            (op (Over.mk f)) =>
          e.inv.val.app (op (Over.mk f)) z) hr
      rw [← h1] at h2
      have hsm := (e.inv.val.app (op (Over.mk f))).hom.map_smul
        (show ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
            AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
            (op (Over.mk f))) from r)
        (e.hom.val.app (op (Over.mk f))
          (1 : ↑(((TauCeti.SheafOfModules.ringCatSheaf Rc).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
              AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).obj.obj
              (op (Over.mk f)))))
      rw [hinv_hom] at hsm
      exact (mul_one r).symm.trans (hsm.symm.trans h2)
  have hpure_gen : ∀ m : ((TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc
        (n + 1)).1).val.obj (op Uobj),
      ∃! rr : (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj (op Uobj), rr • pureFrame = m := by
    intro m
    have h1 : isoPow.hom.val.app (op (Over.mk f))
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf
          (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
            AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
            (op (Over.mk f)))) = pureFrame := hisoPow _
    have hhom_inv : ∀ x : (((TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc
          (n + 1)).1).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
          AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).val.obj
          (op (Over.mk f)),
        (isoPow.hom.val.app (op (Over.mk f))).hom
          (isoPow.inv.val.app (op (Over.mk f)) x) = x := by
      intro x
      have h : isoPow.inv ≫ isoPow.hom = 𝟙 _ := Iso.inv_hom_id isoPow
      have h2 := congrArg (fun f' : _ ⟶ _ =>
        (f'.val.app (op (Over.mk f))).hom x) h
      exact h2
    have hinv_hom : ∀ y : ↑((TauCeti.SheafOfModules.ringCatSheaf
          (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
            AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
          (op (Over.mk f))),
        (isoPow.inv.val.app (op (Over.mk f))).hom
          (isoPow.hom.val.app (op (Over.mk f)) y) = y := by
      intro y
      have h : isoPow.hom ≫ isoPow.inv = 𝟙 _ := Iso.hom_inv_id isoPow
      have h2 := congrArg (fun f' : _ ⟶ _ =>
        (f'.val.app (op (Over.mk f))).hom y) h
      exact h2
    refine ⟨(show (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj (op Uobj) from
      isoPow.inv.val.app (op (Over.mk f)) m), ?_, ?_⟩
    · have hsm := (isoPow.hom.val.app (op (Over.mk f))).hom.map_smul
        (show ↑((TauCeti.SheafOfModules.ringCatSheaf
            (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
              AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
            (op (Over.mk f))) from
          isoPow.inv.val.app (op (Over.mk f)) m)
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf
            (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
              AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
            (op (Over.mk f))))
      rw [h1] at hsm
      have hmul : (show ↑((TauCeti.SheafOfModules.ringCatSheaf
              (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
                AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
              (op (Over.mk f))) from
            isoPow.inv.val.app (op (Over.mk f)) m) •
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf
              (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
                AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
                (op (Over.mk f)))) =
          (show ↑((TauCeti.SheafOfModules.ringCatSheaf
              (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
                AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
              (op (Over.mk f))) from
            isoPow.inv.val.app (op (Over.mk f)) m) := by
        rw [smul_eq_mul, mul_one]
      have hcan : (isoPow.hom.val.app (op (Over.mk f))).hom
          ((show ↑((TauCeti.SheafOfModules.ringCatSheaf
                (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
                  AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
                  (op (Over.mk f))) from
              isoPow.inv.val.app (op (Over.mk f)) m) •
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf
              (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
                AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
                (op (Over.mk f))))) = m :=
        (congrArg (isoPow.hom.val.app (op (Over.mk f))).hom hmul).trans
          (hhom_inv m)
      exact hsm.symm.trans hcan
    · intro r hr
      have h2 := congrArg (fun z :
          (((TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc
              (n + 1)).1).over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
              AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)).val.obj
              (op (Over.mk f)) =>
          isoPow.inv.val.app (op (Over.mk f)) z) hr
      rw [← h1] at h2
      have hsm := (isoPow.inv.val.app (op (Over.mk f))).hom.map_smul
        (show ↑((TauCeti.SheafOfModules.ringCatSheaf
            (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
              AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
              (op (Over.mk f))) from r)
        (isoPow.hom.val.app (op (Over.mk f))
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf
              (Rc.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
                AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))).obj.obj
                (op (Over.mk f)))))
      rw [hinv_hom] at hsm
      exact (mul_one r).symm.trans (hsm.symm.trans h2)
  obtain ⟨a, hmU_frame⟩ := (hframe_gen mU).exists
  have haunit : IsUnit a := by
    obtain ⟨rr, hrr⟩ := (hmUgen frameU).exists
    have h1 : (rr * a) • frameU = frameU := by
      rw [mul_smul, hmU_frame]
      exact hrr
    have h2 : (1 : (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj (op Uobj)) • frameU = frameU := one_smul _ _
    have h3 : rr * a = 1 := (hframe_gen frameU).unique h1 h2
    have h4 : (a * rr) • mU = mU := by
      rw [mul_smul, hrr]
      exact hmU_frame
    have h5 : (1 : (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj (op Uobj)) • mU = mU :=
      one_smul _ _
    have h6 : a * rr = 1 := (hmUgen mU).unique h4 h5
    exact ⟨⟨a, rr, h6, h3⟩, rfl⟩
  have hnontriv1 : (1 : (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj (op Uobj)) ≠ 0 := by
    have hFsh : Presheaf.IsSheaf (etaleTopology T.X.toSchPseudofunctor)
        (structurePresheaf T.X.toSchPseudofunctor) :=
      EtaleDiffLF.structurePresheaf_isSheaf_commRing T.X hDM
    haveI : IsIso (toSheafify (etaleTopology T.X.toSchPseudofunctor)
        (structurePresheaf T.X.toSchPseudofunctor)) :=
      isIso_toSheafify _ hFsh
    haveI : Nonempty ↥(⊤ : U.toScheme.Opens) := by
      obtain ⟨x⟩ := hUne
      exact ⟨⟨x, trivial⟩⟩
    intro h10
    have h10' : (1 : Rc.obj.obj (op Uobj)) = 0 := h10
    have h1 := congrArg (fun z : Rc.obj.obj (op Uobj) =>
      representedGlobalSectionsEvaluation U.toScheme
        (((inv (toSheafify (etaleTopology T.X.toSchPseudofunctor)
          (structurePresheaf T.X.toSchPseudofunctor))).app (op Uobj)).hom z)) h10'
    have e1 : representedGlobalSectionsEvaluation U.toScheme
        (((inv (toSheafify (etaleTopology T.X.toSchPseudofunctor)
          (structurePresheaf T.X.toSchPseudofunctor))).app (op Uobj)).hom
            (1 : Rc.obj.obj (op Uobj))) = 1 :=
      (congrArg (representedGlobalSectionsEvaluation U.toScheme)
        (map_one _)).trans (map_one _)
    have e0 : representedGlobalSectionsEvaluation U.toScheme
        (((inv (toSheafify (etaleTopology T.X.toSchPseudofunctor)
          (structurePresheaf T.X.toSchPseudofunctor))).app (op Uobj)).hom
            (0 : Rc.obj.obj (op Uobj))) = 0 :=
      (congrArg (representedGlobalSectionsEvaluation U.toScheme)
        (map_zero _)).trans (map_zero _)
    exact one_ne_zero (e1.symm.trans (h1.trans e0))
  haveI : Nontrivial ((TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj (op Uobj)) := nontrivial_of_ne 1 0 hnontriv1
  have hpurem : purem = (a ^ (n + 1)) • pureFrame := by
    have htuple : (fun _ : Fin (n + 1) => mU) = (fun _ => a • frameU) :=
      funext fun _ => hmU_frame.symm
    calc purem =
          (TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc (n + 1)).2 (op Uobj)
            (fun _ => a • frameU) :=
        congrArg
          ((TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc (n + 1)).2 (op Uobj))
          htuple
      _ = (a ^ (n + 1)) • pureFrame :=
        nFoldSheafTensorPower_pureTensor_smul Rc Fc (n + 1) a (fun _ => frameU)
  have hpurem_ne : purem ≠ 0 := by
    intro h0
    have h1 : (a ^ (n + 1)) • pureFrame = 0 := hpurem.symm.trans h0
    have h2 : (0 : (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj (op Uobj)) • pureFrame = 0 := zero_smul _ _
    exact (haunit.pow (n + 1)).ne_zero ((hpure_gen 0).unique h1 h2)
  -- Germ agreement at `U` forces the pure tensor to vanish: contradiction.
  have hUobjB : ∀ (T' : Scheme.{u}) (g' : AlgSpace.ofScheme.obj T' ⟶ Uobj.V)
      (t : T'),
      dmFiniteTypeProperStacks.pointOfScheme T.X T'
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g'.hom) Uobj.v) t ∈ B.val :=
    denseOpenEtale_mem_of_hom B.val (f ≫ g) hW0B
  have hUobjrt : ∀ (T' : Scheme.{u}) (g' : AlgSpace.ofScheme.obj T' ⟶ Uobj.V)
      (t : T'),
      dmFiniteTypeProperStacks.pointOfScheme T.X T'
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g'.hom) Uobj.v) t ∈
        (tensorPowerRepresentative F (n + 1) r).denseOpen.val := by
    intro T' g' t
    rw [tensorPowerRepresentative_denseOpen F (n + 1) r]
    exact Uobjr.property T' g' t
  have h2 : (TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc (n + 1)).2
        (op Uobj) (fun _ => r.sectionData.val (op Uobjr)) = 0 := by
    rw [← tensorPowerRepresentative_sectionData_val_apply F (n + 1) r Uobj
      Uobjr.property hUobjrt]
    exact hagree (op ⟨Uobj, hUobjB⟩)
  have hpure0 : purem = 0 := by
    have htuple : (fun _ : Fin (n + 1) => mU) =
        (fun _ => r.sectionData.val (op Uobjr)) := funext fun _ => hmU
    exact (congrArg
      ((TauCeti.SheafOfModules.nFoldSheafTensorPower Rc Fc (n + 1)).2 (op Uobj))
      htuple).trans h2
  exact hpurem_ne hpure0

end HodgeAtoms.Stack
