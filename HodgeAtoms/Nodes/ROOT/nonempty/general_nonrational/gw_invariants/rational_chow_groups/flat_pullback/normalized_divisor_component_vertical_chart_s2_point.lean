module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step 1 of s2: from the equality of points in `S` over a common field spectrum, build a
point of the closed chart `ZV` over `v` whose explicit D-chart point is `ηD`. -/
@[blueprint "flat_pullback_normalized_divisor_component_vertical_chart_s2_point"]
theorem flat_pullback_normalized_divisor_component_vertical_chart_s2_point
    {B : Scheme.{u}} (S : StackOver B) (D : IntegralClosedSubstack S)
    (V : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack V) S.X)
    (ZV : Scheme.{u}) (jV : ZV ⟶ V)
    (eV : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack ZV).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver S D.W).left q))
    (hCompatV : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack ZV).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver S D.W).left q).app T).toFunctor.obj
              ((eV.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ jV)
    (v : V) (ηD : dmFiniteTypeProperStacks.points D.W.toStack)
    (hη : StackPoints.ofScheme q v =
      stackPointsMap (ClosedSubstack.inclusionOver S D.W).left ηD) :
    ∃ zV : ZV, jV zV = v ∧
      dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV
        (eV.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (ClosedSubstack.inclusionOver S D.W).left q)) zV = ηD := by
  classical
  let incl : StackInGroupoids.Hom D.W.toStack S.X :=
    (ClosedSubstack.inclusionOver S D.W).left
  let F := S.X.toSchPseudofunctor
  let G := D.W.toStack.toSchPseudofunctor
  obtain ⟨⟨LD, hLD, xD⟩, hxD⟩ := Quot.exists_rep ηD
  have hL : StackPoints.ofScheme q v =
      (Quot.mk _ ⟨Spec (V.residueField v),
        ⟨V.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (F.map (V.fromSpecResidueField v).op.toLoc).toFunctor.obj
          ((q.app ⟨op V⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))⟩ : StackPoints S.X) := by
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
  have hR : stackPointsMap incl ηD =
      (Quot.mk _ ⟨LD, hLD, (incl.app ⟨op LD⟩).toFunctor.obj xD⟩ : StackPoints S.X) := by
    rw [← hxD]
    exact stackPointsMap_mk incl LD hLD xD
  have hη' : (Quot.mk _ ⟨Spec (V.residueField v),
        ⟨V.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (F.map (V.fromSpecResidueField v).op.toLoc).toFunctor.obj
          ((q.app ⟨op V⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))⟩ : StackPoints S.X) =
      Quot.mk _ ⟨LD, hLD, (incl.app ⟨op LD⟩).toFunctor.obj xD⟩ :=
    hL.symm.trans (hη.trans hR)
  obtain ⟨L, hLspec, i, j, ⟨α⟩⟩ := stackPoints_exact.mp hη'
  have hLne : Nonempty L := by
    obtain ⟨K, hK, ⟨e⟩⟩ := hLspec
    let _ : Field K := hK.toField
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
    exact ⟨e.inv.base ⟨I, hI.isPrime⟩⟩
  let l₀ : L := Classical.choice hLne
  let aS : L ⟶ V := i ≫ V.fromSpecResidueField v
  have haS : aS l₀ = v := Scheme.fromSpecResidueField_apply v (i l₀)
  let qObjV := (q.app ⟨op V⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)
  let qObjL := (q.app ⟨op L⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (L ⟶ V)) from ⟨⟨aS⟩⟩)
  let xDL := (G.map j.op.toLoc).toFunctor.obj xD
  have iso_incl : (incl.app ⟨op L⟩).toFunctor.obj xDL ≅
      (F.map j.op.toLoc).toFunctor.obj ((incl.app ⟨op LD⟩).toFunctor.obj xD) :=
    ((Cat.Hom.toNatIso (incl.naturality j.op.toLoc)).app xD).symm
  have iso_aS : (F.map i.op.toLoc).toFunctor.obj
        ((F.map (V.fromSpecResidueField v).op.toLoc).toFunctor.obj qObjV) ≅
      (F.map aS.op.toLoc).toFunctor.obj qObjV :=
    ((Cat.Hom.toNatIso (F.mapComp (V.fromSpecResidueField v).op.toLoc i.op.toLoc)).app
      qObjV).symm
  have hpull : (F.map aS.op.toLoc).toFunctor.obj qObjV ≅ qObjL := by
    have nat := (Cat.Hom.toNatIso (q.naturality aS.op.toLoc)).symm.app
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)
    exact nat ≪≫ (q.app ⟨op L⟩).toFunctor.mapIso
      (eqToIso (by
        change ULift.up (Discrete.mk (aS ≫ 𝟙 V)) =
          ULift.up (Discrete.mk aS)
        rw [Category.comp_id]))
  have wIso : (incl.app ⟨op L⟩).toFunctor.obj xDL ≅ qObjL :=
    iso_incl ≪≫ α.symm ≪≫ iso_aS ≪≫ hpull
  let w : Limits.CategoricalPullback (incl.app ⟨op L⟩).toFunctor
      (q.app ⟨op L⟩).toFunctor :=
    ⟨xDL, show ULift.{u + 1} (Discrete (L ⟶ V)) from ⟨⟨aS⟩⟩, wIso⟩
  let φZobj := (eV.inv.app ⟨op L⟩).toFunctor.obj w
  have εIso : (eV.inv.app ⟨op L⟩).toFunctor ⋙ (eV.hom.app ⟨op L⟩).toFunctor ≅
      𝟭 ((TauCeti.Stack.twoFiberProduct.{u + 1, u} incl q).obj ⟨op L⟩) :=
    Cat.Hom.toNatIso
      (Iso.mk (eV.counit.hom.as.app ⟨op L⟩) (eV.counit.inv.as.app ⟨op L⟩)
        (congrArg (fun z => z.as.app ⟨op L⟩) eV.counit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨op L⟩) eV.counit.inv_hom_id))
  have ε : (eV.hom.app ⟨op L⟩).toFunctor.obj φZobj ≅ w := εIso.app w
  have hsnd : (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} incl q).app ⟨op L⟩).toFunctor.obj
        ((eV.hom.app ⟨op L⟩).toFunctor.obj φZobj)).down.as = aS := by
    have hobj := eq_of_hom_schemeFibre
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} incl q).app ⟨op L⟩).toFunctor.mapIso ε).hom
    have hdown := congrArg (fun o => o.down.as) hobj
    exact hdown
  let φZ : L ⟶ ZV := φZobj.down.as
  have hcomp := hCompatV ⟨op L⟩ φZobj
  have hcomp' : aS = φZ ≫ jV := hsnd.symm.trans hcomp
  have hjV : jV (φZ l₀) = v := by
    have happly : aS l₀ = jV (φZ l₀) :=
      congrArg (fun f : L ⟶ V => (f : L → V) l₀) hcomp'
    exact happly.symm.trans haS
  let tchart : StackInGroupoids.Hom (schemeStack ZV) D.W.toStack :=
    eV.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} incl q)
  have ht1 : StackPoints.ofScheme tchart (φZ l₀) =
      StackPoints.ofObj ((tchart.app ⟨op L⟩).toFunctor.obj φZobj) l₀ := by
    have h := (StackPoints.ofObj_app_schemeMap tchart φZ l₀).symm
    exact h
  have hfstIso : (tchart.app ⟨op L⟩).toFunctor.obj φZobj ≅ xDL :=
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} incl q).app ⟨op L⟩).toFunctor.mapIso ε
  have ht2 : StackPoints.ofObj ((tchart.app ⟨op L⟩).toFunctor.obj φZobj) l₀ =
      StackPoints.ofObj xDL l₀ :=
    coarseGenericPoint_eq_of_iso _ _ hfstIso l₀
  have ht3 : StackPoints.ofObj xDL l₀ = ηD := by
    rw [StackPoints.ofObj_eq_quot_mk, ← hxD]
    refine Quot.sound ⟨Spec (L.residueField l₀),
      ⟨L.residueField l₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, L.fromSpecResidueField l₀ ≫ j, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (G.mapId ⟨op (Spec (L.residueField l₀))⟩)).app _ ≪≫
      (Cat.Hom.toNatIso (G.mapComp j.op.toLoc (L.fromSpecResidueField l₀).op.toLoc)).symm.app _
  refine ⟨φZ l₀, hjV, ?_⟩
  rw [dmFiniteTypeProperStacks_pointOfScheme]
  exact ht1.trans (ht2.trans ht3)
