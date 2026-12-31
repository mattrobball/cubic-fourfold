module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_field_lift
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- After a field extension, a field point of a stack with a finite flat surjective presentation lifts to the presentation and its image in an algebraic space lifts to a given chart. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_lifted_point"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_liftedPoint
    (W : StackInGroupoids.{u})
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (κ : Scheme.{u}) (hκ : IsSpecOfField κ)
    (xκ : W.toSchPseudofunctor.obj ⟨op κ⟩)
    (VA : Scheme.{u})
    (a : yoneda.obj VA ⟶ A.obj)
    (hr : Points.mk ⟨κ, hκ,
        pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)⟩ ∈ Set.range (Points.map a)) :
    ∃ (κ' : Scheme.{u}) (_hκ' : IsSpecOfField κ') (r : κ' ⟶ κ) (j : κ' ⟶ VA) (p : κ' ⟶ V),
      pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ)) = a.app (op κ') j ∧
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)).vcomp v).app ⟨op κ'⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 κ'))) ≅
          (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ) := by
  classical
  -- The test morphism `h_κ → W` attached to `xκ`.
  let t : (schemeStack κ).toSchPseudofunctor.StrongTrans W.toSchPseudofunctor :=
    pointTrans W.toSchPseudofunctor κ xκ
  obtain ⟨R, ⟨Z, e, p, hep, hfin, hflat, hlfp, hpSurj⟩⟩ := hv.2.2 κ t
  obtain ⟨sκ⟩ := (isSpecOfField_subsingleton hκ).2
  obtain ⟨z0, hz0⟩ := hpSurj.surj sκ
  obtain ⟨κ1, hκ1, r1, ℓ1, hℓ1⟩ :=
    exists_fieldPoint_lift hκ (𝟙 κ) z0 ⟨sκ, by simpa using hz0⟩
  have hr1eq : ℓ1 ≫ p = r1 := by simpa using hℓ1
  let q1 : R.space.obj (op κ1) := e.hom.app (op κ1) ℓ1
  let obj1 := R.objOf q1
  let pv : κ1 ⟶ V := R.toSource.app (op κ1) q1
  have hpv : pt (yoneda.obj V) obj1.fst = pv := by
    exact (R.toSource_app (op κ1) q1).symm
  have hbase1 : pt (yoneda.obj κ) obj1.snd = r1 := by
    have h1 := R.toBase_app (op κ1) q1
    have h2 : R.toBase.app (op κ1) q1 = r1 := by
      have h4 : (e.hom ≫ R.toBase).app (op κ1) ℓ1 = (yoneda.map p).app (op κ1) ℓ1 := by
        rw [hep]
      have h3 : R.toBase.app (op κ1) q1 = ℓ1 ≫ p := by simpa using h4
      rw [h3, hr1eq]
    rw [h2] at h1
    exact h1.symm
  -- The `VA` field point and its common refinement with `κ` in `A`.
  obtain ⟨ptVA, hptVA⟩ := hr
  obtain ⟨aVA, haVA⟩ := Points.exists_rep ptVA
  have hEq : Points.map a (Points.mk aVA) =
      Points.mk ⟨κ, hκ, pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)⟩ := by
    rw [haVA]
    exact hptVA
  rw [Points.map_mk] at hEq
  obtain ⟨M, hM, iM, kM, hMagg⟩ := (points_mk_eq_iff).1 hEq
  have hMpt : pt A.obj ((h.app ⟨op M⟩).toFunctor.obj
        ((W.toSchPseudofunctor.map kM.op.toLoc).toFunctor.obj xκ)) =
      a.app (op M) (iM ≫ aVA.x) := by
    have hnat := hom_eq A.obj ((Cat.Hom.toNatIso (h.naturality kM.op.toLoc)).app xκ).hom
    have hnat2 : pt A.obj ((h.app ⟨op M⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map kM.op.toLoc).toFunctor.obj xκ)) =
        A.obj.map kM.op (pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)) :=
      hnat.trans (pt_map (F := A.obj) (g := kM) (M := (h.app ⟨op κ⟩).toFunctor.obj xκ))
    have haexp : a.app (op M) (iM ≫ aVA.x) =
        A.obj.map kM.op (pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)) := by
      calc a.app (op M) (iM ≫ aVA.x)
          = A.obj.map iM.op (a.app (op aVA.S) aVA.x) := by
            have hnat_a := a.naturality_apply iM.op aVA.x
            simpa using hnat_a
        _ = A.obj.map kM.op (pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)) := hMagg
    rw [haexp]
    exact hnat2
  -- Common refinement of `κ1` and `M` over `κ`.
  obtain ⟨s1⟩ := (isSpecOfField_subsingleton hκ1).2
  obtain ⟨sM⟩ := (isSpecOfField_subsingleton hM).2
  have hsκ : Subsingleton κ := (isSpecOfField_subsingleton hκ).1
  obtain ⟨κ', hκ', u2, u1, hu⟩ :=
    exists_fieldPoint_lift (a := r1) hM kM s1 ⟨sM, Subsingleton.elim _ _⟩
  -- `hu : u1 ≫ r1 = u2 ≫ kM`
  let r : κ' ⟶ κ := u1 ≫ r1
  let jfin : κ' ⟶ VA := u2 ≫ iM ≫ aVA.x
  let pfin : κ' ⟶ V := u1 ≫ pv
  have hpt_res : ∀ {S : Scheme.{u}} (f : S ⟶ κ),
      pt A.obj ((h.app ⟨op S⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xκ)) =
        A.obj.map f.op (pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)) := by
    intro S f
    have hnat := hom_eq A.obj ((Cat.Hom.toNatIso (h.naturality f.op.toLoc)).app xκ).hom
    exact hnat.trans (pt_map (F := A.obj) (g := f) (M := (h.app ⟨op κ⟩).toFunctor.obj xκ))
  have hApt : pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj
        ((W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ)) =
      a.app (op κ') jfin := by
    have hr_eq : r = u2 ≫ kM := hu
    have step1 : pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ)) =
        A.obj.map u2.op (a.app (op M) (iM ≫ aVA.x)) := by
      rw [hpt_res r, hr_eq]
      have e1 : A.obj.map (u2 ≫ kM).op (pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)) =
          A.obj.map u2.op (A.obj.map kM.op (pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ))) := by
        simp [op_comp]
      rw [e1, ← hpt_res kM, hMpt]
    rw [step1]
    have hnat_a := a.naturality_apply u2.op
      (show M ⟶ VA from iM ≫ (aVA.x : aVA.S ⟶ VA))
    rw [← hnat_a]
    simp only [yoneda_obj_map, Quiver.Hom.unop_op]
    have hassoc : u2 ≫ (iM ≫ (aVA.x : aVA.S ⟶ VA)) =
        (u2 ≫ iM) ≫ (aVA.x : aVA.S ⟶ VA) :=
      (Category.assoc u2 iM (aVA.x : aVA.S ⟶ VA)).symm
    exact congrArg (a.app (op κ')) hassoc
  have hiso : Nonempty
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pfin)).vcomp v).app ⟨op κ'⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 κ'))) ≅
        (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ) := by
    let canonV : (schemeStack V).toSchPseudofunctor.obj ⟨op κ'⟩ :=
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pfin)).app ⟨op κ'⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 κ')))
    let restrF : (schemeStack V).toSchPseudofunctor.obj ⟨op κ'⟩ :=
      ((schemeStack V).toSchPseudofunctor.map u1.op.toLoc).toFunctor.obj obj1.fst
    let canonκ : (schemeStack κ).toSchPseudofunctor.obj ⟨op κ'⟩ :=
      ULift.up (Discrete.mk r)
    let restrS : (schemeStack κ).toSchPseudofunctor.obj ⟨op κ'⟩ :=
      ((schemeStack κ).toSchPseudofunctor.map u1.op.toLoc).toFunctor.obj obj1.snd
    have hpt_canonV : pt (yoneda.obj V) canonV = pfin := by
      show (𝟙 κ') ≫ pfin = pfin
      exact Category.id_comp pfin
    have hpt_restrF : pt (yoneda.obj V) restrF = pfin := by
      have hpm := pt_map (F := yoneda.obj V) u1 obj1.fst
      rw [hpv] at hpm
      exact hpm
    have hpt_canonκ : pt (yoneda.obj κ) canonκ = r := rfl
    have hpt_restrS : pt (yoneda.obj κ) restrS = r := by
      have hpm := pt_map (F := yoneda.obj κ) u1 obj1.snd
      rw [hbase1] at hpm
      exact hpm
    have htcanon : ((t.app ⟨op κ'⟩).toFunctor.obj canonκ) =
        (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ := rfl
    refine ⟨?_⟩
    calc ((v.app ⟨op κ'⟩).toFunctor.obj canonV)
        ≅ ((v.app ⟨op κ'⟩).toFunctor.obj restrF) :=
          (v.app ⟨op κ'⟩).toFunctor.mapIso
            (CategoryTheory.Pseudofunctor.ofPresheaf.isoMk (hpt_canonV.trans hpt_restrF.symm))
      _ ≅ (W.toSchPseudofunctor.map u1.op.toLoc).toFunctor.obj
            ((v.app ⟨op κ1⟩).toFunctor.obj obj1.fst) :=
          ((Cat.Hom.toNatIso (v.naturality u1.op.toLoc)).app obj1.fst)
      _ ≅ (W.toSchPseudofunctor.map u1.op.toLoc).toFunctor.obj
            ((t.app ⟨op κ1⟩).toFunctor.obj obj1.snd) :=
          ((W.toSchPseudofunctor.map u1.op.toLoc).toFunctor.mapIso obj1.iso)
      _ ≅ ((t.app ⟨op κ'⟩).toFunctor.obj restrS) :=
          ((Cat.Hom.toNatIso (t.naturality u1.op.toLoc)).app obj1.snd).symm
      _ ≅ ((t.app ⟨op κ'⟩).toFunctor.obj canonκ) :=
          (t.app ⟨op κ'⟩).toFunctor.mapIso
            (CategoryTheory.Pseudofunctor.ofPresheaf.isoMk (hpt_restrS.trans hpt_canonκ.symm))
      _ ≅ (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ := eqToIso htcanon
  exact ⟨κ', hκ', r, jfin, pfin, hApt, hiso⟩

end HodgeAtoms.Stack
