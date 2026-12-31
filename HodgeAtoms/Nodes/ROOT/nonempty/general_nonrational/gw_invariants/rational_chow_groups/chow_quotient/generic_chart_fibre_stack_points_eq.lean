module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Limits

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Every point of `S = U ×_A Spec F` maps to the generic point of `Y` under
both maps (via `a` and via `r`): the two stack points at any point of `S`
agree. -/
@[blueprint "generic_chart_fibre_stack_points_eq"]
theorem genericChartFibre_stackPointsEq {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X) (U A : Scheme.{u}) (s : U ⟶ A)
    (a : StackInGroupoids.Hom (schemeStack U) Y.W.toStack)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (j : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X Y).1.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hdj : DenseRange (Points.map j))
    (hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s ≫ j))))
    (hU : IsReduced U) (hA : IsIntegral A) (hds : IsDominant s)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack)
    (hgen : closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} = Set.univ)
    (φ : Spec (CommRingCat.of F) ⟶ A)
    (hφ : φ (IsLocalRing.closedPoint F) = genericPoint A)
    (hφmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (r.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ j)))) :
    ∀ x : (Limits.pullback s φ : Scheme.{u}),
      StackPoints.ofScheme
          ((HodgeAtoms.schemeStackMap (Limits.pullback.fst s φ)).vcomp a) x =
        StackPoints.ofScheme
          ((HodgeAtoms.schemeStackMap (Limits.pullback.snd s φ)).vcomp r) x := by
  have : IsIntegral A := hA
  have : IsReduced U := hU
  classical
  generalize hselected : selectedCoarseDenseAffineOpen X Y = data at j hco
  obtain ⟨M, π, Asel, jA, hDM, hSep, hFT, hCoarse, hAsel⟩ := data
  obtain ⟨e, he⟩ := coarseMap_pointsHomeomorph_overBase
    (Y.W.toStackOver X) hDM hSep hFT M.left π.left hCoarse
  let e : StackPoints Y.W.toStack ≃ₜ StackPoints (ofAlgSpace M.left) := e
  have he : ∀ b : StackFieldPoint Y.W.toStack.toSchPseudofunctor,
      e (Quot.mk _ b) = (Quot.mk _ ⟨b.S, b.isSpecOfField,
        (π.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩ : StackPoints (ofAlgSpace M.left)) := he
  obtain ⟨q, hq⟩ := points_space_agreement_homeomorph M.left
  let q : Points M.left.obj ≃ₜ StackPoints (ofAlgSpace M.left) := q
  have hq : ∀ b : FieldPoint M.left.obj,
      q (Points.mk b) = (Quot.mk _ ⟨b.S, b.isSpecOfField,
        ULift.up (Discrete.mk b.x)⟩ : StackPoints (ofAlgSpace M.left)) := hq
  have hpoint (x : U) :
      e (StackPoints.ofScheme (X := Y.W.toStack) a x) = q (Points.map j (schemePoint A (s x))) := by
    obtain ⟨m⟩ := hco
    rw [StackPoints.ofScheme_eq_ofObj a x, StackPoints.ofObj_eq_quot_mk, he]
    rw [← schemePoint_map s x, ← pointsMap_comp, schemePoint_eq, Points.map_mk, hq]
    apply Quot.sound
    refine ⟨Spec (U.residueField x),
      ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    apply ((ofAlgSpace M.left).toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
    let idU : (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) := ⟨⟨𝟙 U⟩⟩
    let c := U.fromSpecResidueField x
    let z : (schemeStack U).toSchPseudofunctor.obj (.mk (op (Spec (U.residueField x)))) :=
      ⟨⟨c⟩⟩
    have hz : ((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idU = z := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) _).injective
      exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
        (P := yoneda.obj U) c.op.toLoc idU).trans (Category.comp_id c)
    let en := (Cat.Hom.toNatIso (a.naturality c.op.toLoc)).app idU
    let em := asIso ((m.app (.mk (op (Spec (U.residueField x))))).toNatTrans.app z)
    exact (π.left.app _).toFunctor.mapIso (en.symm ≪≫
      (a.app _).toFunctor.mapIso (eqToIso hz)) ≪≫ em
  have hgenA : IsGenericPoint (schemePoint A (genericPoint A)) Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro p
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    obtain ⟨b, rfl⟩ := Points.exists_rep p
    obtain ⟨l⟩ := (isSpecOfField_subsingleton b.isSpecOfField).2
    let f : b.S ⟶ A := b.x
    have hb : Points.mk b = schemePoint A (f l) := by
      rw [← schemePoint_map f l, schemePoint_eq, Points.map_mk]
      exact Points.sound ⟨Spec (b.S.residueField l),
        ⟨b.S.residueField l, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        b.S.fromSpecResidueField l, 𝟙 _, by simp [f]⟩
    rw [hb]
    rw [specializes_iff_forall_open]
    intro O hO hx
    have hopen : IsOpen (schemePoint A ⁻¹' O) := by
      have h := isOpen_iSup_iff.mp (isOpen_iSup_iff.mp hO A) (𝟙 (yoneda.obj A))
      rw [isOpen_coinduced] at h
      have hid : (fun y => Points.map (𝟙 (yoneda.obj A)) (schemePoint A y)) =
          schemePoint A := funext fun y => pointsMap_id _ _
      rwa [hid] at h
    exact ((genericPoint_spec A).specializes (Set.mem_univ (f l))).mem_open hopen hx
  have hgenM : IsGenericPoint (Points.map j (schemePoint A (genericPoint A))) Set.univ := by
    have hg := hgenA.image (pointsMap_continuous j)
    rwa [Set.image_univ, hdj.closure_eq] at hg
  have hgstack (x : U) (hsx : s x = genericPoint A) :
      IsGenericPoint (StackPoints.ofScheme (X := Y.W.toStack) a x) Set.univ := by
    have hqgen := hgenM.image q.continuous
    rw [Set.image_univ, q.surjective.range_eq, closure_univ] at hqgen
    have hegen := hqgen.image e.symm.continuous
    rw [Set.image_univ, e.symm.surjective.range_eq, closure_univ] at hegen
    have hp : e.symm (q (Points.map j (schemePoint A (genericPoint A)))) =
        StackPoints.ofScheme (X := Y.W.toStack) a x := by
      apply e.injective
      rw [e.apply_symm_apply, hpoint, hsx]
    exact hp ▸ hegen
  intro x
  have hpt : Limits.pullback.snd s φ x = IsLocalRing.closedPoint F :=
    Subsingleton.elim _ _
  have hsx : s (Limits.pullback.fst s φ x) = genericPoint A := by
    have hc := congrArg (fun g : Limits.pullback s φ ⟶ A => g x)
      (Limits.pullback.condition (f := s) (g := φ))
    simp only [Scheme.Hom.comp_apply] at hc
    exact hc.trans ((congrArg φ hpt).trans hφ)
  have hgenr : IsGenericPoint
      (StackPoints.ofScheme (X := Y.W.toStack) r (Limits.pullback.snd s φ x))
      Set.univ := by
    rw [hpt]
    exact hgen
  rw [HodgeAtoms.schemeStackMap_def, HodgeAtoms.schemeStackMap_def]
  exact (StackPoints.ofScheme_precomp a (Limits.pullback.fst s φ) x).trans
    ((stackPoints_generic_eq_qs_base (Y.W.toStackOver X) ⟨hDM, hSep, hFT⟩
      _ _ (hgstack _ hsx) hgenr).trans
      (StackPoints.ofScheme_precomp r (Limits.pullback.snd s φ) x).symm)

end HodgeAtoms.Stack
