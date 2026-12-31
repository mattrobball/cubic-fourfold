module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_coarse_factorisation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_finrank_aut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_point_aut_card_eq
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import TauCeti.CategoryTheory.Aut.Basic
import Mathlib.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Given the finite etale surjective scheme `T` representing the fibre of
`a` over the generic point `r` over `U ×_A Spec F`, its rank at every point
is the generic stabilizer order `e(Y)`: base change to an algebraic closure
of the residue field at the point turns the fibre into a torsor under the
automorphism group of the geometric generic point, whose cardinality is
`e(Y)` by the defining property of the generic stabilizer order. -/
@[blueprint "generic_chart_fibre_finrank"]
theorem genericChartFibre_finrank_eq {K : Type u} [Field K]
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
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ j))))
    (R : SpaceRep a r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
    (k : T ⟶ Limits.pullback s φ)
    (_hkfst : yoneda.preimage (e.hom ≫ R.toSource) = k ≫ Limits.pullback.fst s φ)
    (_hksnd : yoneda.preimage (e.hom ≫ R.toBase) = k ≫ Limits.pullback.snd s φ)
    (hkEt : Etale k) (hkSurj : Surjective k) (hkFin : IsFinite k) :
    ∀ y, k.finrank y = genericStabilizerOrder X Y := by
  classical
  intro y
  set Ω := AlgebraicClosure ↥((Limits.pullback s φ).residueField y) with hΩdef
  letI : Field Ω := inferInstance
  letI : IsAlgClosed Ω := inferInstance
  let π : Spec (CommRingCat.of Ω) ⟶ Limits.pullback s φ :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥((Limits.pullback s φ).residueField y) Ω)) ≫
      (Limits.pullback s φ).fromSpecResidueField y
  have hπ : π (IsLocalRing.closedPoint Ω) = y :=
    Scheme.fromSpecResidueField_apply y _
  set ψ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of F) :=
    π ≫ Limits.pullback.snd s φ with hψ
  set x0 := (r.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj
    ((Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of F)))).symm
      (𝟙 (Spec (CommRingCat.of F)))) with hx0
  set w := ((Y.W.toStack.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.obj x0) with hw
  have hB := genericChartFibre_finrank_eq_autCard Y U A s a F r φ R T e k _hkfst _hksnd
    hkEt hkSurj hkFin Ω π y hπ
  have hiso : ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
        (op (Spec (CommRingCat.of Ω)))).symm ψ)) ≅ w := by
    have hP : ((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map
        ψ.op.toLoc).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of F)))).symm
          (𝟙 (Spec (CommRingCat.of F)))) =
        (Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of Ω)))).symm (𝟙 _ ≫ ψ) :=
      rfl
    have hnat := (Cat.Hom.toNatIso (r.naturality ψ.op.toLoc)).app
      ((Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of F)))).symm
        (𝟙 (Spec (CommRingCat.of F))))
    have hnat' : ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map
          ψ.op.toLoc).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of F)))).symm
            (𝟙 (Spec (CommRingCat.of F)))))) ≅
        ((Y.W.toStack.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.obj
          ((r.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of F)))).symm
              (𝟙 (Spec (CommRingCat.of F)))))) := hnat
    rw [hP] at hnat'
    rw [hw, hx0]
    simpa using hnat'
  have hgenw : closure {StackPoints.ofObj w (IsLocalRing.closedPoint Ω)} = Set.univ := by
    have h1 : StackPoints.ofObj w (IsLocalRing.closedPoint Ω) =
        StackPoints.ofObj ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
            (op (Spec (CommRingCat.of Ω)))).symm ψ)) (IsLocalRing.closedPoint Ω) :=
      coarseGenericPoint_eq_of_iso _ _ hiso.symm _
    have h2 : ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
            (op (Spec (CommRingCat.of Ω)))).symm ψ)) =
        (((schemeStackMap ψ).vcomp r).app
          ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω)))
            from ⟨⟨𝟙 _⟩⟩) := by
      have h3 : ((schemeStackMap ψ).app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of Ω)))
              (op (Spec (CommRingCat.of Ω)))).symm (𝟙 (Spec (CommRingCat.of Ω)))) =
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
            (op (Spec (CommRingCat.of Ω)))).symm ψ :=
        (schemeStackMap_app_obj_point ψ (ψ := 𝟙 (Spec (CommRingCat.of Ω)))).trans
          (congrArg ((Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj (Spec (CommRingCat.of F)))
            (op (Spec (CommRingCat.of Ω)))).symm) (Category.id_comp ψ))
      show (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj _ =
        (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          (((schemeStackMap ψ).app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω)))
              from ⟨⟨𝟙 _⟩⟩))
      rw [show (show ULift.{u + 1}
            (Discrete (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω))) from ⟨⟨𝟙 _⟩⟩) =
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of Ω)))
            (op (Spec (CommRingCat.of Ω)))).symm (𝟙 (Spec (CommRingCat.of Ω))) from rfl, h3]
    have hψpt : ψ (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint F :=
      Subsingleton.elim _ _
    have h4 : StackPoints.ofObj
          ((((schemeStackMap ψ).vcomp r).app
            ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω)))
              from ⟨⟨𝟙 _⟩⟩)) (IsLocalRing.closedPoint Ω) =
        StackPoints.ofScheme ((schemeStackMap ψ).vcomp r) (IsLocalRing.closedPoint Ω) :=
      (StackPoints.ofScheme_eq_ofObj _ _).symm
    have h5 : StackPoints.ofScheme ((schemeStackMap ψ).vcomp r)
          (IsLocalRing.closedPoint Ω) =
        StackPoints.ofScheme r (ψ (IsLocalRing.closedPoint Ω)) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact StackPoints.ofScheme_precomp r ψ _
    rw [h1, h2, h4, h5, hψpt]
    exact hgen
  rw [hψ] at hiso
  obtain ⟨-, hA⟩ := genericPoint_aut_card_eq Y Ω w hgenw
  rw [hB]
  exact (Iso.natCard_aut_eq hiso).trans hA

end HodgeAtoms.Stack
