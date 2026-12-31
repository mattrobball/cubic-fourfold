module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The rank of the finite etale surjective representing morphism `k` at a point
`y` equals the cardinality of the automorphism group of the geometric point of
`Y` obtained from `r` pulled back along `π ≫ Limits.pullback.snd s φ` (the
second projection, then `r`; `φ` is not part of this composite): pulling back
to `Spec Ω` for `Ω` algebraically closed turns the fibre into a torsor under
that automorphism group. -/
@[blueprint "generic_chart_fibre_finrank_aut"]
theorem genericChartFibre_finrank_eq_autCard {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X) (U A : Scheme.{u}) (s : U ⟶ A)
    (a : StackInGroupoids.Hom (schemeStack U) Y.W.toStack)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack)
    (φ : Spec (CommRingCat.of F) ⟶ A)
    (R : SpaceRep a r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
    (k : T ⟶ Limits.pullback s φ)
    (hkfst : yoneda.preimage (e.hom ≫ R.toSource) = k ≫ Limits.pullback.fst s φ)
    (hksnd : yoneda.preimage (e.hom ≫ R.toBase) = k ≫ Limits.pullback.snd s φ)
    (hkEt : Etale k) (hkSurj : Surjective k) (hkFin : IsFinite k)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (π : Spec (CommRingCat.of Ω) ⟶ Limits.pullback s φ)
    (y : ↥(Limits.pullback s φ)) (hπ : π (IsLocalRing.closedPoint Ω) = y) :
    k.finrank y = Nat.card (Aut ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
        (op (Spec (CommRingCat.of Ω)))).symm (π ≫ Limits.pullback.snd s φ)))) := by
  classical
  haveI : Etale k := hkEt
  haveI : IsFinite k := hkFin
  haveI : Surjective k := hkSurj
  set uΩ : Spec (CommRingCat.of Ω) ⟶ U := π ≫ Limits.pullback.fst s φ with huΩ
  set ψ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of F) :=
    π ≫ Limits.pullback.snd s φ with hψ
  set aobj := (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
    ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
      (op (Spec (CommRingCat.of Ω)))).symm uΩ) with haobj
  set robj := (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
    ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
      (op (Spec (CommRingCat.of Ω)))).symm ψ) with hrobj
  have hfinrank : (Limits.pullback.snd k π).finrank (IsLocalRing.closedPoint Ω) =
      k.finrank y :=
    (Scheme.Hom.finrank_pullback_snd k π (IsLocalRing.closedPoint Ω)).trans
      (congrArg k.finrank hπ)
  have hcard : Nat.card (CategoryTheory.MonoidalCategoryStruct.tensorUnit
        (Over (Spec (CommRingCat.of Ω))) ⟶
      Over.mk (Limits.pullback.snd k π)) = k.finrank y :=
    (Scheme.Hom.natCard_eq_finrank_of_etale (Limits.pullback.snd k π)
      (IsLocalRing.closedPoint Ω)).trans hfinrank
  have hpos : 0 < k.finrank y := by
    obtain ⟨t, ht⟩ := (AlgebraicGeometry.surjective_iff k).mp hkSurj y
    have h1 := Scheme.Hom.one_le_finrank_map k t
    rw [ht] at h1
    exact h1
  -- Sections of the pullback over `Spec Ω` are points of `T` over `π`.
  have e1 : (CategoryTheory.MonoidalCategoryStruct.tensorUnit
        (Over (Spec (CommRingCat.of Ω))) ⟶ Over.mk (Limits.pullback.snd k π)) ≃
      {τ : Spec (CommRingCat.of Ω) ⟶ T // τ ≫ k = π} := by
    refine ⟨fun h => ⟨h.left ≫ Limits.pullback.fst k π, ?_⟩,
      fun τ => Over.homMk (Limits.pullback.lift τ.1 (𝟙 (Spec (CommRingCat.of Ω)))
        (τ.2.trans (Category.id_comp π).symm))
        (Limits.pullback.lift_snd τ.1 (𝟙 (Spec (CommRingCat.of Ω))) _), ?_, ?_⟩
    · have hw : h.left ≫ Limits.pullback.snd k π = 𝟙 (Spec (CommRingCat.of Ω)) := h.w
      calc (h.left ≫ Limits.pullback.fst k π) ≫ k
          = h.left ≫ (Limits.pullback.fst k π ≫ k) := Category.assoc _ _ _
        _ = h.left ≫ (Limits.pullback.snd k π ≫ π) :=
            congrArg _ (Limits.pullback.condition)
        _ = π := by rw [← Category.assoc, hw]; exact Category.id_comp π
    · intro h
      have hw : h.left ≫ Limits.pullback.snd k π = 𝟙 (Spec (CommRingCat.of Ω)) := h.w
      ext
      show Limits.pullback.lift (h.left ≫ Limits.pullback.fst k π) _ _ = h.left
      apply Limits.pullback.hom_ext
      · simp [Limits.pullback.lift_fst]
      · simp [Limits.pullback.lift_snd, hw]
    · intro τ
      apply Subtype.ext
      simp [Limits.pullback.lift_fst]
  -- Points of the representing space over `Spec Ω` lying over `π` have the
  -- prescribed source and base components.
  have hK1 : ∀ τ : {τ : Spec (CommRingCat.of Ω) ⟶ T // τ ≫ k = π},
      (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).fst =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
          (op (Spec (CommRingCat.of Ω)))).symm uΩ ∧
      (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).snd =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
          (op (Spec (CommRingCat.of Ω)))).symm ψ := by
    intro τ
    constructor
    · apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
        (op (Spec (CommRingCat.of Ω)))).injective
      rw [Equiv.apply_symm_apply, SpaceRep.objOf_eq, ← SpaceRep.toSource_app]
      have h1 : (e.hom ≫ R.toSource).app (op (Spec (CommRingCat.of Ω))) τ.1 =
          τ.1 ≫ (k ≫ Limits.pullback.fst s φ) := by
        rw [← yoneda.map_preimage (e.hom ≫ R.toSource), hkfst]
        rfl
      rw [show R.toSource.app (op (Spec (CommRingCat.of Ω)))
          (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1) =
          (e.hom ≫ R.toSource).app (op (Spec (CommRingCat.of Ω))) τ.1 from rfl, h1,
        ← Category.assoc, τ.2]
    · apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
        (op (Spec (CommRingCat.of Ω)))).injective
      rw [Equiv.apply_symm_apply, ← SpaceRep.toBase_app]
      have h1 : (e.hom ≫ R.toBase).app (op (Spec (CommRingCat.of Ω))) τ.1 =
          τ.1 ≫ (k ≫ Limits.pullback.snd s φ) := by
        rw [← yoneda.map_preimage (e.hom ≫ R.toBase), hksnd]
        rfl
      rw [show R.toBase.app (op (Spec (CommRingCat.of Ω)))
          (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1) =
          (e.hom ≫ R.toBase).app (op (Spec (CommRingCat.of Ω))) τ.1 from rfl, h1,
        ← Category.assoc, τ.2]
  -- Points of the representing space attached to an isomorphism have the
  -- prescribed source and base components.
  have hK2 : ∀ θ : aobj ≅ robj,
      R.toSource.app (op (Spec (CommRingCat.of Ω)))
          (R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
            (op (Spec (CommRingCat.of Ω)))).symm uΩ,
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
            (op (Spec (CommRingCat.of Ω)))).symm ψ, θ⟩) = uΩ ∧
      R.toBase.app (op (Spec (CommRingCat.of Ω)))
          (R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
            (op (Spec (CommRingCat.of Ω)))).symm uΩ,
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
            (op (Spec (CommRingCat.of Ω)))).symm ψ, θ⟩) = ψ := by
    intro θ
    obtain ⟨ε⟩ := (R.pointOf_eq_iff).mp (SpaceRep.pointOf_objOf R
      (R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
        (op (Spec (CommRingCat.of Ω)))).symm uΩ,
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
          (op (Spec (CommRingCat.of Ω)))).symm ψ, θ⟩))
    constructor
    · rw [SpaceRep.toSource_app]
      exact (hom_eq (yoneda.obj U) ε.hom.fst).trans (Equiv.apply_symm_apply _ _)
    · rw [SpaceRep.toBase_app]
      exact (hom_eq (yoneda.obj (Spec (CommRingCat.of F))) ε.hom.snd).trans
        (Equiv.apply_symm_apply _ _)
  -- The point of `T` attached to a point of the representing space.
  have hK3 : ∀ x : R.space.obj (op (Spec (CommRingCat.of Ω))),
      e.hom.app (op (Spec (CommRingCat.of Ω)))
        (yoneda.preimage (yonedaEquiv.symm x ≫ e.inv)) = x := by
    intro x
    apply Equiv.injective yonedaEquiv.symm
    calc yonedaEquiv.symm (e.hom.app (op (Spec (CommRingCat.of Ω)))
          (yoneda.preimage (yonedaEquiv.symm x ≫ e.inv)))
        = yoneda.map (yoneda.preimage (yonedaEquiv.symm x ≫ e.inv)) ≫ e.hom := by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl
      _ = (yonedaEquiv.symm x ≫ e.inv) ≫ e.hom := by rw [yoneda.map_preimage]
      _ = yonedaEquiv.symm x := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hK4 : ∀ τ : Spec (CommRingCat.of Ω) ⟶ T,
      yoneda.preimage (yonedaEquiv.symm (e.hom.app (op (Spec (CommRingCat.of Ω))) τ) ≫
        e.inv) = τ := by
    intro τ
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    show e.inv.app (op (Spec (CommRingCat.of Ω)))
        (e.hom.app (op (Spec (CommRingCat.of Ω))) τ) = τ
    show (e.hom ≫ e.inv).app (op (Spec (CommRingCat.of Ω))) τ = τ
    simp [Iso.hom_inv_id]
  -- The point of `T` attached to an isomorphism, as an element over `π`.
  set τOfθ : (aobj ≅ robj) → {τ : Spec (CommRingCat.of Ω) ⟶ T // τ ≫ k = π} :=
    fun θ => ⟨yoneda.preimage (yonedaEquiv.symm (R.pointOf
      ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
        (op (Spec (CommRingCat.of Ω)))).symm uΩ,
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
        (op (Spec (CommRingCat.of Ω)))).symm ψ, θ⟩) ≫ e.inv), by
      apply Limits.pullback.hom_ext
      · apply yoneda.map_injective
        calc yoneda.map (yoneda.preimage (yonedaEquiv.symm (R.pointOf
              ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
                (op (Spec (CommRingCat.of Ω)))).symm uΩ,
              (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
                (op (Spec (CommRingCat.of Ω)))).symm ψ, θ⟩) ≫ e.inv) ≫ k ≫
              Limits.pullback.fst s φ)
            = yonedaEquiv.symm (R.pointOf
              ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
                (op (Spec (CommRingCat.of Ω)))).symm uΩ,
              (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
                (op (Spec (CommRingCat.of Ω)))).symm ψ, θ⟩) ≫ R.toSource := by
              rw [yoneda.map_comp, yoneda.map_preimage, ← hkfst, yoneda.map_preimage,
                Category.assoc, Iso.inv_hom_id_assoc]
          _ = yoneda.map uΩ := by
              apply yonedaEquiv.injective
              rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
              exact (hK2 θ).1
          _ = yoneda.map (π ≫ Limits.pullback.fst s φ) := by rw [huΩ]
      · apply yoneda.map_injective
        calc yoneda.map (yoneda.preimage (yonedaEquiv.symm (R.pointOf
              ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
                (op (Spec (CommRingCat.of Ω)))).symm uΩ,
              (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
                (op (Spec (CommRingCat.of Ω)))).symm ψ, θ⟩) ≫ e.inv) ≫ k ≫
              Limits.pullback.snd s φ)
            = yonedaEquiv.symm (R.pointOf
              ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
                (op (Spec (CommRingCat.of Ω)))).symm uΩ,
              (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
                (op (Spec (CommRingCat.of Ω)))).symm ψ, θ⟩) ≫ R.toBase := by
              rw [yoneda.map_comp, yoneda.map_preimage, ← hksnd, yoneda.map_preimage,
                Category.assoc, Iso.inv_hom_id_assoc]
          _ = yoneda.map ψ := by
              apply yonedaEquiv.injective
              rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
              exact (hK2 θ).2
          _ = yoneda.map (π ≫ Limits.pullback.snd s φ) := by rw [hψ]⟩ with hτOfθ
  -- The isomorphism attached to a point whose representing-space point is the
  -- point of `θ` is `θ` itself.
  have hleft : ∀ (θ : aobj ≅ robj) (τ : {τ : Spec (CommRingCat.of Ω) ⟶ T // τ ≫ k = π}),
      e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1 =
        R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
          (op (Spec (CommRingCat.of Ω)))).symm uΩ,
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
          (op (Spec (CommRingCat.of Ω)))).symm ψ, θ⟩ →
      ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
          (eqToIso (hK1 τ).1)).symm ≪≫
        (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
        ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
          (eqToIso (hK1 τ).2)) = θ := by
    intro θ τ hx
    set xθ := R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
      (op (Spec (CommRingCat.of Ω)))).symm uΩ,
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
        (op (Spec (CommRingCat.of Ω)))).symm ψ, θ⟩ with hxθdef
    obtain ⟨ε⟩ := (R.pointOf_eq_iff).mp (SpaceRep.pointOf_objOf R xθ)
    have hf' : (R.objOf xθ).fst =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
          (op (Spec (CommRingCat.of Ω)))).symm uΩ := by
      rw [← hx]
      exact (hK1 τ).1
    have hs' : (R.objOf xθ).snd =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
          (op (Spec (CommRingCat.of Ω)))).symm ψ := by
      rw [← hx]
      exact (hK1 τ).2
    haveI : Subsingleton ((R.objOf xθ).fst ⟶
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
          (op (Spec (CommRingCat.of Ω)))).symm uΩ) :=
      inferInstanceAs (Subsingleton
        ((show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ U)) from
            (R.objOf xθ).fst).down ⟶
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ U)) from
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
              (op (Spec (CommRingCat.of Ω)))).symm uΩ).down))
    haveI : Subsingleton ((R.objOf xθ).snd ⟶
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
          (op (Spec (CommRingCat.of Ω)))).symm ψ) :=
      inferInstanceAs (Subsingleton
        ((show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of F))) from
            (R.objOf xθ).snd).down ⟶
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of F))) from
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
              (op (Spec (CommRingCat.of Ω)))).symm ψ).down))
    have hfstε : ε.hom.fst = eqToHom hf' := Subsingleton.elim _ _
    have hsndε : ε.hom.snd = eqToHom hs' := Subsingleton.elim _ _
    have hε : eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj hf') ≫
          θ.hom =
        (R.objOf xθ).iso.hom ≫
          eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj hs') := by
      have hw := ε.hom.w
      rw [hfstε, hsndε] at hw
      exact (congrArg (· ≫ θ.hom) (eqToHom_map _ hf')).symm.trans
        (hw.trans (congrArg ((R.objOf xθ).iso.hom ≫ ·) (eqToHom_map _ hs')))
    have hε2 : eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          (hK1 τ).1) ≫ θ.hom =
        (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom ≫
          eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (hK1 τ).2) :=
      Eq.mp (congrArg (fun y => ∀ (hf : (R.objOf y).fst =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
              (op (Spec (CommRingCat.of Ω)))).symm uΩ)
          (hs : (R.objOf y).snd =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
              (op (Spec (CommRingCat.of Ω)))).symm ψ),
          eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj hf) ≫
              θ.hom =
            (R.objOf y).iso.hom ≫
              eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj hs))
        hx.symm) (fun hf hs => hε) (hK1 τ).1 (hK1 τ).2
    apply Iso.ext
    calc (((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
            (eqToIso (hK1 τ).1)).symm ≪≫
          (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
          ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
            (eqToIso (hK1 τ).2))).hom
        = ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
            (eqToIso (hK1 τ).1)).inv ≫
            (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom ≫
            ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
              (eqToIso (hK1 τ).2)).hom := by
          simp only [Iso.trans_hom, Iso.symm_hom]
      _ = eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (hK1 τ).1.symm) ≫
            (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom ≫
            eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (hK1 τ).2) :=
          (congrArg (· ≫ (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom ≫
              ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 τ).2)).hom)
            ((congrArg Iso.inv (eqToIso_map _ _)).trans (eqToIso.inv _))).trans
            (congrArg (eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                (hK1 τ).1.symm) ≫
                (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom ≫ ·)
              ((congrArg Iso.hom (eqToIso_map _ _)).trans (eqToIso.hom _)))
      _ = eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (hK1 τ).1.symm) ≫
            (eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (hK1 τ).1) ≫
              θ.hom) := by
          rw [← hε2]
      _ = θ.hom := by
          rw [← Category.assoc, eqToHom_trans]
          exact (congrArg (· ≫ θ.hom) (eqToHom_refl _ _)).trans (Category.id_comp _)
  -- Points of `T` over `π` are isomorphisms between the two geometric points.
  have e2 : {τ : Spec (CommRingCat.of Ω) ⟶ T // τ ≫ k = π} ≃ (aobj ≅ robj) := by
    refine ⟨fun τ => ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
        (eqToIso (hK1 τ).1)).symm ≪≫
        (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
        ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso (eqToIso (hK1 τ).2)),
      τOfθ, ?_, ?_⟩
    · intro τ
      have hfw : (((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
            (eqToIso (hK1 τ).1)).symm ≪≫
          (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
          ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
            (eqToIso (hK1 τ).2))).hom =
          eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
              (hK1 τ).1.symm) ≫
            (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom ≫
            eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
              (hK1 τ).2) := by
        calc (((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 τ).1)).symm ≪≫
              (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
              ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 τ).2))).hom
            = ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 τ).1)).inv ≫
                (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom ≫
                ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                  (eqToIso (hK1 τ).2)).hom := by
              simp only [Iso.trans_hom, Iso.symm_hom]
          _ = eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                (hK1 τ).1.symm) ≫
                (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom ≫
                eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hK1 τ).2) :=
              (congrArg (· ≫ (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom ≫
                  ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                    (eqToIso (hK1 τ).2)).hom)
                ((congrArg Iso.inv (eqToIso_map _ _)).trans (eqToIso.inv _))).trans
                (congrArg (eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                    (hK1 τ).1.symm) ≫
                    (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom ≫ ·)
                  ((congrArg Iso.hom (eqToIso_map _ _)).trans (eqToIso.hom _)))
      apply Subtype.ext
      show yoneda.preimage (yonedaEquiv.symm (R.pointOf
        ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
          (op (Spec (CommRingCat.of Ω)))).symm uΩ,
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
          (op (Spec (CommRingCat.of Ω)))).symm ψ,
        ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
          (eqToIso (hK1 τ).1)).symm ≪≫
          (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
          ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
            (eqToIso (hK1 τ).2))⟩) ≫ e.inv) = τ.1
      have hpt : R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
            (op (Spec (CommRingCat.of Ω)))).symm uΩ,
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
            (op (Spec (CommRingCat.of Ω)))).symm ψ,
          ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
            (eqToIso (hK1 τ).1)).symm ≪≫
            (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
            ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
              (eqToIso (hK1 τ).2))⟩ =
          e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1 := by
        have hw : (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
              (eqToIso (hK1 τ).1.symm).hom ≫
              (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom =
            (((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 τ).1)).symm ≪≫
              (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
              ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 τ).2))).hom ≫
              (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                (eqToIso (hK1 τ).2.symm).hom := by
          calc (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                (eqToIso (hK1 τ).1.symm).hom ≫
                (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom
              = eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hK1 τ).1.symm) ≫
                  (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso.hom :=
                congrArg (· ≫ _) ((congrArg
                  ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map)
                  (eqToIso.hom _)).trans (eqToHom_map _ _))
            _ = (((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                  (eqToIso (hK1 τ).1)).symm ≪≫
                (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
                ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                  (eqToIso (hK1 τ).2))).hom ≫
                (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                  (eqToIso (hK1 τ).2.symm).hom := by
                rw [hfw, show (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                      (eqToIso (hK1 τ).2.symm).hom =
                    eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                      (hK1 τ).2.symm) from
                    (congrArg ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map)
                      (eqToIso.hom _)).trans (eqToHom_map _ _),
                  Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        calc R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
              (op (Spec (CommRingCat.of Ω)))).symm uΩ,
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
              (op (Spec (CommRingCat.of Ω)))).symm ψ,
            ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
              (eqToIso (hK1 τ).1)).symm ≪≫
              (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
              ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 τ).2))⟩
            = R.pointOf (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)) :=
              (R.pointOf_eq_iff).mpr ⟨CategoryTheory.Limits.CategoricalPullback.mkIso (eqToIso (hK1 τ).1.symm)
                (eqToIso (hK1 τ).2.symm) hw⟩
          _ = e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1 :=
              SpaceRep.pointOf_objOf R _
      rw [hpt]
      exact hK4 τ.1
    · intro θ
      exact hleft θ (τOfθ θ) (hK3 _)
  have hne : Nonempty (aobj ≅ robj) := by
    have hne1 : Nonempty (CategoryTheory.MonoidalCategoryStruct.tensorUnit
        (Over (Spec (CommRingCat.of Ω))) ⟶
        Over.mk (Limits.pullback.snd k π)) :=
      (Nat.card_pos_iff.mp (hcard.symm ▸ hpos)).1
    obtain ⟨h⟩ := hne1
    exact ⟨e2 (e1 h)⟩
  obtain ⟨θ0⟩ := hne
  have e3 : (aobj ≅ robj) ≃ Aut robj :=
    { toFun := fun θ => .of (θ0.symm ≪≫ θ)
      invFun := fun α => θ0 ≪≫ α.asIso
      left_inv := fun θ => by
        ext
        simp [Category.assoc]
      right_inv := fun α => by
        ext
        simp [Category.assoc] }
  rw [← hcard, Nat.card_congr (e1.trans e2)]
  exact Nat.card_congr e3

end HodgeAtoms.Stack
