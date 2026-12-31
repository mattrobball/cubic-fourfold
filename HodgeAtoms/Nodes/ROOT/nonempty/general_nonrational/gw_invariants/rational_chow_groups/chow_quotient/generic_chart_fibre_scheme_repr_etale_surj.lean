module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_coarse_agreement
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_aut_torsor_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_map_etale_surj_of_etale_local
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Companion to `genericChartFibre_schemeRepr` without the
quasi-compactness hypothesis on `U ×_A Spec F` (and without dominance of
`s`): the fibre of the representable etale chart `a` over the generic
point `r`, transported along the factorisation `φ` of its coarse point
through `A`, is represented by a scheme `T` with an etale surjective map
`k` to `U ×_A Spec F` whose composite to `Spec F` is etale. No finiteness
of that composite is asserted. -/
@[blueprint "generic_chart_fibre_scheme_repr_etale_surj"]
theorem genericChartFibre_schemeReprEtaleSurj {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X) (U A : Scheme.{u}) (s : U ⟶ A)
    (a : StackInGroupoids.Hom (schemeStack U) Y.W.toStack)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (j : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X Y).1.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hdj : DenseRange (Points.map j))
    (hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s ≫ j))))
    (hU : IsReduced U) (hA : IsIntegral A)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack)
    (hgen : closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} = Set.univ)
    (φ : Spec (CommRingCat.of F) ⟶ A)
    (hφ : φ (IsLocalRing.closedPoint F) = genericPoint A)
    (hφmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (r.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ j)))) :
    ∃ (R : SpaceRep a r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
      (k : T ⟶ Limits.pullback s φ),
      yoneda.preimage (e.hom ≫ R.toSource) = k ≫ Limits.pullback.fst s φ ∧
      yoneda.preimage (e.hom ≫ R.toBase) = k ≫ Limits.pullback.snd s φ ∧
      Etale k ∧ Surjective k ∧
      Etale (k ≫ Limits.pullback.snd s φ) := by
  classical
  obtain ⟨_, _, hR⟩ := (isRepresentableWith_iff a).mp ha
  obtain ⟨R, hToBase⟩ := hR (Spec (CommRingCat.of F)) r
  have hagree :
      R.toSource ≫ yoneda.map s = R.toBase ≫ yoneda.map φ :=
    genericChartFibre_coarseAgreement Y U A s a j hj hco (Spec (CommRingCat.of F)) r φ
      hφmod R
  let iρ := Limits.PreservesPullback.iso yoneda s φ
  let liftρ : R.space ⟶ Limits.pullback (yoneda.map s) (yoneda.map φ) :=
    Limits.pullback.lift R.toSource R.toBase hagree
  let ρ : R.space ⟶ yoneda.obj (Limits.pullback s φ) := liftρ ≫ iρ.inv
  have hρfst : ρ ≫ yoneda.map (Limits.pullback.fst s φ) = R.toSource := by
    rw [show ρ = liftρ ≫ iρ.inv from rfl, Category.assoc,
      Limits.PreservesPullback.iso_inv_fst, Limits.pullback.lift_fst]
  have hρsnd : ρ ≫ yoneda.map (Limits.pullback.snd s φ) = R.toBase := by
    rw [show ρ = liftρ ≫ iρ.inv from rfl, Category.assoc,
      Limits.PreservesPullback.iso_inv_snd, Limits.pullback.lift_snd]
  have hLoc : ∀ x : (Limits.pullback s φ : Scheme.{u}),
      ∃ (V : Scheme.{u}) (v : V ⟶ (Limits.pullback s φ : Scheme.{u})),
      IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ Limits.pullback ρ (yoneda.map v)),
          IsFinite f ∧ Etale f ∧ Surjective f ∧
            iso.hom ≫ Limits.pullback.snd ρ (yoneda.map v) = yoneda.map f := by
    intro x
    -- A point of the pullback forces `s` to be dominant: its first
    -- projection maps to the generic point of `A`, since the second
    -- projection lands at the unique point of `Spec F`.
    have hds : IsDominant s := by
      haveI := hA
      have hpt : s ((Limits.pullback.fst s φ) x) = genericPoint A := by
        have hcond : s ((Limits.pullback.fst s φ) x) =
            φ ((Limits.pullback.snd s φ) x) := by
          have hcond0 : Limits.pullback.fst s φ ≫ s =
              Limits.pullback.snd s φ ≫ φ := Limits.pullback.condition
          have h := congrArg (fun f : (Limits.pullback s φ : Scheme.{u}) ⟶ A => f x) hcond0
          exact h
        have hy : (Limits.pullback.snd s φ) x = IsLocalRing.closedPoint F :=
          Subsingleton.elim _ _
        rw [hcond, hy]
        exact hφ
      refine ⟨?_⟩
      rw [denseRange_iff_closure_range]
      refine Set.eq_univ_of_univ_subset ?_
      rw [← genericPoint_closure (α := A)]
      exact closure_mono (Set.singleton_subset_iff.mpr ⟨_, hpt⟩)
    obtain ⟨V, v, ψ, AutF, fAut, hV, hvEt, hx, hFinA, hEtA, hSurjA, iso, hiso⟩ :=
      genericChartFibre_autTorsorChart Y U A s a ha j hj hdj hco hU hA hds F r hgen φ hφ
        hφmod R ρ hρfst hρsnd x
    set_option backward.isDefEq.respectTransparency.types false in
    have hFinS : IsFinite (Limits.pullback.snd fAut ψ) :=
      MorphismProperty.pullback_snd fAut ψ hFinA
    set_option backward.isDefEq.respectTransparency.types false in
    have hEtS : Etale (Limits.pullback.snd fAut ψ) :=
      MorphismProperty.pullback_snd fAut ψ hEtA
    have hSurjS : Surjective (Limits.pullback.snd fAut ψ) := by
      constructor
      intro y
      obtain ⟨x0, hx0⟩ := hSurjA.surj (ψ y)
      obtain ⟨z, -, hz⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := fAut) (g := ψ) x0 y hx0
      exact ⟨z, hz⟩
    let iP := Limits.PreservesPullback.iso yoneda fAut ψ
    let eLoc : yoneda.obj (Limits.pullback fAut ψ) ≅ Limits.pullback ρ (yoneda.map v) :=
      iP ≪≫ iso.symm
    refine ⟨V, v, hV, hvEt, hx, Limits.pullback fAut ψ, Limits.pullback.snd fAut ψ, eLoc,
      hFinS, hEtS, hSurjS, ?_⟩
    rw [show eLoc.hom = iP.hom ≫ iso.symm.hom from Iso.trans_hom iP iso.symm,
      show iso.symm.hom = iso.inv from Iso.symm_hom iso]
    calc
      (iP.hom ≫ iso.inv) ≫ Limits.pullback.snd ρ (yoneda.map v)
          = iP.hom ≫ iso.inv ≫ Limits.pullback.snd ρ (yoneda.map v) := Category.assoc _ _ _
      _ = iP.hom ≫ iso.inv ≫ iso.hom ≫
            Limits.pullback.snd (yoneda.map fAut) (yoneda.map ψ) := by rw [← hiso]
      _ = iP.hom ≫ Limits.pullback.snd (yoneda.map fAut) (yoneda.map ψ) := by
          rw [Iso.inv_hom_id_assoc]
      _ = yoneda.map (Limits.pullback.snd fAut ψ) :=
          Limits.PreservesPullback.iso_hom_snd yoneda fAut ψ
  have hLocFin : ∀ x : (Limits.pullback s φ : Scheme.{u}),
      ∃ (V : Scheme.{u}) (v : V ⟶ (Limits.pullback s φ : Scheme.{u})),
      IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ Limits.pullback ρ (yoneda.map v)),
          IsFinite f ∧ iso.hom ≫ Limits.pullback.snd ρ (yoneda.map v) = yoneda.map f := by
    intro x
    obtain ⟨V, v, hV, hv, hx, Z, f, iso, hf, -, -, hcomm⟩ := hLoc x
    exact ⟨V, v, hV, hv, hx, Z, f, iso, hf, hcomm⟩
  have hLocEt : ∀ x : (Limits.pullback s φ : Scheme.{u}),
      ∃ (V : Scheme.{u}) (v : V ⟶ (Limits.pullback s φ : Scheme.{u})),
      IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ Limits.pullback ρ (yoneda.map v)),
          Etale f ∧ Surjective f ∧
            iso.hom ≫ Limits.pullback.snd ρ (yoneda.map v) = yoneda.map f := by
    intro x
    obtain ⟨V, v, hV, hv, hx, Z, f, iso, -, hEt, hSurj, hcomm⟩ := hLoc x
    exact ⟨V, v, hV, hv, hx, Z, f, iso, hEt, hSurj, hcomm⟩
  obtain ⟨T, k, e, _hkFin, hkmap⟩ :=
    FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme
      R.isAlgebraicSpace ρ hLocFin
  obtain ⟨hkEt, hkSurj⟩ :=
    FiniteInertiaOfSeparated.finiteSchemeMap_etaleSurj_of_etaleLocal
      R.isAlgebraicSpace ρ T e k hkmap hLocEt
  refine ⟨R, T, e, k, ?_, ?_, hkEt, hkSurj, ?_⟩
  · apply yoneda.map_injective
    calc
      yoneda.map (yoneda.preimage (e.hom ≫ R.toSource))
          = e.hom ≫ R.toSource := yoneda.map_preimage _
      _ = e.hom ≫ (ρ ≫ yoneda.map (Limits.pullback.fst s φ)) := by rw [hρfst]
      _ = (e.hom ≫ ρ) ≫ yoneda.map (Limits.pullback.fst s φ) := (Category.assoc _ _ _).symm
      _ = yoneda.map k ≫ yoneda.map (Limits.pullback.fst s φ) := by rw [hkmap]
      _ = yoneda.map (k ≫ Limits.pullback.fst s φ) := (yoneda.map_comp _ _).symm
  · apply yoneda.map_injective
    calc
      yoneda.map (yoneda.preimage (e.hom ≫ R.toBase))
          = e.hom ≫ R.toBase := yoneda.map_preimage _
      _ = e.hom ≫ (ρ ≫ yoneda.map (Limits.pullback.snd s φ)) := by rw [hρsnd]
      _ = (e.hom ≫ ρ) ≫ yoneda.map (Limits.pullback.snd s φ) := (Category.assoc _ _ _).symm
      _ = yoneda.map k ≫ yoneda.map (Limits.pullback.snd s φ) := by rw [hkmap]
      _ = yoneda.map (k ≫ Limits.pullback.snd s φ) := (yoneda.map_comp _ _).symm
  · have hbaseMap :
        e.hom ≫ R.toBase = yoneda.map (k ≫ Limits.pullback.snd s φ) := by
      calc
        e.hom ≫ R.toBase
            = e.hom ≫ (ρ ≫ yoneda.map (Limits.pullback.snd s φ)) := by rw [hρsnd]
        _ = (e.hom ≫ ρ) ≫ yoneda.map (Limits.pullback.snd s φ) :=
            (Category.assoc _ _ _).symm
        _ = yoneda.map k ≫ yoneda.map (Limits.pullback.snd s φ) := by rw [hkmap]
        _ = yoneda.map (k ≫ Limits.pullback.snd s φ) := (yoneda.map_comp _ _).symm
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hToBase
    have hHold : HoldsViaSome (@Etale)
        (yoneda.map (k ≫ Limits.pullback.snd s φ)) := by
      refine (holdsViaSome_iff_exists _).mpr
        ⟨⟨π.U, π.a ≫ e.inv, π.isEtaleAtlas.comp_iso e.symm⟩, ?_⟩
      have hcomp :
          (π.a ≫ e.inv) ≫ yoneda.map (k ≫ Limits.pullback.snd s φ) =
            π.a ≫ R.toBase := by
        rw [Category.assoc, ← hbaseMap, Iso.inv_hom_id_assoc]
      rw [hcomp]
      exact hπ
    exact (holdsViaSome_etale_iff_scheme_etale_component _).mp hHold

end HodgeAtoms.Stack
