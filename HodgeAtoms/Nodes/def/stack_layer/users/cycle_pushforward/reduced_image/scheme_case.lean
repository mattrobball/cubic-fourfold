module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `U` be a reduced scheme, `q : h_U ⟶ Y` a morphism of stacks in groupoids and `V` a closed
substack of `Y`. If `q` sends every object of `h_U` over the spectrum of a field into `V`, then `q`
sends every object of `h_U`, over every scheme, into `V`. -/
@[blueprint "reduced_image.scheme_case"]
theorem ClosedSubstack.map_mem_of_isReduced_of_fieldPoints {U : Scheme.{u}} [IsReduced U]
    {Y : StackInGroupoids.{u}} (q : StackInGroupoids.Hom (schemeStack U) Y)
    (V : ClosedSubstack Y)
    (h : ∀ (S : Scheme.{u}), IsSpecOfField S →
      ∀ g : (schemeStack U).toSchPseudofunctor.obj ⟨op S⟩,
        V.objects.prop ⟨op S⟩ ((q.app ⟨op S⟩).toFunctor.obj g))
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (t : (schemeStack U).toSchPseudofunctor.obj T) :
    V.objects.prop T ((q.app T).toFunctor.obj t) := by
  let P : Y.toSchPseudofunctor.ObjectProperty := V.objects
  have hiso := V.isClosedUnderIsomorphisms
  have hres := V.isClosedUnderMapObj
  have hstack := V.isStack
  have hci := V.isClosedImmersion
  obtain ⟨_, _, hrep⟩ := hci
  obtain ⟨R, hR⟩ := hrep U q
  have hrepBase : yoneda.relativelyRepresentable R.toBase := hR.rep
  let g_id : yoneda.obj U ⟶ yoneda.obj U := 𝟙 _
  let Z : Scheme.{u} := hrepBase.pullback g_id
  let i : Z ⟶ U := hrepBase.snd g_id
  have hpb : IsPullback (hrepBase.fst g_id) (yoneda.map i) R.toBase g_id :=
    hrepBase.isPullback g_id
  have hi : AlgebraicGeometry.IsClosedImmersion i :=
    hR.property g_id (hrepBase.fst g_id) i hpb
  have : IsIso (hrepBase.fst g_id) := hpb.isIso_fst_of_isIso
  let e : yoneda.obj Z ≅ R.space := asIso (hrepBase.fst g_id)
  have he : e.hom ≫ R.toBase = yoneda.map i := by
    simpa [e, g_id] using hpb.w
  have hsurj : Surjective i := by
    refine ⟨fun u => ?_⟩
    let S : Scheme.{u} := Spec (U.residueField u)
    have hS : IsSpecOfField S := ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let f : S ⟶ U := U.fromSpecResidueField u
    let g_obj : (schemeStack U).toSchPseudofunctor.obj ⟨op S⟩ :=
      show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨f⟩⟩
    have hv : V.objects.prop ⟨op S⟩ ((q.app ⟨op S⟩).toFunctor.obj g_obj) := h S hS g_obj
    let c : Limits.CategoricalPullback (P.ι.app ⟨op S⟩).toFunctor (q.app ⟨op S⟩).toFunctor :=
      { fst := ⟨(q.app ⟨op S⟩).toFunctor.obj g_obj, hv⟩
        snd := g_obj
        iso := Iso.refl _ }
    have := R.isEquivalence (op S)
    let x_obj := (R.equiv (op S)).objPreimage c
    let α : (R.equiv (op S)).obj x_obj ≅ c := (R.equiv (op S)).objObjPreimageIso c
    let x : R.space.obj (op S) := pt R.space x_obj
    have hx : R.toBase.app (op S) x = f := hom_eq (yoneda.obj U) α.hom.snd
    let z_map : S ⟶ Z := e.inv.app (op S) x
    have hz : z_map ≫ i = f := by
      calc z_map ≫ i
        _ = (yoneda.map i).app (op S) z_map := rfl
        _ = (e.hom ≫ R.toBase).app (op S) (e.inv.app (op S) x) := by rw [← he]
        _ = R.toBase.app (op S) ((e.inv ≫ e.hom).app (op S) x) := rfl
        _ = R.toBase.app (op S) x := by simp
        _ = f := hx
    have hu : u ∈ Set.range f := by
      rw [U.range_fromSpecResidueField u]
      exact Set.mem_singleton u
    obtain ⟨s, hs⟩ := hu
    refine ⟨z_map s, ?_⟩
    have : (z_map ≫ i) s = u := by rw [hz]; exact hs
    simpa [Scheme.Hom.comp_apply] using this
  have hi_iso : IsIso i := AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective i
  obtain ⟨⟨S_T⟩⟩ := T
  let f_T : S_T ⟶ U := pt (yoneda.obj U) t
  let g_T : S_T ⟶ Z := f_T ≫ inv i
  let x_T : R.space.obj (op S_T) := e.hom.app (op S_T) g_T
  let c_T := (R.equiv (op S_T)).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op S_T))) from ⟨⟨x_T⟩⟩)
  have hpt : pt (yoneda.obj U) c_T.snd = f_T := by
    change R.toBase.app (op S_T) (e.hom.app (op S_T) g_T) = f_T
    change (e.hom ≫ R.toBase).app (op S_T) g_T = f_T
    rw [he]
    change g_T ≫ i = f_T
    simp [g_T]
  have hc_eq : c_T.snd = t := by
    change (show ULift.{u + 1} (Discrete ((yoneda.obj U).obj (op S_T))) from c_T.snd) =
      (show ULift.{u + 1} (Discrete ((yoneda.obj U).obj (op S_T))) from t)
    exact ULift.ext (Discrete.ext hpt)
  rw [← hc_eq]
  have := hiso.isClosedUnderIsomorphisms ⟨op S_T⟩
  exact (P.prop ⟨op S_T⟩).prop_of_iso c_T.iso c_T.fst.property

end HodgeAtoms.Stack
