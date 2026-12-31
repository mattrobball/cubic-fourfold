module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_action
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.space_representation_iso_over_base
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An isomorphism `U' ×_{U,s} V ≅ U' ×_{U,t} V` lies over `V` and preserves the map `r : U' ⟶ A`. -/
private def IsParamIso {U U' A : Scheme.{u}} (q : U' ⟶ U) (r : U' ⟶ A) {V : Scheme.{u}}
    {s t : V ⟶ U} (e : pullback q s ≅ pullback q t) : Prop :=
  e.hom ≫ pullback.snd q t = pullback.snd q s ∧
    e.hom ≫ pullback.fst q t ≫ r = pullback.fst q s ≫ r

/-- The isomorphisms `U' ×_{U,s} V ≅ U' ×_{U,t} V` over `V` that preserve `r : U' ⟶ A`. -/
private abbrev ParamIso {U U' A : Scheme.{u}} (q : U' ⟶ U) (r : U' ⟶ A) {V : Scheme.{u}}
    (s t : V ⟶ U) : Type u :=
  { e : pullback q s ≅ pullback q t // IsParamIso q r e }

/-- The local action map attached to a lift `u : X ⟶ V0` of a point of the representing space:
pull the unique isomorphism over `V0` back along `u` and apply it to `tx`. -/
private noncomputable def localMap {U U' : Scheme.{u}} (q : U' ⟶ U)
    {A : Scheme.{u}} {r : U' ⟶ A}
    {V0 : Scheme.{u}} {s0 t0 : V0 ⟶ U} (E : ParamIso q r s0 t0)
    {X : Scheme.{u}} (u : X ⟶ V0) (tx : X ⟶ U') (htx : tx ≫ q = u ≫ s0) : X ⟶ U' :=
  pullback.lift tx u htx ≫ E.1.hom ≫ pullback.fst q t0

private lemma localMap_q {U U' : Scheme.{u}} (q : U' ⟶ U)
    {A : Scheme.{u}} {r : U' ⟶ A}
    {V0 : Scheme.{u}} {s0 t0 : V0 ⟶ U} (E : ParamIso q r s0 t0)
    {X : Scheme.{u}} (u : X ⟶ V0) (tx : X ⟶ U') (htx : tx ≫ q = u ≫ s0) :
    localMap q E u tx htx ≫ q = u ≫ t0 := by
  have he : E.1.hom ≫ pullback.snd q t0 =
      pullback.snd q s0 := E.2.1
  show (pullback.lift tx u htx ≫ E.1.hom ≫
      pullback.fst q t0) ≫ q = u ≫ t0
  set e0 := E.1 with he0def
  have he2 : e0.hom ≫ pullback.snd q t0 = pullback.snd q s0 := he
  calc (pullback.lift tx u htx ≫ e0.hom ≫ pullback.fst q t0) ≫ q
      = (pullback.lift tx u htx ≫ e0.hom) ≫ pullback.snd q t0 ≫ t0 := by
        simp only [Category.assoc, pullback.condition]
    _ = u ≫ t0 := by
        have he3 : e0.hom ≫ pullback.snd q t0 ≫ t0 = pullback.snd q s0 ≫ t0 := by
          rw [← Category.assoc e0.hom (pullback.snd q t0) t0, he2]
        simp only [Category.assoc, he3]
        rw [← Category.assoc (pullback.lift tx u htx) (pullback.snd q s0) t0,
          pullback.lift_snd]

private lemma lift_comp_pullback {W X Y Z W' : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : W' ⟶ W) (b : W ⟶ X) (c : W ⟶ Y) (h : b ≫ f = c ≫ g) :
    a ≫ pullback.lift b c h =
      pullback.lift (a ≫ b) (a ≫ c) (by rw [Category.assoc, Category.assoc, h]) := by
  apply pullback.hom_ext <;> simp [Category.assoc]

private lemma localMap_eq_of_iso {U U' : Scheme.{u}} (q : U' ⟶ U)
    {A : Scheme.{u}} {r : U' ⟶ A}
    {V0 : Scheme.{u}} {s0 t0 : V0 ⟶ U} (E : ParamIso q r s0 t0)
    {X : Scheme.{u}} (u : X ⟶ V0) (tx : X ⟶ U') (htx : tx ≫ q = u ≫ s0)
    (e : pullback q s0 ≅ pullback q t0) (he : e = E.1) :
    localMap q E u tx htx = pullback.lift tx u htx ≫ e.hom ≫ pullback.fst q t0 := by
  rw [he]
  rfl

/-- The local action map preserves `r`. -/
private lemma localMap_param {U U' : Scheme.{u}} (q : U' ⟶ U)
    {A : Scheme.{u}} {r : U' ⟶ A}
    {V0 : Scheme.{u}} {s0 t0 : V0 ⟶ U} (E : ParamIso q r s0 t0)
    {X : Scheme.{u}} (u : X ⟶ V0) (tx : X ⟶ U') (htx : tx ≫ q = u ≫ s0) :
    localMap q E u tx htx ≫ r = tx ≫ r := by
  rw [localMap_eq_of_iso q E u tx htx E.1 rfl, Category.assoc, Category.assoc, E.2.2,
    ← Category.assoc, pullback.lift_fst]

private lemma eqToHom_pullback_fst {U U' Q : Scheme.{u}} (q : U' ⟶ U) {a b : Q ⟶ U}
    (h : a = b) :
    eqToHom (congrArg (fun r => pullback q r) h) ≫ pullback.fst q b =
      pullback.fst q a := by
  cases h
  simp

private lemma eqToHom_pullback_snd {U U' Q : Scheme.{u}} (q : U' ⟶ U) {a b : Q ⟶ U}
    (h : a = b) :
    eqToHom (congrArg (fun r => pullback q r) h) ≫ pullback.snd q b =
      pullback.snd q a := by
  cases h
  simp

private lemma isoInv_snd {U U' V0 : Scheme.{u}} (q : U' ⟶ U) {s0 t0 : V0 ⟶ U}
    (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) :
    e.inv ≫ pullback.snd q s0 = pullback.snd q t0 := by
  simp only [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private noncomputable def pbAlong {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U) {s0 : V0 ⟶ U}
    (π : Q ⟶ V0) : pullback q (π ≫ s0) ⟶ pullback q s0 :=
  pullback.lift (pullback.fst q (π ≫ s0)) (pullback.snd q (π ≫ s0) ≫ π)
    (by rw [Category.assoc, pullback.condition])

private lemma pbAlong_fst {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U) {s0 : V0 ⟶ U}
    (π : Q ⟶ V0) :
    pbAlong q π ≫ pullback.fst q s0 = pullback.fst q (π ≫ s0) :=
  pullback.lift_fst _ _ _

private lemma pbAlong_snd {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U) {s0 : V0 ⟶ U}
    (π : Q ⟶ V0) :
    pbAlong q π ≫ pullback.snd q s0 = pullback.snd q (π ≫ s0) ≫ π :=
  pullback.lift_snd _ _ _

private lemma pbAlong_fst_assoc {U U' V0 Q Z : Scheme.{u}} (q : U' ⟶ U) {s0 : V0 ⟶ U}
    (π : Q ⟶ V0) (f : U' ⟶ Z) :
    pbAlong q π ≫ pullback.fst q s0 ≫ f = pullback.fst q (π ≫ s0) ≫ f := by
  rw [← Category.assoc, pbAlong_fst]

private lemma pbAlong_snd_assoc {U U' V0 Q Z : Scheme.{u}} (q : U' ⟶ U) {s0 : V0 ⟶ U}
    (π : Q ⟶ V0) (f : V0 ⟶ Z) :
    pbAlong q π ≫ pullback.snd q s0 ≫ f = pullback.snd q (π ≫ s0) ≫ π ≫ f := by
  rw [← Category.assoc, pbAlong_snd, Category.assoc]

private noncomputable def pbIsoHom {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) :
    pullback q (π ≫ s0) ⟶ pullback q (π ≫ t0) :=
  pullback.lift (pbAlong q π ≫ e.hom ≫ pullback.fst q t0) (pullback.snd q (π ≫ s0))
    (by simp only [Category.assoc, pullback.condition, pbAlong_snd_assoc,
      ← Category.assoc e.hom (pullback.snd q t0) t0, he])

private lemma pbIsoHom_fst {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) :
    pbIsoHom q e he π ≫ pullback.fst q (π ≫ t0) =
      pbAlong q π ≫ e.hom ≫ pullback.fst q t0 :=
  pullback.lift_fst _ _ _

private lemma pbIsoHom_snd {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) :
    pbIsoHom q e he π ≫ pullback.snd q (π ≫ t0) = pullback.snd q (π ≫ s0) :=
  pullback.lift_snd _ _ _

private lemma pbIsoHom_snd_assoc {U U' V0 Q Z : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) (f : Q ⟶ Z) :
    pbIsoHom q e he π ≫ pullback.snd q (π ≫ t0) ≫ f =
      pullback.snd q (π ≫ s0) ≫ f := by
  rw [← Category.assoc, pbIsoHom_snd]

private noncomputable def pbIsoInv {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) :
    pullback q (π ≫ t0) ⟶ pullback q (π ≫ s0) :=
  pullback.lift (pbAlong q π ≫ e.inv ≫ pullback.fst q s0) (pullback.snd q (π ≫ t0))
    (by have he_inv := isoInv_snd q e he
        simp only [Category.assoc, pullback.condition, pbAlong_snd_assoc,
          ← Category.assoc e.inv (pullback.snd q s0) s0, he_inv])

private lemma pbIsoInv_fst {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) :
    pbIsoInv q e he π ≫ pullback.fst q (π ≫ s0) =
      pbAlong q π ≫ e.inv ≫ pullback.fst q s0 :=
  pullback.lift_fst _ _ _

private lemma pbIsoInv_snd {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) :
    pbIsoInv q e he π ≫ pullback.snd q (π ≫ s0) = pullback.snd q (π ≫ t0) :=
  pullback.lift_snd _ _ _

private lemma pbIsoInv_snd_assoc {U U' V0 Q Z : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) (f : Q ⟶ Z) :
    pbIsoInv q e he π ≫ pullback.snd q (π ≫ s0) ≫ f =
      pullback.snd q (π ≫ t0) ≫ f := by
  rw [← Category.assoc, pbIsoInv_snd]

private noncomputable def pbIsoAlong {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) :
    pullback q (π ≫ s0) ≅ pullback q (π ≫ t0) where
  hom := pbIsoHom q e he π
  inv := pbIsoInv q e he π
  hom_inv_id := by
    have he_inv := isoInv_snd q e he
    have hB : pbIsoHom q e he π ≫ pbAlong q (s0 := t0) π =
        pbAlong q (s0 := s0) π ≫ e.hom := by
      apply pullback.hom_ext <;>
        simp [pbIsoHom_fst, pbIsoHom_snd_assoc, pbAlong_fst, pbAlong_snd, he]
    have hBassoc : ∀ {Z : Scheme.{u}} (g : pullback q t0 ⟶ Z),
        pbIsoHom q e he π ≫ pbAlong q (s0 := t0) π ≫ g =
          pbAlong q (s0 := s0) π ≫ e.hom ≫ g := fun g => by
      rw [← Category.assoc, hB, Category.assoc]
    apply pullback.hom_ext
    · simp only [Category.assoc, pbIsoInv_fst, hBassoc, Iso.hom_inv_id_assoc,
        pbAlong_fst, Category.id_comp]
    · simp only [Category.assoc, pbIsoInv_snd, pbIsoHom_snd, Category.id_comp]
  inv_hom_id := by
    have he_inv := isoInv_snd q e he
    have hB : pbIsoInv q e he π ≫ pbAlong q (s0 := s0) π =
        pbAlong q (s0 := t0) π ≫ e.inv := by
      apply pullback.hom_ext <;>
        simp [pbIsoInv_fst, pbIsoInv_snd_assoc, pbAlong_fst, pbAlong_snd, he_inv]
    have hBassoc : ∀ {Z : Scheme.{u}} (g : pullback q s0 ⟶ Z),
        pbIsoInv q e he π ≫ pbAlong q (s0 := s0) π ≫ g =
          pbAlong q (s0 := t0) π ≫ e.inv ≫ g := fun g => by
      rw [← Category.assoc, hB, Category.assoc]
    apply pullback.hom_ext
    · simp only [Category.assoc, pbIsoHom_fst, hBassoc, Iso.inv_hom_id_assoc,
        pbAlong_fst, Category.id_comp]
    · simp only [Category.assoc, pbIsoHom_snd, pbIsoInv_snd, Category.id_comp]

private lemma pbIsoAlong_hom {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) :
    (pbIsoAlong q e he π).hom = pbIsoHom q e he π := rfl

private lemma pbIsoAlong_hom_snd {U U' V0 Q : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0) :
    (pbIsoAlong q e he π).hom ≫ pullback.snd q (π ≫ t0) =
      pullback.snd q (π ≫ s0) := by
  rw [pbIsoAlong_hom]
  exact pbIsoHom_snd q e he π

private lemma isParamIso_pbIsoAlong {U U' V0 Q A : Scheme.{u}} (q : U' ⟶ U) {r : U' ⟶ A}
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (h : IsParamIso q r e) (π : Q ⟶ V0) :
    IsParamIso q r (pbIsoAlong q e he π) := by
  refine ⟨pbIsoAlong_hom_snd q e he π, ?_⟩
  rw [pbIsoAlong_hom, ← Category.assoc, pbIsoHom_fst, Category.assoc, Category.assoc, h.2,
    pbAlong_fst_assoc]

private lemma isParamIso_eqToIso {U U' Q A : Scheme.{u}} (q : U' ⟶ U) {r : U' ⟶ A}
    {a b : Q ⟶ U} (h : a = b) :
    IsParamIso q r (eqToIso (congrArg (fun r => pullback q r) h)) := by
  cases h
  exact ⟨by simp, by simp⟩

private lemma IsParamIso.trans {U U' Q A : Scheme.{u}} {q : U' ⟶ U} {r : U' ⟶ A}
    {a b c : Q ⟶ U} {e : pullback q a ≅ pullback q b} {f : pullback q b ≅ pullback q c}
    (he : IsParamIso q r e) (hf : IsParamIso q r f) : IsParamIso q r (e ≪≫ f) := by
  refine ⟨?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, hf.1, he.1]
  · rw [Iso.trans_hom, Category.assoc, hf.2, he.2]

private lemma lift_pbAlong {U U' V0 Q X : Scheme.{u}} (q : U' ⟶ U) {s0 : V0 ⟶ U}
    (π : Q ⟶ V0) (u : X ⟶ Q) (tx : X ⟶ U') (htx : tx ≫ q = u ≫ (π ≫ s0)) :
    pullback.lift tx u htx ≫ pbAlong q π =
      pullback.lift tx (u ≫ π) (by rw [Category.assoc]; exact htx) := by
  apply pullback.hom_ext <;> simp [pbAlong_fst, pbAlong_snd, Category.assoc]

private lemma lift_pbAlong_assoc {U U' V0 Q X Z : Scheme.{u}} (q : U' ⟶ U)
    {s0 : V0 ⟶ U} (π : Q ⟶ V0) (u : X ⟶ Q) (tx : X ⟶ U')
    (htx : tx ≫ q = u ≫ (π ≫ s0)) (g : pullback q s0 ⟶ Z) :
    pullback.lift tx u htx ≫ pbAlong q π ≫ g =
      pullback.lift tx (u ≫ π) (by rw [Category.assoc]; exact htx) ≫ g := by
  rw [← Category.assoc (pullback.lift tx u htx) (pbAlong q π) g, lift_pbAlong]

private lemma eqToHom_pullback_fst_assoc {U U' Q Z : Scheme.{u}} (q : U' ⟶ U)
    {a b : Q ⟶ U} (h : a = b) (f : U' ⟶ Z) :
    eqToHom (congrArg (fun r => pullback q r) h) ≫ pullback.fst q b ≫ f =
      pullback.fst q a ≫ f := by
  rw [← Category.assoc, eqToHom_pullback_fst q h]

private lemma eqToHom_pullback_snd_assoc {U U' Q Z : Scheme.{u}} (q : U' ⟶ U)
    {a b : Q ⟶ U} (h : a = b) (f : Q ⟶ Z) :
    eqToHom (congrArg (fun r => pullback q r) h) ≫ pullback.snd q b ≫ f =
      pullback.snd q a ≫ f := by
  rw [← Category.assoc, eqToHom_pullback_snd q h]

private lemma lift_pbIsoAlong_fst {U U' V0 Q X : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0)
    (u : X ⟶ Q) (tx : X ⟶ U') (htx : tx ≫ q = u ≫ (π ≫ s0)) :
    pullback.lift tx u htx ≫ (pbIsoAlong q e he π).hom ≫ pullback.fst q (π ≫ t0) =
      pullback.lift tx (u ≫ π) (by rw [Category.assoc]; exact htx) ≫ e.hom ≫
        pullback.fst q t0 := by
  rw [pbIsoAlong_hom]
  simp only [Category.assoc, pbIsoHom_fst, lift_pbAlong_assoc]

private lemma localMap_comp_map {U U' X Y V0 : Scheme.{u}} (q : U' ⟶ U)
    {A : Scheme.{u}} {r : U' ⟶ A}
    {s0 t0 : V0 ⟶ U} (E : ParamIso q r s0 t0)
    (g : Y ⟶ X) (u : X ⟶ V0) (tx : X ⟶ U') (htx : tx ≫ q = u ≫ s0) :
    localMap q E (g ≫ u) (g ≫ tx)
        (by rw [Category.assoc, Category.assoc, htx]) =
      g ≫ localMap q E u tx htx := by
  have he0 := E.2.1
  set e0 := E.1 with he0def
  calc localMap q E (g ≫ u) (g ≫ tx)
          (by rw [Category.assoc, Category.assoc, htx])
      = pullback.lift (g ≫ tx) (g ≫ u) (by rw [Category.assoc, Category.assoc, htx]) ≫
          e0.hom ≫ pullback.fst q t0 :=
        localMap_eq_of_iso q E _ _ _ e0 he0def
    _ = g ≫ pullback.lift tx u htx ≫ e0.hom ≫ pullback.fst q t0 := by
        simp only [← Category.assoc, lift_comp_pullback]
    _ = g ≫ localMap q E u tx htx := by
        rw [localMap_eq_of_iso q E u tx htx e0 he0def]

private lemma lift_eqToHom_pbIsoAlong_fst {U U' V0 Q X : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0) (π : Q ⟶ V0)
    {a : Q ⟶ U} (h : a = π ≫ s0) (u : X ⟶ Q) (tx : X ⟶ U') (htx : tx ≫ q = u ≫ a) :
    pullback.lift tx u htx ≫ eqToHom (congrArg (fun r => pullback q r) h) ≫
        (pbIsoAlong q e he π).hom ≫ pullback.fst q (π ≫ t0) =
      pullback.lift tx (u ≫ π) (by rw [Category.assoc, ← h]; exact htx) ≫ e.hom ≫
        pullback.fst q t0 := by
  have hl : pullback.lift tx u htx ≫ eqToHom (congrArg (fun r => pullback q r) h) =
      pullback.lift tx u (by rw [← h]; exact htx) := by
    apply pullback.hom_ext <;>
      simp [eqToHom_pullback_fst q h, eqToHom_pullback_snd q h]
  have hlassoc : ∀ {Z : Scheme.{u}} (g : pullback q (π ≫ s0) ⟶ Z),
      pullback.lift tx u htx ≫ eqToHom (congrArg (fun r => pullback q r) h) ≫ g =
        pullback.lift tx u (by rw [← h]; exact htx) ≫ g := fun g => by
    rw [← Category.assoc, hl]
  calc pullback.lift tx u htx ≫ eqToHom (congrArg (fun r => pullback q r) h) ≫
          (pbIsoAlong q e he π).hom ≫ pullback.fst q (π ≫ t0)
      = pullback.lift tx u (by rw [← h]; exact htx) ≫ (pbIsoAlong q e he π).hom ≫
          pullback.fst q (π ≫ t0) := by
        simp only [Category.assoc, hlassoc]
    _ = pullback.lift tx (u ≫ π) (by rw [Category.assoc, ← h]; exact htx) ≫ e.hom ≫
          pullback.fst q t0 :=
        lift_pbIsoAlong_fst q e he π u tx _

private lemma toSource_pointOf {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p) {T : Scheme.{u}}
    (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor) :
    R.toSource.app (Opposite.op T) (R.pointOf w) = pt (yoneda.obj U) w.fst := by
  obtain ⟨δ⟩ : Nonempty (R.objOf (R.pointOf w) ≅ w) :=
    (R.pointOf_eq_iff).1 (R.pointOf_objOf (R.pointOf w))
  rw [R.toSource_app]
  exact Pseudofunctor.ofPresheaf.eq_of_hom δ.hom.fst

private lemma toBase_pointOf {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p) {T : Scheme.{u}}
    (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor) :
    R.toBase.app (Opposite.op T) (R.pointOf w) = pt (yoneda.obj U) w.snd := by
  obtain ⟨δ⟩ : Nonempty (R.objOf (R.pointOf w) ≅ w) :=
    (R.pointOf_eq_iff).1 (R.pointOf_objOf (R.pointOf w))
  rw [R.toBase_app]
  exact Pseudofunctor.ofPresheaf.eq_of_hom δ.hom.snd

private lemma pt_map_fst {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) {X T : Scheme.{u}} (f : X ⟶ T)
    (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor) :
    pt (yoneda.obj U) ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj w).fst =
      f ≫ pt (yoneda.obj U) w.fst := by
  exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U)
    f.op.toLoc w.fst

private lemma pt_map_snd {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) {X T : Scheme.{u}} (f : X ⟶ T)
    (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor) :
    pt (yoneda.obj U) ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj w).snd =
      f ≫ pt (yoneda.obj U) w.snd := by
  exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U)
    f.op.toLoc w.snd

private lemma pointMor_restrict {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p) {X T : Scheme.{u}}
    (f : X ⟶ T)
    (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor) :
    yonedaEquiv.symm (R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj w)) =
      yoneda.map f ≫ yonedaEquiv.symm (R.pointOf w) := by
  rw [R.pointOf_restrict]
  exact (yonedaEquiv_symm_naturality_left f R.space (R.pointOf w)).symm

private lemma ux_comp_preimage_toSource {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space) {X T : Scheme.{u}} (f : X ⟶ T) (ux : X ⟶ π.U)
    (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor)
    (hlift : yoneda.map ux ≫ π.a = yoneda.map f ≫ yonedaEquiv.symm (R.pointOf w)) :
    ux ≫ yoneda.preimage (π.a ≫ R.toSource) = f ≫ pt (yoneda.obj U) w.fst := by
  have hpt : yoneda.map (pt (yoneda.obj U) w.fst) =
      yonedaEquiv.symm (R.pointOf w) ≫ R.toSource := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (toSource_pointOf p R w).symm
  have h : yoneda.map (ux ≫ yoneda.preimage (π.a ≫ R.toSource)) =
      yoneda.map (f ≫ pt (yoneda.obj U) w.fst) := by
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_comp, hpt, ← Category.assoc, hlift, Category.assoc]
  exact yoneda.map_injective h

private lemma ux_comp_preimage_toBase {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space) {X T : Scheme.{u}} (f : X ⟶ T) (ux : X ⟶ π.U)
    (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor)
    (hlift : yoneda.map ux ≫ π.a = yoneda.map f ≫ yonedaEquiv.symm (R.pointOf w)) :
    ux ≫ yoneda.preimage (π.a ≫ R.toBase) = f ≫ pt (yoneda.obj U) w.snd := by
  have hpt : yoneda.map (pt (yoneda.obj U) w.snd) =
      yonedaEquiv.symm (R.pointOf w) ≫ R.toBase := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (toBase_pointOf p R w).symm
  have h : yoneda.map (ux ≫ yoneda.preimage (π.a ≫ R.toBase)) =
      yoneda.map (f ≫ pt (yoneda.obj U) w.snd) := by
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_comp, hpt, ← Category.assoc, hlift, Category.assoc]
  exact yoneda.map_injective h

private lemma exists_cover_lift {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space) {T : Scheme.{u}}
    (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor) :
    ∃ (S : Scheme.{u}) (f : S ⟶ T) (u : S ⟶ π.U), Etale f ∧ Surjective f ∧
      yoneda.map u ≫ π.a = yoneda.map f ≫ yonedaEquiv.symm (R.pointOf w) := by
  have hr := π.isEtaleAtlas.relativelyRepresentable
  refine ⟨hr.pullback (yonedaEquiv.symm (R.pointOf w)), hr.snd _, hr.fst' _,
    π.isEtaleAtlas.etale_snd _, π.isEtaleAtlas.surjective_snd _, ?_⟩
  rw [hr.map_fst', hr.w]

private lemma eq_of_comp_etale_surjective {S T U' : Scheme.{u}} (f : S ⟶ T)
    [Etale f] [Surjective f] {u v : T ⟶ U'} (h : f ≫ u = f ≫ v) : u = v := by
  have hY : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj U') :=
    (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have hY' : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj U') :=
    (isSheaf_iff_isSheaf_of_type _ _).1 hY
  have hS : Sieve.generate (Presieve.singleton f) ∈ Scheme.fppfTopology T :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage f)
  apply (hY' _ hS).isSeparatedFor.ext
  rintro V k ⟨W, l, _, ⟨⟩, rfl⟩
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg _ h

private lemma eqToHom_apply_cast' {α β : Type u} (h : α = β) (x : α) :
    (CategoryTheory.eqToHom h : α ⟶ β) x = cast h x := by
  cases h
  rfl

private lemma cast_congr_obj_eq' {F G : Scheme.{u}ᵒᵖ ⥤ Type u} (h : F = G) (b : Scheme.{u}ᵒᵖ)
    (x : F.obj b) : cast (Functor.congr_obj h b) x = h ▸ x := by
  cases h
  rfl

/-- There is an étale presentation of the representing algebraic space `h_U ×_W h_U` whose two
compositions to `U` are both étale: the given presentation has étale second composition, and
swapping the two factors and taking a common refinement makes the first étale too. -/
private lemma exists_atlas_both (W : StackInGroupoids.{u}) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p) :
    ∃ (R : SpaceRep p p) (π : EtalePresentation R.space),
      Etale (yoneda.preimage (π.a ≫ R.toSource)) ∧
        Etale (yoneda.preimage (π.a ≫ R.toBase)) := by
  obtain ⟨R₁, π₁, h₁E⟩ := hpEt.2.2 U p
  obtain ⟨R₁', hspace, hswap⟩ :=
    atlas_pair_common_smooth_refinement_chart_projection_swapped_representation p p R₁
  have htrans : eqToHom hspace ≫ R₁.toSource = R₁'.toBase := by
    ext b x
    show R₁.toSource.app b ((eqToHom hspace).app b x) = R₁'.toBase.app b x
    have hcast : (eqToHom hspace).app b x = hspace ▸ x := by
      rw [eqToHom_app, eqToHom_apply_cast', cast_congr_obj_eq']
    rw [SpaceRep.toSource_app, SpaceRep.toBase_app, hcast]
    exact hswap b x
  obtain ⟨e, he⟩ := space_representation_iso_over_base R₁ R₁'
  let eγ : R₁.space ≅ R₁.space := e ≪≫ eqToIso hspace
  let γ : EtalePresentation R₁.space :=
    ⟨π₁.U, π₁.a ≫ eγ.hom, π₁.isEtaleAtlas.comp_iso eγ⟩
  have hγeq : γ.a ≫ R₁.toSource = π₁.a ≫ R₁.toBase := by
    calc γ.a ≫ R₁.toSource
        = π₁.a ≫ e.hom ≫ (eqToHom hspace ≫ R₁.toSource) := by
          simp only [γ, eγ, Iso.trans_hom, eqToIso.hom, Category.assoc]
      _ = π₁.a ≫ e.hom ≫ R₁'.toBase := by rw [htrans]
      _ = π₁.a ≫ R₁.toBase := by rw [he]
  have hγE : Etale (yoneda.preimage (γ.a ≫ R₁.toSource)) := by
    rw [hγeq]
    exact h₁E
  have hSmoothSome : HoldsViaSome @Smooth R₁.toSource := by
    refine ⟨γ, ?_⟩
    haveI : Etale (yoneda.preimage (γ.a ≫ R₁.toSource)) := hγE
    infer_instance
  have hπ₁Smooth : Smooth (yoneda.preimage (π₁.a ≫ R₁.toSource)) :=
    (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
      R₁.isAlgebraicSpace R₁.toSource).mp hSmoothSome π₁
  let hr := π₁.isEtaleAtlas.relativelyRepresentable
  let V : Scheme.{u} := hr.pullback γ.a
  let g₁ : V ⟶ π₁.U := hr.fst' γ.a
  let gγ : V ⟶ γ.U := hr.snd γ.a
  have hτ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas γ.a := γ.isEtaleAtlas
  have hg₁E : Etale g₁ :=
    hτ.etale.2 π₁.a (yoneda.map gγ) g₁ (hr.isPullback' γ.a).flip
  have hg₁S : Surjective g₁ :=
    hτ.surjective.2 π₁.a (yoneda.map gγ) g₁ (hr.isPullback' γ.a).flip
  have hgγE : Etale gγ := π₁.isEtaleAtlas.etale_snd γ.a
  have hpb : yoneda.map g₁ ≫ π₁.a = yoneda.map gγ ≫ γ.a := by
    have h1 := hr.w γ.a
    rw [← hr.map_fst'] at h1
    exact h1
  have hcomp : g₁ ≫ yoneda.preimage (π₁.a ≫ R₁.toSource) =
      gγ ≫ yoneda.preimage (γ.a ≫ R₁.toSource) := by
    apply yoneda.map_injective
    simp only [Functor.map_comp, Functor.map_preimage, ← Category.assoc, hpb]
  haveI : Etale g₁ := hg₁E
  haveI : Surjective g₁ := hg₁S
  haveI : Etale gγ := hgγE
  haveI : Etale (yoneda.preimage (γ.a ≫ R₁.toSource)) := hγE
  haveI : Etale (g₁ ≫ yoneda.preimage (π₁.a ≫ R₁.toSource)) := by
    rw [hcomp]
    infer_instance
  haveI : Smooth (yoneda.preimage (π₁.a ≫ R₁.toSource)) := hπ₁Smooth
  have hET : Etale (yoneda.preimage (π₁.a ≫ R₁.toSource)) :=
    Etale.of_comp_surjective g₁ _
  exact ⟨R₁, π₁, hET, h₁E⟩

private lemma localMap_eq_of_Rpoint_eq {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (q : U' ⟶ U)
    {A : Scheme.{u}} (r : U' ⟶ A)
    (hu : ∀ (V : Scheme.{u}) (s t : V ⟶ U), Etale s → Etale t →
      ∀ e e' : pullback q s ≅ pullback q t, IsParamIso q r e → IsParamIso q r e' → e = e')
    (R : SpaceRep p p) (π : EtalePresentation R.space)
    {s0 t0 : π.U ⟶ U} (hs0def : s0 = yoneda.preimage (π.a ≫ R.toSource))
    (ht0def : t0 = yoneda.preimage (π.a ≫ R.toBase))
    (hs0 : Etale s0)
    (ht0 : Etale t0)
    (E : ParamIso q r s0
      t0)
    {X : Scheme.{u}} (u1 u2 : X ⟶ π.U) (tx1 tx2 : X ⟶ U')
    (htx1 : tx1 ≫ q = u1 ≫ s0)
    (htx2 : tx2 ≫ q = u2 ≫ s0)
    (hR : yoneda.map u1 ≫ π.a = yoneda.map u2 ≫ π.a) (htxeq : tx1 = tx2) :
    localMap q E u1 tx1 htx1 = localMap q E u2 tx2 htx2 := by
  subst htxeq
  have he0 := E.2.1
  set e0 := E.1 with he0def
  set hr := π.isEtaleAtlas.relativelyRepresentable with hrdef
  set Q := hr.pullback π.a with hQdef
  set π1 : Q ⟶ π.U := hr.fst' π.a with hπ1def
  set π2 : Q ⟶ π.U := hr.snd π.a with hπ2def
  have hw : yoneda.map π1 ≫ π.a = yoneda.map π2 ≫ π.a := by
    rw [hπ1def, hπ2def, hr.map_fst']
    exact hr.w _
  have hsQ : π1 ≫ s0 = π2 ≫ s0 := by
    apply yoneda.map_injective
    simp only [hs0def, Functor.map_comp, Functor.map_preimage, ← Category.assoc, hw]
  have htQ : π1 ≫ t0 = π2 ≫ t0 := by
    apply yoneda.map_injective
    simp only [ht0def, Functor.map_comp, Functor.map_preimage, ← Category.assoc, hw]
  have hπ1E : Etale π1 :=
    π.isEtaleAtlas.etale.2 π.a (yoneda.map π2) π1 (hr.isPullback' π.a).flip
  have hsQEt : Etale (π1 ≫ s0) := by
    haveI : Etale π1 := hπ1E
    haveI : Etale s0 := hs0
    exact Etale.etale_comp π1 s0
  have htQEt : Etale (π1 ≫ t0) := by
    haveI : Etale π1 := hπ1E
    haveI : Etale t0 := ht0
    exact Etale.etale_comp π1 t0
  set e1 := pbIsoAlong q e0 he0 π1 with he1def
  set e2 := eqToIso (congrArg (fun r => pullback q r) hsQ) ≪≫
    pbIsoAlong q e0 he0 π2 ≪≫ eqToIso (congrArg (fun r => pullback q r) htQ.symm) with he2def
  have heq : e1 = e2 := hu Q (π1 ≫ s0) (π1 ≫ t0) hsQEt htQEt e1 e2
    (isParamIso_pbIsoAlong q e0 he0 E.2 π1)
    ((isParamIso_eqToIso q hsQ).trans ((isParamIso_pbIsoAlong q e0 he0 E.2 π2).trans
      (isParamIso_eqToIso q htQ.symm)))
  set α : X ⟶ Q := hr.lift' u1 u2 hR with hαdef
  have hαfst : α ≫ π1 = u1 := hr.lift'_fst u1 u2 hR
  have hαsnd : α ≫ π2 = u2 := hr.lift'_snd u1 u2 hR
  have hα1 : tx1 ≫ q = α ≫ (π1 ≫ s0) := by
    rw [← Category.assoc, hαfst]
    exact htx1
  have hα2 : tx1 ≫ q = α ≫ (π2 ≫ s0) := by
    rw [← Category.assoc, hαsnd]
    exact htx2
  calc localMap q E u1 tx1 htx1
      = pullback.lift tx1 (α ≫ π1) (by rw [hαfst]; exact htx1) ≫ e0.hom ≫
          pullback.fst q t0 := by
        rw [localMap_eq_of_iso q E u1 tx1 htx1 e0 he0def]
        simp only [hαfst]
    _ = pullback.lift tx1 α hα1 ≫ e1.hom ≫ pullback.fst q (π1 ≫ t0) :=
        (lift_pbIsoAlong_fst q e0 he0 π1 α tx1 hα1).symm
    _ = pullback.lift tx1 α hα1 ≫ e2.hom ≫ pullback.fst q (π1 ≫ t0) := by
        rw [heq]
    _ = pullback.lift tx1 α hα2 ≫ (pbIsoAlong q e0 he0 π2).hom ≫
          pullback.fst q (π2 ≫ t0) := by
        have step1 : pullback.lift tx1 α hα1 ≫ e2.hom ≫ pullback.fst q (π1 ≫ t0) =
            pullback.lift tx1 α hα1 ≫
              eqToHom (congrArg (fun r => pullback q r) hsQ) ≫
              (pbIsoAlong q e0 he0 π2).hom ≫ pullback.fst q (π2 ≫ t0) := by
          rw [he2def]
          simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, pbIsoAlong_hom,
            eqToHom_pullback_fst q htQ.symm]
        rw [step1, lift_eqToHom_pbIsoAlong_fst q e0 he0 π2 hsQ α tx1 hα1]
        exact (lift_pbIsoAlong_fst q e0 he0 π2 α tx1 hα2).symm
    _ = pullback.lift tx1 (α ≫ π2) (by rw [hαsnd]; exact htx2) ≫ e0.hom ≫
          pullback.fst q t0 :=
        lift_pbIsoAlong_fst q e0 he0 π2 α tx1 hα2
    _ = localMap q E u2 tx1 htx2 := by
        simp only [hαsnd, localMap_eq_of_iso q E u2 tx1 htx2 e0 he0def]

/-- Local existence for the action: the local maps obtained from lifts to the atlas agree on
overlaps by uniqueness of the comparison isomorphism, hence glue (sheaf property of `h_U'`)
to a map `T ⟶ U'` over the second projection, characterised by its values on every lift. -/
private lemma exists_act (W : StackInGroupoids.{u}) {U U' : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (q : U' ⟶ U)
    {A : Scheme.{u}} (r : U' ⟶ A)
    (hu : ∀ (V : Scheme.{u}) (s t : V ⟶ U), Etale s → Etale t →
      ∀ e e' : pullback q s ≅ pullback q t, IsParamIso q r e → IsParamIso q r e' → e = e')
    (R : SpaceRep p p) (π : EtalePresentation R.space)
    (hs0 : Etale (yoneda.preimage (π.a ≫ R.toSource)))
    (ht0 : Etale (yoneda.preimage (π.a ≫ R.toBase)))
    (E : ParamIso q r (yoneda.preimage (π.a ≫ R.toSource))
      (yoneda.preimage (π.a ≫ R.toBase)))
    {T : Scheme.{u}}
    (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor)
    (t : T ⟶ U') (ht : t ≫ q = pt (yoneda.obj U) w.fst) :
    ∃ u : T ⟶ U', u ≫ q = pt (yoneda.obj U) w.snd ∧
      ∀ {X : Scheme.{u}} (f : X ⟶ T) (ux : X ⟶ π.U)
        (hlift : yoneda.map ux ≫ π.a = yoneda.map f ≫ yonedaEquiv.symm (R.pointOf w))
        (htx : (f ≫ t) ≫ q = ux ≫ yoneda.preimage (π.a ≫ R.toSource)),
        f ≫ u = localMap q E ux (f ≫ t) htx := by
  obtain ⟨S, f, ux, hfE, hfS, hlift⟩ := exists_cover_lift p R π w
  haveI : Etale f := hfE
  haveI : Surjective f := hfS
  have htxS : (f ≫ t) ≫ q = ux ≫ yoneda.preimage (π.a ≫ R.toSource) := by
    have e1 := ux_comp_preimage_toSource p R π f ux w hlift
    simp only [Category.assoc, ht, e1]
  have htxS' : f ≫ t ≫ q = ux ≫ yoneda.preimage (π.a ≫ R.toSource) := by
    rw [← Category.assoc]
    exact htxS
  set uS := localMap q E ux (f ≫ t) htxS with huSdef
  have hover : ∀ {Z : Scheme.{u}} (a b : Z ⟶ S), a ≫ f = b ≫ f → a ≫ uS = b ≫ uS := by
    intro Z a b hab
    set l : Z ⟶ pullback f f := pullback.lift a b hab with hldef
    have hl1 : l ≫ pullback.fst f f = a := pullback.lift_fst _ _ _
    have hl2 : l ≫ pullback.snd f f = b := pullback.lift_snd _ _ _
    have htx1 : ((l ≫ pullback.fst f f) ≫ (f ≫ t)) ≫ q =
        ((l ≫ pullback.fst f f) ≫ ux) ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      simp only [Category.assoc, htxS']
    have htx2 : ((l ≫ pullback.snd f f) ≫ (f ≫ t)) ≫ q =
        ((l ≫ pullback.snd f f) ≫ ux) ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      simp only [Category.assoc, htxS']
    have hR : yoneda.map ((l ≫ pullback.fst f f) ≫ ux) ≫ π.a =
        yoneda.map ((l ≫ pullback.snd f f) ≫ ux) ≫ π.a := by
      rw [hl1, hl2]
      calc yoneda.map (a ≫ ux) ≫ π.a
          = yoneda.map a ≫ yoneda.map f ≫ yonedaEquiv.symm (R.pointOf w) := by
            rw [Functor.map_comp, Category.assoc, hlift]
        _ = yoneda.map b ≫ yoneda.map f ≫ yonedaEquiv.symm (R.pointOf w) := by
            rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp,
              ← Functor.map_comp, hab]
        _ = yoneda.map (b ≫ ux) ≫ π.a := by
            rw [Functor.map_comp, Category.assoc, hlift]
    have htxeq : (l ≫ pullback.fst f f) ≫ (f ≫ t) =
        (l ≫ pullback.snd f f) ≫ (f ≫ t) := by
      rw [hl1, hl2, ← Category.assoc, ← Category.assoc, hab]
    calc a ≫ uS = (l ≫ pullback.fst f f) ≫ uS := by rw [hl1]
      _ = localMap q E ((l ≫ pullback.fst f f) ≫ ux)
            ((l ≫ pullback.fst f f) ≫ (f ≫ t)) htx1 :=
          (localMap_comp_map q E (l ≫ pullback.fst f f) ux (f ≫ t) htxS).symm
      _ = localMap q E ((l ≫ pullback.snd f f) ≫ ux)
            ((l ≫ pullback.snd f f) ≫ (f ≫ t)) htx2 :=
          localMap_eq_of_Rpoint_eq p q r hu R π rfl rfl hs0 ht0 E _ _ _ _ htx1 htx2 hR htxeq
      _ = (l ≫ pullback.snd f f) ≫ uS :=
          localMap_comp_map q E (l ≫ pullback.snd f f) ux (f ≫ t) htxS
      _ = b ≫ uS := by rw [hl2]
  have hY : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj U') :=
    (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have hY' : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj U') :=
    (isSheaf_iff_isSheaf_of_type _ _).1 hY
  have hS : Sieve.generate (Presieve.singleton f) ∈ Scheme.fppfTopology T :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage f)
  have hSF : Presieve.IsSheafFor (yoneda.obj U') (Presieve.singleton f) :=
    (Presieve.isSheafFor_iff_generate _).2 (hY' _ hS)
  obtain ⟨u, hfu, -⟩ := (Presieve.isSheafFor_singleton.mp hSF) uS (by
    intro Z p1 p2 hab
    simpa using hover p1 p2 hab)
  have hf_eq : f ≫ u = uS := hfu
  have huq : u ≫ q = pt (yoneda.obj U) w.snd := by
    apply eq_of_comp_etale_surjective f
    calc f ≫ (u ≫ q) = uS ≫ q := by rw [← Category.assoc, hf_eq]
      _ = ux ≫ yoneda.preimage (π.a ≫ R.toBase) :=
          localMap_q q E ux (f ≫ t) htxS
      _ = f ≫ pt (yoneda.obj U) w.snd :=
          ux_comp_preimage_toBase p R π f ux w hlift
  refine ⟨u, huq, ?_⟩
  intro X f0 ux0 hlift0 htx0
  haveI : Etale (pullback.fst f0 f) := by infer_instance
  haveI : Surjective (pullback.fst f0 f) := by infer_instance
  have htx0' : f0 ≫ t ≫ q = ux0 ≫ yoneda.preimage (π.a ≫ R.toSource) := by
    rw [← Category.assoc]
    exact htx0
  have htxP1 : ((pullback.snd f0 f) ≫ (f ≫ t)) ≫ q =
      ((pullback.snd f0 f) ≫ ux) ≫ yoneda.preimage (π.a ≫ R.toSource) := by
    simp only [Category.assoc, htxS']
  have htxP2 : ((pullback.fst f0 f) ≫ (f0 ≫ t)) ≫ q =
      ((pullback.fst f0 f) ≫ ux0) ≫ yoneda.preimage (π.a ≫ R.toSource) := by
    simp only [Category.assoc, htx0']
  have hR : yoneda.map ((pullback.snd f0 f) ≫ ux) ≫ π.a =
      yoneda.map ((pullback.fst f0 f) ≫ ux0) ≫ π.a := by
    calc yoneda.map ((pullback.snd f0 f) ≫ ux) ≫ π.a
        = yoneda.map (pullback.snd f0 f) ≫ yoneda.map f ≫
            yonedaEquiv.symm (R.pointOf w) := by
          rw [Functor.map_comp, Category.assoc, hlift]
      _ = yoneda.map (pullback.fst f0 f) ≫ yoneda.map f0 ≫
            yonedaEquiv.symm (R.pointOf w) := by
          rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp,
            ← Functor.map_comp, pullback.condition]
      _ = yoneda.map ((pullback.fst f0 f) ≫ ux0) ≫ π.a := by
          rw [Functor.map_comp, Category.assoc, hlift0]
  have htxeqP : (pullback.snd f0 f) ≫ (f ≫ t) = (pullback.fst f0 f) ≫ (f0 ≫ t) := by
    rw [← Category.assoc, ← Category.assoc, pullback.condition]
  have hP : pullback.fst f0 f ≫ (f0 ≫ u) =
      pullback.fst f0 f ≫ localMap q E ux0 (f0 ≫ t) htx0 := by
    calc pullback.fst f0 f ≫ (f0 ≫ u) = pullback.snd f0 f ≫ uS := by
          rw [← Category.assoc, pullback.condition, Category.assoc, hf_eq]
      _ = localMap q E ((pullback.snd f0 f) ≫ ux)
            ((pullback.snd f0 f) ≫ (f ≫ t)) htxP1 :=
          (localMap_comp_map q E (pullback.snd f0 f) ux (f ≫ t) htxS).symm
      _ = localMap q E ((pullback.fst f0 f) ≫ ux0)
            ((pullback.fst f0 f) ≫ (f0 ≫ t)) htxP2 :=
          localMap_eq_of_Rpoint_eq p q r hu R π rfl rfl hs0 ht0 E _ _ _ _ htxP1 htxP2 hR htxeqP
      _ = pullback.fst f0 f ≫ localMap q E ux0 (f0 ≫ t) htx0 :=
          localMap_comp_map q E (pullback.fst f0 f) ux0 (f0 ≫ t) htx0
  exact eq_of_comp_etale_surjective (pullback.fst f0 f) hP

private lemma pt_eq_of_pt_eq {U T : Scheme.{u}}
    (a b : (schemeStack U).toSchPseudofunctor.obj ⟨Opposite.op T⟩)
    (h : pt (yoneda.obj U) a = pt (yoneda.obj U) b) : a = b := by
  obtain ⟨⟨a1⟩⟩ := a
  obtain ⟨⟨b1⟩⟩ := b
  congr 1
  congr 1

private lemma pt_fst_objOf_a_app {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space) {T : Scheme.{u}} (v : T ⟶ π.U) :
    pt (yoneda.obj U) (R.objOf (π.a.app (Opposite.op T) v)).fst =
      v ≫ yoneda.preimage (π.a ≫ R.toSource) := by
  have hl : yoneda.map v ≫ π.a = yonedaEquiv.symm (π.a.app (Opposite.op T) v) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
  have hlift : yoneda.map v ≫ π.a =
      yoneda.map (𝟙 T) ≫ yonedaEquiv.symm (R.pointOf (R.objOf (π.a.app (Opposite.op T) v))) := by
    rw [R.pointOf_objOf]
    simpa using hl
  have h := ux_comp_preimage_toSource p R π (𝟙 T) v (R.objOf (π.a.app (Opposite.op T) v)) hlift
  simpa using h.symm

private lemma pt_snd_objOf_a_app {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space) {T : Scheme.{u}} (v : T ⟶ π.U) :
    pt (yoneda.obj U) (R.objOf (π.a.app (Opposite.op T) v)).snd =
      v ≫ yoneda.preimage (π.a ≫ R.toBase) := by
  have hl : yoneda.map v ≫ π.a = yonedaEquiv.symm (π.a.app (Opposite.op T) v) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
  have hlift : yoneda.map v ≫ π.a =
      yoneda.map (𝟙 T) ≫ yonedaEquiv.symm (R.pointOf (R.objOf (π.a.app (Opposite.op T) v))) := by
    rw [R.pointOf_objOf]
    simpa using hl
  have h := ux_comp_preimage_toBase p R π (𝟙 T) v (R.objOf (π.a.app (Opposite.op T) v)) hlift
  simpa using h.symm

private noncomputable def compTriple {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space) {T : Scheme.{u}}
    (x : T ⟶ pullback (yoneda.preimage (π.a ≫ R.toBase))
      (yoneda.preimage (π.a ≫ R.toSource))) :
    CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor := by
  let w1 := R.objOf (π.a.app (Opposite.op T) (x ≫ pullback.fst _ _))
  let w2 := R.objOf (π.a.app (Opposite.op T) (x ≫ pullback.snd _ _))
  have hpt : pt (yoneda.obj U) w1.snd = pt (yoneda.obj U) w2.fst := by
    rw [pt_snd_objOf_a_app p R π, pt_fst_objOf_a_app p R π,
      Category.assoc, Category.assoc, pullback.condition]
  exact ⟨w1.fst, w2.snd, w1.iso ≪≫
    eqToIso (congrArg (p.app ⟨Opposite.op T⟩).toFunctor.obj (pt_eq_of_pt_eq _ _ hpt)) ≪≫
    w2.iso⟩

private lemma compTriple_fst {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space) {T : Scheme.{u}}
    (x : T ⟶ pullback (yoneda.preimage (π.a ≫ R.toBase))
      (yoneda.preimage (π.a ≫ R.toSource))) :
    (compTriple p R π x).fst =
      (R.objOf (π.a.app (Opposite.op T) (x ≫ pullback.fst _ _))).fst := rfl

private lemma compTriple_snd {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space) {T : Scheme.{u}}
    (x : T ⟶ pullback (yoneda.preimage (π.a ≫ R.toBase))
      (yoneda.preimage (π.a ≫ R.toSource))) :
    (compTriple p R π x).snd =
      (R.objOf (π.a.app (Opposite.op T) (x ≫ pullback.snd _ _))).snd := rfl

private lemma eqToHom_fst_catpb {A B D : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} D] {F : A ⥤ B} {G : D ⥤ B} {x y : CategoricalPullback F G} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) := by
  cases h
  simp

private lemma eqToHom_snd_catpb {A B D : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} D] {F : A ⥤ B} {G : D ⥤ B} {x y : CategoricalPullback F G} (h : x = y) :
    (eqToHom h).snd = eqToHom (congrArg CategoricalPullback.snd h) := by
  cases h
  simp

private lemma compTriple_iso_hom {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space) {T : Scheme.{u}}
    (x : T ⟶ pullback (yoneda.preimage (π.a ≫ R.toBase))
      (yoneda.preimage (π.a ≫ R.toSource))) :
    (compTriple p R π x).iso.hom =
      (R.objOf (π.a.app (Opposite.op T) (x ≫ pullback.fst _ _))).iso.hom ≫
        eqToHom (congrArg (p.app ⟨Opposite.op T⟩).toFunctor.obj
          (pt_eq_of_pt_eq _ _ (by
            rw [pt_snd_objOf_a_app p R π, pt_fst_objOf_a_app p R π,
              Category.assoc, Category.assoc, pullback.condition]))) ≫
        (R.objOf (π.a.app (Opposite.op T) (x ≫ pullback.snd _ _))).iso.hom := rfl


private lemma pbAlong_comp_gen {U U' V0 Y Z : Scheme.{u}} (q : U' ⟶ U) {s : V0 ⟶ U}
    (π2 : Y ⟶ Z) (π1 : Z ⟶ V0) :
    pbAlong q (s0 := s) (π2 ≫ π1) =
      eqToHom (congrArg (fun r => pullback q r) (Category.assoc π2 π1 s)) ≫
        pbAlong q (s0 := π1 ≫ s) π2 ≫ pbAlong q (s0 := s) π1 := by
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pbAlong_fst, pbAlong_snd, pbAlong_fst_assoc, pbAlong_snd_assoc,
      eqToHom_pullback_fst_assoc, eqToHom_pullback_snd_assoc, eqToHom_pullback_fst,
      eqToHom_pullback_snd]

private lemma pbIsoAlong_comp_gen {U U' V0 Y Z : Scheme.{u}} (q : U' ⟶ U) {s0 t0 : V0 ⟶ U}
    (e : pullback q s0 ≅ pullback q t0)
    (he : e.hom ≫ pullback.snd q t0 = pullback.snd q s0)
    (π2 : Y ⟶ Z) (π1 : Z ⟶ V0) :
    pbIsoAlong q e he (π2 ≫ π1) =
      eqToIso (congrArg (fun r => pullback q r) (Category.assoc π2 π1 s0)) ≪≫
        pbIsoAlong q (pbIsoAlong q e he π1) (pbIsoAlong_hom_snd q e he π1) π2 ≪≫
        eqToIso (congrArg (fun r => pullback q r) (Category.assoc π2 π1 t0)).symm := by
  apply Iso.ext
  apply pullback.hom_ext
  · simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, pbIsoAlong_hom, pbIsoHom_fst,
      eqToHom_pullback_fst, pbAlong_comp_gen]
  · simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, pbIsoAlong_hom_snd, pbIsoHom_snd,
      eqToHom_pullback_snd]

private lemma pbIsoAlong_trans_gen {U U' V0 Y : Scheme.{u}} (q : U' ⟶ U) {a b c : V0 ⟶ U}
    (e1 : pullback q a ≅ pullback q b) (he1 : e1.hom ≫ pullback.snd q b = pullback.snd q a)
    (e2 : pullback q b ≅ pullback q c) (he2 : e2.hom ≫ pullback.snd q c = pullback.snd q b)
    (he12 : (e1 ≪≫ e2).hom ≫ pullback.snd q c = pullback.snd q a) (π : Y ⟶ V0) :
    pbIsoAlong q (e1 ≪≫ e2) he12 π =
      pbIsoAlong q e1 he1 π ≪≫ pbIsoAlong q e2 he2 π := by
  have hB : pbIsoHom q e1 he1 π ≫ pbAlong q (s0 := b) π =
      pbAlong q (s0 := a) π ≫ e1.hom := by
    apply pullback.hom_ext <;>
      simp [pbIsoHom_fst, pbIsoHom_snd_assoc, pbAlong_fst, pbAlong_snd, he1]
  have hBassoc : ∀ {Z : Scheme.{u}} (g : pullback q b ⟶ Z),
      pbIsoHom q e1 he1 π ≫ pbAlong q (s0 := b) π ≫ g =
        pbAlong q (s0 := a) π ≫ e1.hom ≫ g := fun g => by
    rw [← Category.assoc, hB, Category.assoc]
  apply Iso.ext
  apply pullback.hom_ext
  · simp only [Iso.trans_hom, pbIsoAlong_hom, Category.assoc, pbIsoHom_fst, hBassoc]
  · simp only [Iso.trans_hom, pbIsoAlong_hom, Category.assoc, pbIsoHom_snd]

private lemma pbIsoAlong_eqToIso_gen {U U' V0 Y : Scheme.{u}} (q : U' ⟶ U) {a b : V0 ⟶ U}
    (h : a = b)
    (he : (eqToIso (congrArg (fun r => pullback q r) h)).hom ≫ pullback.snd q b =
      pullback.snd q a) (ρ : Y ⟶ V0) :
    pbIsoAlong q (eqToIso (congrArg (fun r => pullback q r) h)) he ρ =
      eqToIso (congrArg (fun r => pullback q r) (congrArg (ρ ≫ ·) h)) := by
  apply Iso.ext
  apply pullback.hom_ext
  · simp only [pbIsoAlong_hom, pbIsoHom_fst, eqToIso.hom, Category.assoc,
      eqToHom_pullback_fst q h, eqToHom_pullback_fst q (congrArg (ρ ≫ ·) h), pbAlong_fst]
  · simp only [pbIsoAlong_hom, pbIsoHom_snd, eqToIso.hom, Category.assoc,
      eqToHom_pullback_snd q (congrArg (ρ ≫ ·) h)]

private lemma localMap_comp_of_iso_eq_gen {U U' V0 : Scheme.{u}} (q : U' ⟶ U)
    {A : Scheme.{u}} {r : U' ⟶ A}
    {s0 t0 : V0 ⟶ U} (E : ParamIso q r s0 t0)
    {Y : Scheme.{u}} (v1 v2 v3 : Y ⟶ V0) (y : Y ⟶ U')
    (hy : y ≫ q = v1 ≫ s0) (h1 : v1 ≫ t0 = v2 ≫ s0) (h2 : v2 ≫ t0 = v3 ≫ t0)
    (h3 : v3 ≫ s0 = v1 ≫ s0)
    (heteq : pbIsoAlong q E.1
          E.2.1 v1 ≪≫
        (eqToIso (congrArg (fun r => pullback q r) h1) ≪≫
          pbIsoAlong q E.1
            E.2.1 v2) =
      eqToIso (congrArg (fun r => pullback q r) h3.symm) ≪≫
        pbIsoAlong q E.1
          E.2.1 v3 ≪≫
        eqToIso (congrArg (fun r => pullback q r) h2.symm)) :
    localMap q E v2 (localMap q E v1 y hy)
        ((localMap_q q E v1 y hy).trans h1) =
      localMap q E v3 y (hy.trans h3.symm) := by
  set e0 := E.1 with he0def
  have he0 : e0.hom ≫ pullback.snd q t0 = pullback.snd q s0 :=
    E.2.1
  set e1 : pullback q (v1 ≫ s0) ≅ pullback q (v1 ≫ t0) :=
    pbIsoAlong q e0 he0 v1 with he1def
  set e2t : pullback q (v1 ≫ t0) ≅ pullback q (v2 ≫ t0) :=
    eqToIso (congrArg (fun r => pullback q r) h1) ≪≫ pbIsoAlong q e0 he0 v2 with he2tdef
  set e13 : pullback q (v1 ≫ s0) ≅ pullback q (v2 ≫ t0) :=
    eqToIso (congrArg (fun r => pullback q r) h3.symm) ≪≫ pbIsoAlong q e0 he0 v3 ≪≫
      eqToIso (congrArg (fun r => pullback q r) h2.symm) with he13def
  set ecomp : pullback q (v1 ≫ s0) ≅ pullback q (v2 ≫ t0) := e1 ≪≫ e2t with hecompdef
  have heteq' : ecomp = e13 := heteq
  have hy1mid : localMap q E v1 y hy ≫ q = v2 ≫ s0 :=
    (localMap_q q E v1 y hy).trans h1
  set y1 : Y ⟶ U' := localMap q E v1 y hy with hy1def
  have hv1' : y ≫ q = (𝟙 Y) ≫ (v1 ≫ s0) := by
    simp only [Category.id_comp]
    exact hy
  have hv2' : y1 ≫ q = (𝟙 Y) ≫ (v2 ≫ s0) := by
    simp only [Category.id_comp]
    exact hy1mid
  have hy1expr : y1 = pullback.lift y (𝟙 Y) hv1' ≫ e1.hom ≫
      pullback.fst q (v1 ≫ t0) := by
    have step := lift_pbIsoAlong_fst q e0 he0 v1 (𝟙 Y) y hv1'
    simp only [Category.id_comp] at step
    rw [hy1def, localMap_eq_of_iso q E v1 y hy e0 he0def]
    exact step.symm
  have hliftmid : pullback.lift y1 (𝟙 Y) hv2' =
      pullback.lift y (𝟙 Y) hv1' ≫ e1.hom ≫
        eqToHom (congrArg (fun r => pullback q r) h1) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, eqToHom_pullback_fst q h1, hy1expr]
    · simp only [he1def, Category.assoc, pullback.lift_snd, eqToHom_pullback_snd q h1,
        pbIsoAlong_hom_snd]
  calc localMap q E v2 y1 hy1mid
      = pullback.lift y1 (𝟙 Y) hv2' ≫ (pbIsoAlong q e0 he0 v2).hom ≫
          pullback.fst q (v2 ≫ t0) := by
        have step := lift_pbIsoAlong_fst q e0 he0 v2 (𝟙 Y) y1 hv2'
        simp only [Category.id_comp] at step
        rw [localMap_eq_of_iso q E v2 y1 hy1mid e0 he0def]
        exact step.symm
    _ = pullback.lift y (𝟙 Y) hv1' ≫ ecomp.hom ≫ pullback.fst q (v2 ≫ t0) := by
        rw [hliftmid]
        simp only [hecompdef, he2tdef, Iso.trans_hom, eqToIso.hom, Category.assoc]
    _ = pullback.lift y (𝟙 Y) hv1' ≫ e13.hom ≫ pullback.fst q (v2 ≫ t0) := by
        rw [heteq']
    _ = localMap q E v3 y (hy.trans h3.symm) := by
        have step := lift_eqToHom_pbIsoAlong_fst q e0 he0 v3 h3.symm (𝟙 Y) y hv1'
        simp only [Category.id_comp] at step
        rw [localMap_eq_of_iso q E v3 y (hy.trans h3.symm) e0 he0def]
        simp only [he13def, Iso.trans_hom, eqToIso.hom, Category.assoc,
          eqToHom_pullback_fst q h2.symm]
        exact step

private lemma pointOf_objOf_map_gen {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space)
    {T X Z : Scheme.{u}}
    (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor)
    (f : X ⟶ T) (v : Z ⟶ π.U) (g : X ⟶ Z) (u : X ⟶ π.U)
    (hu : yoneda.map u ≫ π.a = yoneda.map f ≫ yonedaEquiv.symm (R.pointOf w))
    (hgu : g ≫ v = u) :
    R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p g.op).obj
        (R.objOf (π.a.app (Opposite.op Z) v))) =
      R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj w) := by
  have hsymm_app : ∀ {Y : Scheme.{u}} (v : Y ⟶ π.U),
      yonedaEquiv.symm (π.a.app (Opposite.op Y) v) = yoneda.map v ≫ π.a := by
    intro Y v
    have h : yoneda.map v ≫ π.a = yonedaEquiv.symm (π.a.app (Opposite.op Y) v) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
    exact h.symm
  apply yonedaEquiv.symm.injective
  calc yonedaEquiv.symm (R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p g.op).obj
          (R.objOf (π.a.app (Opposite.op Z) v))))
      = yoneda.map g ≫ yonedaEquiv.symm (R.pointOf (R.objOf (π.a.app (Opposite.op Z) v))) :=
        pointMor_restrict p R g _
    _ = yoneda.map g ≫ yonedaEquiv.symm (π.a.app (Opposite.op Z) v) := by
        rw [R.pointOf_objOf]
    _ = yoneda.map u ≫ π.a := by
        rw [hsymm_app, ← Category.assoc, ← Functor.map_comp, hgu]
    _ = yoneda.map f ≫ yonedaEquiv.symm (R.pointOf w) := hu
    _ = yonedaEquiv.symm (R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj w)) :=
        (pointMor_restrict p R f w).symm

private lemma mapIso_comp_gen {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) {T X : Scheme.{u}}
    (a b c : (schemeStack U).toSchPseudofunctor.obj ⟨Opposite.op T⟩)
    (φ : (p.app ⟨Opposite.op T⟩).toFunctor.obj a ≅
      (p.app ⟨Opposite.op T⟩).toFunctor.obj b)
    (ψ : (p.app ⟨Opposite.op T⟩).toFunctor.obj b ≅
      (p.app ⟨Opposite.op T⟩).toFunctor.obj c)
    (f : X ⟶ T)
    (hmid2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, b, φ⟩).snd =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨b, c, ψ⟩).fst)
    (hyfst : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, c, φ ≪≫ ψ⟩).fst =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, b, φ⟩).fst)
    (hysnd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, c, φ ≪≫ ψ⟩).snd =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨b, c, ψ⟩).snd) :
    eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hyfst.symm) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, c, φ ≪≫ ψ⟩).iso.hom ≫
        eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hysnd) =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, b, φ⟩).iso.hom ≫
        eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid2) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨b, c, ψ⟩).iso.hom := by
  set φX := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, b, φ⟩
  set ψX := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨b, c, ψ⟩
  set χ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, c, φ ≪≫ ψ⟩
  set Fp := (p.app ⟨Opposite.op X⟩).toFunctor
  have e1 : eqToHom (congrArg Fp.obj hyfst.symm) = 𝟙 (Fp.obj φX.fst) :=
    eqToHom_refl _ _
  have e2 : eqToHom (congrArg Fp.obj hysnd) = 𝟙 (Fp.obj ψX.snd) :=
    eqToHom_refl _ _
  have e3 : eqToHom (congrArg Fp.obj hmid2) = 𝟙 (Fp.obj φX.snd) :=
    eqToHom_refl _ _
  change eqToHom (congrArg Fp.obj hyfst.symm) ≫ χ.iso.hom ≫ eqToHom (congrArg Fp.obj hysnd) =
    φX.iso.hom ≫ eqToHom (congrArg Fp.obj hmid2) ≫ ψX.iso.hom
  rw [e1, e2, e3]
  conv_lhs => erw [Category.id_comp, Category.comp_id]
  conv_rhs => erw [Category.id_comp]
  rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom,
    TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom,
    TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom,
    Iso.trans_hom, Functor.map_comp]
  have htail : ∀ {Z : _} (k : _ ⟶ Z),
      (p.naturality f.op.toLoc).inv.toNatTrans.app b ≫
        (p.naturality f.op.toLoc).hom.toNatTrans.app b ≫ k = k := by
    intro Z k
    rw [← Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp]
  have hmid : (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map φ.hom ≫
      (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ψ.hom =
    (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map φ.hom ≫
      (p.naturality f.op.toLoc).inv.toNatTrans.app b ≫
        (p.naturality f.op.toLoc).hom.toNatTrans.app b ≫
          (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ψ.hom := by
    rw [htail]
  rw [hmid]
  simp only [Category.assoc]
  repeat (conv_rhs => erw [Category.assoc])
  congr

private lemma eqToHom_conj_natIso_gen {C C' D D' : Type*} [Category C] [Category C']
    [Category D] [Category D'] {HU : C ⥤ C'} {Fp : C' ⥤ D'} {FS : C ⥤ D} {HW : D ⥤ D'}
    (η : HU ⋙ Fp ≅ FS ⋙ HW) {x y : C} (h : x = y) :
    HW.map (eqToHom (congrArg FS.obj h)) =
      η.inv.app x ≫ eqToHom (congrArg Fp.obj (congrArg HU.obj h)) ≫ η.hom.app y := by
  have hN := η.inv.naturality (eqToHom h)
  simp only [Functor.comp_map] at hN
  rw [eqToHom_map FS h, eqToHom_map HU h, eqToHom_map Fp (congrArg HU.obj h)] at hN
  have hid : η.inv.app y ≫ η.hom.app y = 𝟙 _ := by
    have h0 := congrArg (fun α => α.app y) (Iso.inv_hom_id η)
    simpa using h0
  have h2 := congrArg (· ≫ η.hom.app y) hN
  simp only [Category.assoc, hid, Category.comp_id] at h2
  exact h2

private lemma chain_conj_eq_gen {D : Type*} [Category D] {o1 o2 o3 o4 o5 o6 o7 o8 : D}
    (a : o1 ⟶ o2) (b : o2 ⟶ o3) (m : o3 ⟶ o6) (x : o3 ⟶ o4) (e : o4 ⟶ o5)
    (y : o5 ⟶ o6) (f : o6 ⟶ o7) (g : o7 ⟶ o8) (hm : m = x ≫ e ≫ y) :
    a ≫ ((b ≫ m ≫ f) ≫ g) = (a ≫ b ≫ x) ≫ e ≫ y ≫ f ≫ g := by
  rw [hm]
  simp only [Category.assoc]

private lemma compTriple_map_iso_natIso_gen {C C' D D' : Type*} [Category C] [Category C']
    [Category D] [Category D'] {HU : C ⥤ C'} {Fp : C' ⥤ D'} {FS : C ⥤ D} {HW : D ⥤ D'}
    (η : HU ⋙ Fp ≅ FS ⋙ HW) {Z W1 W2 : CategoricalPullback FS FS}
    (hZfst : Z.fst = W1.fst) (hZsnd : Z.snd = W2.snd) (hmid0 : W1.snd = W2.fst)
    (hiso : eqToHom (congrArg FS.obj hZfst).symm ≫ Z.iso.hom ≫
        eqToHom (congrArg FS.obj hZsnd) =
      W1.iso.hom ≫ eqToHom (congrArg FS.obj hmid0) ≫ W2.iso.hom) :
    eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst)).symm ≫
        ((η.hom.app Z.fst ≫ HW.map Z.iso.hom ≫ η.inv.app Z.snd) ≫
          eqToHom (congrArg Fp.obj (congrArg HU.obj hZsnd))) =
      (η.hom.app W1.fst ≫ HW.map W1.iso.hom ≫ η.inv.app W1.snd) ≫
        eqToHom (congrArg Fp.obj (congrArg HU.obj hmid0)) ≫
        (η.hom.app W2.fst ≫ HW.map W2.iso.hom ≫ η.inv.app W2.snd) := by
  have hn1 := η.hom.naturality (eqToHom hZfst)
  simp only [Functor.comp_map, eqToHom_map] at hn1
  have hn2 := η.inv.naturality (eqToHom hZsnd)
  simp only [Functor.comp_map, eqToHom_map] at hn2
  have hmidc := eqToHom_conj_natIso_gen η hmid0
  have ht : ∀ {a b : D'} (h : a = b), eqToHom h ≫ eqToHom h.symm = 𝟙 a := by
    intro a b h; cases h; simp
  have ht' : ∀ {a b : D'} (h : a = b), eqToHom h.symm ≫ eqToHom h = 𝟙 b := by
    intro a b h; cases h; simp
  have htD : ∀ {a b : D} (h : a = b), eqToHom h ≫ eqToHom h.symm = 𝟙 a := by
    intro a b h; cases h; simp
  have htDsymm : ∀ {a b : D} (h : a = b), eqToHom h.symm ≫ eqToHom h = 𝟙 b := by
    intro a b h; cases h; simp
  have step1 : eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst)).symm ≫ η.hom.app Z.fst =
      η.hom.app W1.fst ≫ eqToHom (congrArg HW.obj (congrArg FS.obj hZfst).symm) := by
    calc eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst)).symm ≫ η.hom.app Z.fst
        = eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst)).symm ≫ η.hom.app Z.fst ≫
            (eqToHom (congrArg HW.obj (congrArg FS.obj hZfst)) ≫
              eqToHom (congrArg HW.obj (congrArg FS.obj hZfst)).symm) := by
          rw [ht]; simp only [Category.comp_id]
      _ = eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst)).symm ≫
            (η.hom.app Z.fst ≫ eqToHom (congrArg HW.obj (congrArg FS.obj hZfst))) ≫
            eqToHom (congrArg HW.obj (congrArg FS.obj hZfst)).symm := by
          simp only [Category.assoc]
      _ = eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst)).symm ≫
            (eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst)) ≫ η.hom.app W1.fst) ≫
            eqToHom (congrArg HW.obj (congrArg FS.obj hZfst)).symm := by
          rw [← hn1]
      _ = (eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst)).symm ≫
            eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst))) ≫
            η.hom.app W1.fst ≫ eqToHom (congrArg HW.obj (congrArg FS.obj hZfst)).symm := by
          simp only [Category.assoc]
      _ = η.hom.app W1.fst ≫ eqToHom (congrArg HW.obj (congrArg FS.obj hZfst).symm) := by
          rw [ht']; simp only [Category.id_comp]
  have hiso_exp0 : Z.iso.hom =
      eqToHom (congrArg FS.obj hZfst) ≫ W1.iso.hom ≫ eqToHom (congrArg FS.obj hmid0) ≫
        W2.iso.hom ≫ eqToHom (congrArg FS.obj hZsnd).symm := by
    calc Z.iso.hom
        = (eqToHom (congrArg FS.obj hZfst) ≫ eqToHom (congrArg FS.obj hZfst).symm) ≫
            Z.iso.hom ≫ (eqToHom (congrArg FS.obj hZsnd) ≫
            eqToHom (congrArg FS.obj hZsnd).symm) := by
          rw [htD, htD]; simp only [Category.id_comp, Category.comp_id]
      _ = eqToHom (congrArg FS.obj hZfst) ≫
            (eqToHom (congrArg FS.obj hZfst).symm ≫ Z.iso.hom ≫
              eqToHom (congrArg FS.obj hZsnd)) ≫
            eqToHom (congrArg FS.obj hZsnd).symm := by
          simp only [Category.assoc]
      _ = eqToHom (congrArg FS.obj hZfst) ≫
            (W1.iso.hom ≫ eqToHom (congrArg FS.obj hmid0) ≫ W2.iso.hom) ≫
            eqToHom (congrArg FS.obj hZsnd).symm := by
          rw [hiso]
      _ = eqToHom (congrArg FS.obj hZfst) ≫ W1.iso.hom ≫ eqToHom (congrArg FS.obj hmid0) ≫
            W2.iso.hom ≫ eqToHom (congrArg FS.obj hZsnd).symm := by
          simp only [Category.assoc]
  have hiso_exp := congrArg HW.map hiso_exp0
  simp only [Functor.map_comp] at hiso_exp
  have cancel1 : eqToHom (congrArg HW.obj (congrArg FS.obj hZfst).symm) ≫
      HW.map (eqToHom (congrArg FS.obj hZfst)) = 𝟙 _ := by
    rw [← eqToHom_map HW (congrArg FS.obj hZfst).symm, ← Functor.map_comp, htDsymm]
    simp
  have cancel2 : HW.map (eqToHom (congrArg FS.obj hZsnd).symm) ≫ η.inv.app Z.snd ≫
      eqToHom (congrArg Fp.obj (congrArg HU.obj hZsnd)) = η.inv.app W2.snd := by
    calc HW.map (eqToHom (congrArg FS.obj hZsnd).symm) ≫ η.inv.app Z.snd ≫
          eqToHom (congrArg Fp.obj (congrArg HU.obj hZsnd))
        = HW.map (eqToHom (congrArg FS.obj hZsnd).symm) ≫
            (η.inv.app Z.snd ≫ eqToHom (congrArg Fp.obj (congrArg HU.obj hZsnd))) := by
          simp only [Category.assoc]
      _ = HW.map (eqToHom (congrArg FS.obj hZsnd).symm) ≫
            (eqToHom (congrArg HW.obj (congrArg FS.obj hZsnd)) ≫ η.inv.app W2.snd) := by
          rw [← hn2]
      _ = (HW.map (eqToHom (congrArg FS.obj hZsnd).symm) ≫
            eqToHom (congrArg HW.obj (congrArg FS.obj hZsnd))) ≫ η.inv.app W2.snd := by
          simp only [Category.assoc]
      _ = η.inv.app W2.snd := by
          have hc : HW.map (eqToHom (congrArg FS.obj hZsnd).symm) ≫
              eqToHom (congrArg HW.obj (congrArg FS.obj hZsnd)) = 𝟙 _ := by
            rw [← eqToHom_map HW (congrArg FS.obj hZsnd), ← Functor.map_comp, htDsymm]
            simp
          rw [hc]; simp only [Category.id_comp]
  calc eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst)).symm ≫
          ((η.hom.app Z.fst ≫ HW.map Z.iso.hom ≫ η.inv.app Z.snd) ≫
            eqToHom (congrArg Fp.obj (congrArg HU.obj hZsnd)))
      = (eqToHom (congrArg Fp.obj (congrArg HU.obj hZfst)).symm ≫ η.hom.app Z.fst) ≫
          HW.map Z.iso.hom ≫ η.inv.app Z.snd ≫
          eqToHom (congrArg Fp.obj (congrArg HU.obj hZsnd)) := by
        simp only [Category.assoc]
    _ = η.hom.app W1.fst ≫ eqToHom (congrArg HW.obj (congrArg FS.obj hZfst).symm) ≫
          HW.map Z.iso.hom ≫ η.inv.app Z.snd ≫
          eqToHom (congrArg Fp.obj (congrArg HU.obj hZsnd)) := by
        rw [step1]; simp only [Category.assoc]
    _ = η.hom.app W1.fst ≫
          ((eqToHom (congrArg HW.obj (congrArg FS.obj hZfst).symm) ≫
            HW.map (eqToHom (congrArg FS.obj hZfst))) ≫
            HW.map W1.iso.hom ≫ HW.map (eqToHom (congrArg FS.obj hmid0)) ≫
            HW.map W2.iso.hom ≫ HW.map (eqToHom (congrArg FS.obj hZsnd).symm)) ≫
          η.inv.app Z.snd ≫ eqToHom (congrArg Fp.obj (congrArg HU.obj hZsnd)) := by
        rw [hiso_exp]; simp only [Category.assoc]
    _ = η.hom.app W1.fst ≫
          (HW.map W1.iso.hom ≫ HW.map (eqToHom (congrArg FS.obj hmid0)) ≫
            HW.map W2.iso.hom ≫ HW.map (eqToHom (congrArg FS.obj hZsnd).symm)) ≫
          η.inv.app Z.snd ≫ eqToHom (congrArg Fp.obj (congrArg HU.obj hZsnd)) := by
        rw [cancel1]
        conv_lhs => erw [Category.id_comp]
    _ = (η.hom.app W1.fst ≫ HW.map W1.iso.hom ≫ η.inv.app W1.snd) ≫
          eqToHom (congrArg Fp.obj (congrArg HU.obj hmid0)) ≫
          (η.hom.app W2.fst ≫ HW.map W2.iso.hom ≫ η.inv.app W2.snd) := by
        rw [hmidc]
        simp only [Category.assoc]
        rw [cancel2]

private lemma map_iso_hom_expand_gen {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) {S X : Scheme.{u}} (f : X ⟶ S)
    (w : CategoricalPullback (p.app ⟨Opposite.op S⟩).toFunctor
      (p.app ⟨Opposite.op S⟩).toFunctor) :
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj w).iso.hom =
      (p.naturality f.op.toLoc).hom.toNatTrans.app w.fst ≫
        (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map w.iso.hom ≫
        (p.naturality f.op.toLoc).inv.toNatTrans.app w.snd := by
  rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]

private lemma compTriple_map_iso_gen {W : StackInGroupoids.{u}} {U X : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space)
    (xX : X ⟶ pullback (yoneda.preimage (π.a ≫ R.toBase))
      (yoneda.preimage (π.a ≫ R.toSource)))
    (hfst : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
        (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase))
          (yoneda.preimage (π.a ≫ R.toSource)))))).fst =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
        (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase))
          (yoneda.preimage (π.a ≫ R.toSource))))
          ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase))
            (yoneda.preimage (π.a ≫ R.toSource)))) ≫
            pullback.fst _ _)))).fst)
    (hsnd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
        (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase))
          (yoneda.preimage (π.a ≫ R.toSource)))))).snd =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
        (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase))
          (yoneda.preimage (π.a ≫ R.toSource))))
          ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase))
            (yoneda.preimage (π.a ≫ R.toSource)))) ≫
            pullback.snd _ _)))).snd)
    (hmid : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
        (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase))
          (yoneda.preimage (π.a ≫ R.toSource))))
          ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase))
            (yoneda.preimage (π.a ≫ R.toSource)))) ≫
            pullback.fst _ _)))).snd =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
        (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase))
          (yoneda.preimage (π.a ≫ R.toSource))))
          ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase))
            (yoneda.preimage (π.a ≫ R.toSource)))) ≫
            pullback.snd _ _)))).fst) :
    eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hfst.symm) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
          (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase))
            (yoneda.preimage (π.a ≫ R.toSource)))))).iso.hom ≫
        eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hsnd) =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
        (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase))
          (yoneda.preimage (π.a ≫ R.toSource))))
          ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase))
            (yoneda.preimage (π.a ≫ R.toSource)))) ≫
            pullback.fst _ _)))).iso.hom ≫
        eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
          (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase))
            (yoneda.preimage (π.a ≫ R.toSource))))
            ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase))
              (yoneda.preimage (π.a ≫ R.toSource)))) ≫
              pullback.snd _ _)))).iso.hom := by
  set FS := (p.app ⟨Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))⟩).toFunctor
  set η := p.naturality xX.op.toLoc
  have hmid0 : (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ pullback.fst _ _))).snd = (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ pullback.snd _ _))).fst :=
    pt_eq_of_pt_eq _ _ (by
      rw [pt_snd_objOf_a_app p R π, pt_fst_objOf_a_app p R π,
        Category.assoc, Category.assoc, pullback.condition])
  have hiso : eqToHom (congrArg FS.obj (compTriple_fst p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))))).symm ≫
        (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))).iso.hom ≫ eqToHom (congrArg FS.obj (compTriple_snd p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))))) =
      (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ pullback.fst _ _))).iso.hom ≫ eqToHom (congrArg FS.obj hmid0) ≫ (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ pullback.snd _ _))).iso.hom := by
    rw [compTriple_iso_hom p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))]
    rw [show eqToHom (congrArg FS.obj (compTriple_fst p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))))).symm = 𝟙 _
          from eqToHom_refl _ _,
      show eqToHom (congrArg FS.obj (compTriple_snd p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))))) = 𝟙 _
          from eqToHom_refl _ _]
    conv_lhs => erw [Category.id_comp, Category.comp_id]
  have hgen := compTriple_map_iso_natIso_gen (Cat.Hom.toNatIso η)
    (compTriple_fst p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))) (compTriple_snd p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))) hmid0 hiso
  rw [map_iso_hom_expand_gen p xX (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))), map_iso_hom_expand_gen p xX (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ pullback.fst _ _))),
    map_iso_hom_expand_gen p xX (R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ pullback.snd _ _)))]
  exact hgen

private lemma pointOf_eq_of_components_gen {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p) {X : Scheme.{u}}
    (x y w1 φX w2 ψX : CategoricalPullback (p.app ⟨Opposite.op X⟩).toFunctor
      (p.app ⟨Opposite.op X⟩).toFunctor)
    (α : w1 ≅ φX) (β : w2 ≅ ψX)
    (hxfst : x.fst = w1.fst) (hxsnd : x.snd = w2.snd)
    (hyfst : y.fst = φX.fst) (hysnd : y.snd = ψX.snd)
    (hmid : w1.snd = w2.fst) (hmid2 : φX.snd = ψX.fst)
    (hx1T : eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hxfst.symm) ≫ x.iso.hom ≫
        eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hxsnd) =
      w1.iso.hom ≫ eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid) ≫ w2.iso.hom)
    (hy2T : eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hyfst.symm) ≫ y.iso.hom ≫
        eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hysnd) =
      φX.iso.hom ≫ eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid2) ≫ ψX.iso.hom) :
    R.pointOf x = R.pointOf y := by
  have hdiscrete : ∀ {a b : (schemeStack U).toSchPseudofunctor.obj ⟨Opposite.op X⟩}
      (i j : a ⟶ b), i = j := by
    intro a b i j
    cases i with | mk i => cases j with | mk j => congr
  have hαsnd : α.hom.snd ≫ eqToHom hmid2 = eqToHom hmid ≫ β.hom.fst := hdiscrete _ _
  have hmidF : (p.app ⟨Opposite.op X⟩).toFunctor.map α.hom.snd ≫
        eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid2) =
      eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid) ≫
        (p.app ⟨Opposite.op X⟩).toFunctor.map β.hom.fst := by
    have h := congrArg (p.app ⟨Opposite.op X⟩).toFunctor.map hαsnd
    exact (congrArg ((p.app ⟨Opposite.op X⟩).toFunctor.map α.hom.snd ≫ ·)
        (eqToHom_map (p.app ⟨Opposite.op X⟩).toFunctor hmid2).symm).trans
      (((p.app ⟨Opposite.op X⟩).toFunctor.map_comp _ _).symm.trans
        (h.trans (((p.app ⟨Opposite.op X⟩).toFunctor.map_comp _ _).trans
          (congrArg (· ≫ (p.app ⟨Opposite.op X⟩).toFunctor.map β.hom.fst)
            (eqToHom_map (p.app ⟨Opposite.op X⟩).toFunctor hmid)))))
  set eαfst : w1.fst ≅ φX.fst := ⟨α.hom.fst, α.inv.fst,
    by have h := congrArg CategoricalPullback.Hom.fst α.hom_inv_id; simpa using h,
    by have h := congrArg CategoricalPullback.Hom.fst α.inv_hom_id; simpa using h⟩ with heαfstdef
  set eβsnd : w2.snd ≅ ψX.snd := ⟨β.hom.snd, β.inv.snd,
    by have h := congrArg CategoricalPullback.Hom.snd β.hom_inv_id; simpa using h,
    by have h := congrArg CategoricalPullback.Hom.snd β.inv_hom_id; simpa using h⟩ with heβsnddef
  set eₗ : x.fst ≅ y.fst := eqToIso hxfst ≪≫ eαfst ≪≫ eqToIso hyfst.symm with heₗdef
  set eᵣ : x.snd ≅ y.snd := eqToIso hxsnd ≪≫ eβsnd ≪≫ eqToIso hysnd.symm with heᵣdef
  set a1 : (p.app ⟨Opposite.op X⟩).toFunctor.obj x.fst ≅
      (p.app ⟨Opposite.op X⟩).toFunctor.obj w1.fst :=
    eqToIso (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hxfst) with ha1def
  set a2 : (p.app ⟨Opposite.op X⟩).toFunctor.obj x.snd ≅
      (p.app ⟨Opposite.op X⟩).toFunctor.obj w2.snd :=
    eqToIso (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hxsnd) with ha2def
  set b1 : (p.app ⟨Opposite.op X⟩).toFunctor.obj y.fst ≅
      (p.app ⟨Opposite.op X⟩).toFunctor.obj φX.fst :=
    eqToIso (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hyfst) with hb1def
  set b2 : (p.app ⟨Opposite.op X⟩).toFunctor.obj y.snd ≅
      (p.app ⟨Opposite.op X⟩).toFunctor.obj ψX.snd :=
    eqToIso (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hysnd) with hb2def
  have hx1 : a1.inv ≫ x.iso.hom ≫ a2.hom =
      w1.iso.hom ≫ eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid) ≫
        w2.iso.hom := hx1T
  have hy2 : b1.inv ≫ y.iso.hom ≫ b2.hom =
      φX.iso.hom ≫ eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid2) ≫
        ψX.iso.hom := hy2T
  have hexpₗ : (p.app ⟨Opposite.op X⟩).toFunctor.map eₗ.hom =
      a1.hom ≫ (p.app ⟨Opposite.op X⟩).toFunctor.map α.hom.fst ≫ b1.inv := by
    simp only [heₗdef, ha1def, hb1def, heαfstdef, Iso.trans_hom, eqToIso.hom, eqToIso.inv,
      Functor.map_comp, eqToHom_map, Category.assoc]
  have hexpᵣ : (p.app ⟨Opposite.op X⟩).toFunctor.map eᵣ.hom =
      a2.hom ≫ (p.app ⟨Opposite.op X⟩).toFunctor.map β.hom.snd ≫ b2.inv := by
    simp only [heᵣdef, ha2def, hb2def, heβsnddef, Iso.trans_hom, eqToIso.hom, eqToIso.inv,
      Functor.map_comp, eqToHom_map, Category.assoc]
  have hy2' : b1.inv ≫ y.iso.hom =
      (φX.iso.hom ≫ eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid2) ≫
        ψX.iso.hom) ≫ b2.inv := by
    have h := congrArg (· ≫ b2.inv) hy2
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  have hx1' : x.iso.hom ≫ a2.hom =
      a1.hom ≫ (w1.iso.hom ≫ eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid) ≫
        w2.iso.hom) := by
    have h := congrArg (a1.hom ≫ ·) hx1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp] using h
  apply (R.pointOf_eq_iff).2
  refine ⟨CategoricalPullback.mkIso eₗ eᵣ ?_⟩
  calc (p.app ⟨Opposite.op X⟩).toFunctor.map eₗ.hom ≫ y.iso.hom
      = a1.hom ≫ (p.app ⟨Opposite.op X⟩).toFunctor.map α.hom.fst ≫
          φX.iso.hom ≫ eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid2) ≫
            ψX.iso.hom ≫ b2.inv := by
        simp only [hexpₗ, Category.assoc, hy2']
    _ = a1.hom ≫ w1.iso.hom ≫ (p.app ⟨Opposite.op X⟩).toFunctor.map α.hom.snd ≫
          eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid2) ≫
            ψX.iso.hom ≫ b2.inv := by
        simp only [Category.assoc, CategoricalPullback.Hom.w_assoc]
    _ = a1.hom ≫ w1.iso.hom ≫
          eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid) ≫
            (p.app ⟨Opposite.op X⟩).toFunctor.map β.hom.fst ≫ ψX.iso.hom ≫ b2.inv := by
        exact congrArg (a1.hom ≫ w1.iso.hom ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ ψX.iso.hom ≫ b2.inv) hmidF).trans (Category.assoc _ _ _)))
    _ = a1.hom ≫ w1.iso.hom ≫
          eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid) ≫
            w2.iso.hom ≫ (p.app ⟨Opposite.op X⟩).toFunctor.map β.hom.snd ≫ b2.inv := by
        simp only [Category.assoc, CategoricalPullback.Hom.w_assoc]
    _ = x.iso.hom ≫ (p.app ⟨Opposite.op X⟩).toFunctor.map eᵣ.hom := by
        simp only [← Category.assoc, hexpᵣ, hx1']


private lemma pointOf_compTriple_id_gen {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep p p)
    (π : EtalePresentation R.space)
    {T X : Scheme.{u}}
    (a b c : (schemeStack U).toSchPseudofunctor.obj ⟨Opposite.op T⟩)
    (φ : (p.app ⟨Opposite.op T⟩).toFunctor.obj a ≅
      (p.app ⟨Opposite.op T⟩).toFunctor.obj b)
    (ψ : (p.app ⟨Opposite.op T⟩).toFunctor.obj b ≅
      (p.app ⟨Opposite.op T⟩).toFunctor.obj c)
    (f : X ⟶ T) (uφ uψ : X ⟶ π.U)
    (hlφ : yoneda.map uφ ≫ π.a =
      yoneda.map f ≫ yonedaEquiv.symm (R.pointOf ⟨a, b, φ⟩))
    (hlψ : yoneda.map uψ ≫ π.a =
      yoneda.map f ≫ yonedaEquiv.symm (R.pointOf ⟨b, c, ψ⟩))
    (xX : X ⟶ pullback (yoneda.preimage (π.a ≫ R.toBase))
      (yoneda.preimage (π.a ≫ R.toSource)))
    (hx1 : xX ≫ pullback.fst (yoneda.preimage (π.a ≫ R.toBase))
      (yoneda.preimage (π.a ≫ R.toSource)) = uφ)
    (hx2 : xX ≫ pullback.snd (yoneda.preimage (π.a ≫ R.toBase))
      (yoneda.preimage (π.a ≫ R.toSource)) = uψ) :
    R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
        (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase))
          (yoneda.preimage (π.a ≫ R.toSource)))))) =
      R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj
        ⟨a, c, φ ≪≫ ψ⟩) := by
  set w1 := R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ pullback.fst (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) with hw1def
  set w2 := R.objOf (π.a.app (Opposite.op (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ pullback.snd (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) with hw2def
  set w1X := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj w1 with hw1Xdef
  set w2X := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj w2 with hw2Xdef
  set φX := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, b, φ⟩ with hφXdef
  set ψX := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨b, c, ψ⟩ with hψXdef
  have hαpoint : R.pointOf w1X = R.pointOf φX :=
    pointOf_objOf_map_gen p R π ⟨a, b, φ⟩ f
      ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ pullback.fst (yoneda.preimage (π.a ≫ R.toBase))
        (yoneda.preimage (π.a ≫ R.toSource))) xX uφ hlφ (by
        simp only [Category.id_comp]; exact hx1)
  have hβpoint : R.pointOf w2X = R.pointOf ψX :=
    pointOf_objOf_map_gen p R π ⟨b, c, ψ⟩ f
      ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ pullback.snd (yoneda.preimage (π.a ≫ R.toBase))
        (yoneda.preimage (π.a ≫ R.toSource))) xX uψ hlψ (by
        simp only [Category.id_comp]; exact hx2)
  have hmid : w1X.snd = w2X.fst := by
    apply pt_eq_of_pt_eq
    calc pt (yoneda.obj U) w1X.snd
        = xX ≫ pt (yoneda.obj U) w1.snd := pt_map_snd p xX w1
      _ = xX ≫ (pullback.fst (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))) ≫ (yoneda.preimage (π.a ≫ R.toBase)) := by
          have h := pt_snd_objOf_a_app p R π ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ (pullback.fst (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))
          rw [hw1def]
          simpa using congrArg (xX ≫ ·) h
      _ = xX ≫ (pullback.snd (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))) ≫ (yoneda.preimage (π.a ≫ R.toSource)) := by
          simp only [Category.assoc, pullback.condition]
      _ = xX ≫ pt (yoneda.obj U) w2.fst := by
          have h := pt_fst_objOf_a_app p R π ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ (pullback.snd (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))
          rw [hw2def]
          simpa using (congrArg (xX ≫ ·) h).symm
      _ = pt (yoneda.obj U) w2X.fst := (pt_map_fst p xX w2).symm
  have hmid2 : φX.snd = ψX.fst := by
    apply pt_eq_of_pt_eq
    calc pt (yoneda.obj U) φX.snd
        = f ≫ pt (yoneda.obj U) b := pt_map_snd p f ⟨a, b, φ⟩
      _ = pt (yoneda.obj U) ψX.fst := (pt_map_fst p f ⟨b, c, ψ⟩).symm
  set X1 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj
    (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))) with hX1def
  set X2 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, c, φ ≪≫ ψ⟩ with hX2def
  have hxfst : X1.fst = w1X.fst := by
    apply pt_eq_of_pt_eq
    have hpt1 : pt (yoneda.obj U) (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))).fst =
        (pullback.fst (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))) ≫ (yoneda.preimage (π.a ≫ R.toSource)) := by
      have h := pt_fst_objOf_a_app p R π ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ (pullback.fst (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))
      rw [compTriple_fst]
      simpa using h
    calc pt (yoneda.obj U) X1.fst
        = xX ≫ pt (yoneda.obj U) (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))).fst := pt_map_fst p xX _
      _ = xX ≫ (pullback.fst (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))) ≫ (yoneda.preimage (π.a ≫ R.toSource)) := by rw [hpt1]
      _ = xX ≫ pt (yoneda.obj U) w1.fst := by
          have h := pt_fst_objOf_a_app p R π ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ (pullback.fst (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))
          rw [hw1def]
          simpa using (congrArg (xX ≫ ·) h).symm
      _ = pt (yoneda.obj U) w1X.fst := (pt_map_fst p xX w1).symm
  have hxsnd : X1.snd = w2X.snd := by
    apply pt_eq_of_pt_eq
    have hpt2 : pt (yoneda.obj U) (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))).snd =
        (pullback.snd (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))) ≫ (yoneda.preimage (π.a ≫ R.toBase)) := by
      have h := pt_snd_objOf_a_app p R π ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ (pullback.snd (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))
      rw [compTriple_snd]
      simpa using h
    calc pt (yoneda.obj U) X1.snd
        = xX ≫ pt (yoneda.obj U) (compTriple p R π (𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))).snd := pt_map_snd p xX _
      _ = xX ≫ (pullback.snd (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))) ≫ (yoneda.preimage (π.a ≫ R.toBase)) := by rw [hpt2]
      _ = xX ≫ pt (yoneda.obj U) w2.snd := by
          have h := pt_snd_objOf_a_app p R π ((𝟙 (pullback (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource)))) ≫ (pullback.snd (yoneda.preimage (π.a ≫ R.toBase)) (yoneda.preimage (π.a ≫ R.toSource))))
          rw [hw2def]
          simpa using (congrArg (xX ≫ ·) h).symm
      _ = pt (yoneda.obj U) w2X.snd := (pt_map_snd p xX w2).symm
  have hyfst : X2.fst = φX.fst := by
    apply pt_eq_of_pt_eq
    calc pt (yoneda.obj U) X2.fst
        = f ≫ pt (yoneda.obj U) a := pt_map_fst p f ⟨a, c, φ ≪≫ ψ⟩
      _ = pt (yoneda.obj U) φX.fst := (pt_map_fst p f ⟨a, b, φ⟩).symm
  have hysnd : X2.snd = ψX.snd := by
    apply pt_eq_of_pt_eq
    calc pt (yoneda.obj U) X2.snd
        = f ≫ pt (yoneda.obj U) c := pt_map_snd p f ⟨a, c, φ ≪≫ ψ⟩
      _ = pt (yoneda.obj U) ψX.snd := (pt_map_snd p f ⟨b, c, ψ⟩).symm
  have hx1T : eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hxfst.symm) ≫ X1.iso.hom ≫
        eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hxsnd) =
      w1X.iso.hom ≫ eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid) ≫ w2X.iso.hom :=
    compTriple_map_iso_gen p R π xX hxfst hxsnd hmid
  have hy2T : eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hyfst.symm) ≫ X2.iso.hom ≫
        eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hysnd) =
      φX.iso.hom ≫ eqToHom (congrArg (p.app ⟨Opposite.op X⟩).toFunctor.obj hmid2) ≫ ψX.iso.hom :=
    mapIso_comp_gen p a b c φ ψ f hmid2 hyfst hysnd
  obtain ⟨α⟩ := (R.pointOf_eq_iff).1 hαpoint
  obtain ⟨β⟩ := (R.pointOf_eq_iff).1 hβpoint
  exact pointOf_eq_of_components_gen p R X1 X2 w1X φX w2X ψX α β hxfst hxsnd hyfst hysnd
    hmid hmid2 hx1T hy2T

private lemma pbIsoAlong_comp_eq_gen {U U' V0 S0 S P : Scheme.{u}} (q : U' ⟶ U)
    {s0 t0 : V0 ⟶ U} (e0 : pullback q s0 ≅ pullback q t0)
    (he0 : e0.hom ≫ pullback.snd q t0 = pullback.snd q s0)
    {p1 p2 : S0 ⟶ V0} {fS : S ⟶ S0} {gS : P ⟶ S} {u3 : S ⟶ V0}
    (h1S : (fS ≫ p1) ≫ t0 = (fS ≫ p2) ≫ s0)
    (h2S : (fS ≫ p2) ≫ t0 = u3 ≫ t0)
    (hA3s : u3 ≫ s0 = (fS ≫ p1) ≫ s0)
    (h1cond : (pbIsoAlong q e0 he0 (fS ≫ p1) ≪≫
        (eqToIso (congrArg (fun r => pullback q r) h1S) ≪≫
          pbIsoAlong q e0 he0 (fS ≫ p2))).hom ≫
        pullback.snd q ((fS ≫ p2) ≫ t0) = pullback.snd q ((fS ≫ p1) ≫ s0))
    (h13cond : (eqToIso (congrArg (fun r => pullback q r) hA3s.symm) ≪≫
        pbIsoAlong q e0 he0 u3 ≪≫
        eqToIso (congrArg (fun r => pullback q r) h2S.symm)).hom ≫
        pullback.snd q ((fS ≫ p2) ≫ t0) = pullback.snd q ((fS ≫ p1) ≫ s0))
    (heteqS : pbIsoAlong q e0 he0 (fS ≫ p1) ≪≫
        (eqToIso (congrArg (fun r => pullback q r) h1S) ≪≫ pbIsoAlong q e0 he0 (fS ≫ p2)) =
      eqToIso (congrArg (fun r => pullback q r) hA3s.symm) ≪≫
        pbIsoAlong q e0 he0 u3 ≪≫
        eqToIso (congrArg (fun r => pullback q r) h2S.symm))
    (h1P : (gS ≫ (fS ≫ p1)) ≫ t0 = (gS ≫ (fS ≫ p2)) ≫ s0)
    (h2P : (gS ≫ (fS ≫ p2)) ≫ t0 = (gS ≫ u3) ≫ t0)
    (h3P : (gS ≫ u3) ≫ s0 = (gS ≫ (fS ≫ p1)) ≫ s0) :
    pbIsoAlong q e0 he0 (gS ≫ (fS ≫ p1)) ≪≫
        (eqToIso (congrArg (fun r => pullback q r) h1P) ≪≫
          pbIsoAlong q e0 he0 (gS ≫ (fS ≫ p2))) =
      eqToIso (congrArg (fun r => pullback q r) h3P.symm) ≪≫
        pbIsoAlong q e0 he0 (gS ≫ u3) ≪≫
        eqToIso (congrArg (fun r => pullback q r) h2P.symm) := by
  have ecompP_eq : pbIsoAlong q e0 he0 (gS ≫ (fS ≫ p1)) ≪≫
        (eqToIso (congrArg (fun r => pullback q r) h1P) ≪≫
          pbIsoAlong q e0 he0 (gS ≫ (fS ≫ p2))) =
      eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p1) s0)) ≪≫
        pbIsoAlong q (pbIsoAlong q e0 he0 (fS ≫ p1) ≪≫
          (eqToIso (congrArg (fun r => pullback q r) h1S) ≪≫ pbIsoAlong q e0 he0 (fS ≫ p2)))
          h1cond gS ≪≫
        eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p2) t0)).symm := by
    have hmid3 : (eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p1) t0).symm) ≪≫
          eqToIso (congrArg (fun r => pullback q r) h1P)) ≪≫
          eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p2) s0)) =
        eqToIso (congrArg (fun r => pullback q r) (congrArg (gS ≫ ·) h1S)) := by
      rw [Iso.trans_assoc, eqToIso_trans, eqToIso_trans]
    calc pbIsoAlong q e0 he0 (gS ≫ (fS ≫ p1)) ≪≫
          (eqToIso (congrArg (fun r => pullback q r) h1P) ≪≫
            pbIsoAlong q e0 he0 (gS ≫ (fS ≫ p2)))
        = eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p1) s0)) ≪≫
            pbIsoAlong q (pbIsoAlong q e0 he0 (fS ≫ p1)) (pbIsoAlong_hom_snd q e0 he0 (fS ≫ p1)) gS ≪≫
            eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p1) t0).symm) ≪≫
            eqToIso (congrArg (fun r => pullback q r) h1P) ≪≫
            eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p2) s0)) ≪≫
            pbIsoAlong q (pbIsoAlong q e0 he0 (fS ≫ p2)) (pbIsoAlong_hom_snd q e0 he0 (fS ≫ p2)) gS ≪≫
            eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p2) t0)).symm := by
          simp only [pbIsoAlong_comp_gen, Iso.trans_assoc]
      _ = eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p1) s0)) ≪≫
            pbIsoAlong q (pbIsoAlong q e0 he0 (fS ≫ p1)) (pbIsoAlong_hom_snd q e0 he0 (fS ≫ p1)) gS ≪≫
            eqToIso (congrArg (fun r => pullback q r) (congrArg (gS ≫ ·) h1S)) ≪≫
            pbIsoAlong q (pbIsoAlong q e0 he0 (fS ≫ p2)) (pbIsoAlong_hom_snd q e0 he0 (fS ≫ p2)) gS ≪≫
            eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p2) t0)).symm := by
          rw [← Iso.trans_assoc _ (eqToIso (congrArg (fun r => pullback q r) h1P)) _,
            ← Iso.trans_assoc _ (eqToIso (congrArg (fun r => pullback q r)
              (Category.assoc gS (fS ≫ p2) s0))) _, hmid3]
      _ = eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p1) s0)) ≪≫
            pbIsoAlong q (pbIsoAlong q e0 he0 (fS ≫ p1) ≪≫
              (eqToIso (congrArg (fun r => pullback q r) h1S) ≪≫ pbIsoAlong q e0 he0 (fS ≫ p2)))
              h1cond gS ≪≫
            eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p2) t0)).symm := by
          rw [pbIsoAlong_trans_gen q (pbIsoAlong q e0 he0 (fS ≫ p1))
              (pbIsoAlong_hom_snd q e0 he0 (fS ≫ p1))
              (eqToIso (congrArg (fun r => pullback q r) h1S) ≪≫ pbIsoAlong q e0 he0 (fS ≫ p2))
              (by simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, pbIsoAlong_hom_snd,
                eqToHom_pullback_snd q h1S]) h1cond gS,
            pbIsoAlong_trans_gen q (eqToIso (congrArg (fun r => pullback q r) h1S))
              (by simp only [eqToIso.hom]; exact eqToHom_pullback_snd q h1S)
              (pbIsoAlong q e0 he0 (fS ≫ p2)) (pbIsoAlong_hom_snd q e0 he0 (fS ≫ p2))
              (by simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, pbIsoAlong_hom_snd,
                eqToHom_pullback_snd q h1S]) gS,
            pbIsoAlong_eqToIso_gen q h1S
              (by simp only [eqToIso.hom]; exact eqToHom_pullback_snd q h1S) gS]
          simp only [Iso.trans_assoc]
  have e13P_eq : eqToIso (congrArg (fun r => pullback q r) h3P.symm) ≪≫
        pbIsoAlong q e0 he0 (gS ≫ u3) ≪≫
        eqToIso (congrArg (fun r => pullback q r) h2P.symm) =
      eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p1) s0)) ≪≫
        pbIsoAlong q (eqToIso (congrArg (fun r => pullback q r) hA3s.symm) ≪≫
          pbIsoAlong q e0 he0 u3 ≪≫
          eqToIso (congrArg (fun r => pullback q r) h2S.symm)) h13cond gS ≪≫
        eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p2) t0)).symm := by
    have hmid3_src : eqToIso (congrArg (fun r => pullback q r) h3P.symm) ≪≫
          eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS u3 s0)) =
        eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p1) s0)) ≪≫
          eqToIso (congrArg (fun r => pullback q r) (congrArg (gS ≫ ·) hA3s.symm)) := by
      simp only [eqToIso_trans]
    have hmid3_tgt : eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS u3 t0).symm) ≪≫
          eqToIso (congrArg (fun r => pullback q r) h2P.symm) =
        eqToIso (congrArg (fun r => pullback q r) (congrArg (gS ≫ ·) h2S.symm)) ≪≫
          eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p2) t0)).symm := by
      simp only [eqToIso_trans]
    calc eqToIso (congrArg (fun r => pullback q r) h3P.symm) ≪≫
          pbIsoAlong q e0 he0 (gS ≫ u3) ≪≫
          eqToIso (congrArg (fun r => pullback q r) h2P.symm)
        = eqToIso (congrArg (fun r => pullback q r) h3P.symm) ≪≫
            eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS u3 s0)) ≪≫
            pbIsoAlong q (pbIsoAlong q e0 he0 u3) (pbIsoAlong_hom_snd q e0 he0 u3) gS ≪≫
            eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS u3 t0).symm) ≪≫
            eqToIso (congrArg (fun r => pullback q r) h2P.symm) := by
          simp only [pbIsoAlong_comp_gen, Iso.trans_assoc]
      _ = eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p1) s0)) ≪≫
            eqToIso (congrArg (fun r => pullback q r) (congrArg (gS ≫ ·) hA3s.symm)) ≪≫
            pbIsoAlong q (pbIsoAlong q e0 he0 u3) (pbIsoAlong_hom_snd q e0 he0 u3) gS ≪≫
            eqToIso (congrArg (fun r => pullback q r) (congrArg (gS ≫ ·) h2S.symm)) ≪≫
            eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p2) t0)).symm := by
          rw [hmid3_tgt,
            ← Iso.trans_assoc (eqToIso (congrArg (fun r => pullback q r) h3P.symm)) _ _,
            hmid3_src,
            Iso.trans_assoc (eqToIso (congrArg (fun r => pullback q r)
              (Category.assoc gS (fS ≫ p1) s0)))
              (eqToIso (congrArg (fun r => pullback q r) (congrArg (gS ≫ ·) hA3s.symm))) _]
      _ = eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p1) s0)) ≪≫
            pbIsoAlong q (eqToIso (congrArg (fun r => pullback q r) hA3s.symm) ≪≫
              pbIsoAlong q e0 he0 u3 ≪≫
              eqToIso (congrArg (fun r => pullback q r) h2S.symm)) h13cond gS ≪≫
            eqToIso (congrArg (fun r => pullback q r) (Category.assoc gS (fS ≫ p2) t0)).symm := by
          rw [pbIsoAlong_trans_gen q (eqToIso (congrArg (fun r => pullback q r) hA3s.symm))
              (by simp only [eqToIso.hom]; exact eqToHom_pullback_snd q hA3s.symm)
              (pbIsoAlong q e0 he0 u3 ≪≫ eqToIso (congrArg (fun r => pullback q r) h2S.symm))
              (by simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, pbIsoAlong_hom_snd,
                eqToHom_pullback_snd q h2S.symm]) h13cond gS,
            pbIsoAlong_trans_gen q (pbIsoAlong q e0 he0 u3) (pbIsoAlong_hom_snd q e0 he0 u3)
              (eqToIso (congrArg (fun r => pullback q r) h2S.symm))
              (by simp only [eqToIso.hom]; exact eqToHom_pullback_snd q h2S.symm)
              (by simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, pbIsoAlong_hom_snd,
                eqToHom_pullback_snd q h2S.symm]) gS,
            pbIsoAlong_eqToIso_gen q hA3s.symm
              (by simp only [eqToIso.hom]; exact eqToHom_pullback_snd q hA3s.symm) gS,
            pbIsoAlong_eqToIso_gen q h2S.symm
              (by simp only [eqToIso.hom]; exact eqToHom_pullback_snd q h2S.symm) gS]
          simp only [Iso.trans_assoc]
  simp only [ecompP_eq, e13P_eq, heteqS]


/-- Compatibility of the local action maps with composition for actual composable lifts: the
three lifts to the atlas are lifts of the points `⟨a, b, φ⟩`, `⟨b, c, ψ⟩` and
`⟨a, c, φ ≪≫ ψ⟩` restricted along `f`, not merely maps to the atlas with the same composites
to `U` (the latter is false in general: branches can be exchanged). -/
private lemma localMap_comp {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (q : U' ⟶ U)
    {A : Scheme.{u}} (r : U' ⟶ A)
    (hu : ∀ (V : Scheme.{u}) (s t : V ⟶ U), Etale s → Etale t →
      ∀ e e' : pullback q s ≅ pullback q t, IsParamIso q r e → IsParamIso q r e' → e = e')
    (R : SpaceRep p p) (π : EtalePresentation R.space)
    {s0 t0 : π.U ⟶ U} (hs0def : s0 = yoneda.preimage (π.a ≫ R.toSource))
    (ht0def : t0 = yoneda.preimage (π.a ≫ R.toBase))
    (hs0 : Etale s0)
    (ht0 : Etale t0)
    (E : ParamIso q r s0
      t0)
    {T X : Scheme.{u}}
    (a b c : (schemeStack U).toSchPseudofunctor.obj ⟨Opposite.op T⟩)
    (φ : (p.app ⟨Opposite.op T⟩).toFunctor.obj a ≅
      (p.app ⟨Opposite.op T⟩).toFunctor.obj b)
    (ψ : (p.app ⟨Opposite.op T⟩).toFunctor.obj b ≅
      (p.app ⟨Opposite.op T⟩).toFunctor.obj c)
    (f : X ⟶ T) (uφ uψ uφψ : X ⟶ π.U)
    (hlφ : yoneda.map uφ ≫ π.a =
      yoneda.map f ≫ yonedaEquiv.symm (R.pointOf ⟨a, b, φ⟩))
    (hlψ : yoneda.map uψ ≫ π.a =
      yoneda.map f ≫ yonedaEquiv.symm (R.pointOf ⟨b, c, ψ⟩))
    (hlφψ : yoneda.map uφψ ≫ π.a =
      yoneda.map f ≫ yonedaEquiv.symm (R.pointOf ⟨a, c, φ ≪≫ ψ⟩))
    (tx : X ⟶ U')
    (hφ : tx ≫ q = uφ ≫ s0)
    (h1 : uφ ≫ t0 =
      uψ ≫ s0)
    (h2 : uψ ≫ t0 =
      uφψ ≫ t0)
    (h3 : uφψ ≫ s0 =
      uφ ≫ s0) :
    localMap q E uψ (localMap q E uφ tx hφ)
        ((localMap_q q E uφ tx hφ).trans h1) =
      localMap q E uφψ tx (hφ.trans h3.symm) := by
  haveI : Etale s0 := hs0
  haveI : Etale t0 := ht0
  let s1 : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
  let t1 : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toBase)
  haveI : Etale s1 := by
    rw [hs0def] at hs0
    exact hs0
  haveI : Etale t1 := by
    rw [ht0def] at ht0
    exact ht0
  set S0 : Scheme.{u} := pullback t1 s1 with hS0def
  set p1 : S0 ⟶ π.U := pullback.fst t1 s1 with hp1def
  set p2 : S0 ⟶ π.U := pullback.snd t1 s1 with hp2def
  haveI : Etale p1 := by infer_instance
  haveI : Etale p2 := by infer_instance
  have hpcond : p1 ≫ t0 = p2 ≫ s0 := by
    rw [hs0def, ht0def]
    exact pullback.condition
  set w3u := compTriple p R π (𝟙 S0) with hw3udef
  obtain ⟨S, fS, u3, hfSE, hfSS, hlift3⟩ := exists_cover_lift p R π w3u
  haveI : Etale fS := hfSE
  haveI : Surjective fS := hfSS
  set A1 : S ⟶ π.U := fS ≫ p1 with hA1def
  set A2 : S ⟶ π.U := fS ≫ p2 with hA2def
  haveI : Etale A1 := Etale.etale_comp fS p1
  haveI : Etale A2 := Etale.etale_comp fS p2
  have hs1Et : Etale (A1 ≫ s0) := Etale.etale_comp A1 s0
  have ht2Et : Etale (A2 ≫ t0) := Etale.etale_comp A2 t0
  have h1S : A1 ≫ t0 = A2 ≫ s0 := by
    simp only [hA1def, hA2def, Category.assoc, hpcond]
  have hpt_fst_w3 : pt (yoneda.obj U) w3u.fst = p1 ≫ s0 := by
    have h := pt_fst_objOf_a_app p R π ((𝟙 S0) ≫ p1)
    rw [← hs0def] at h
    rw [hw3udef, compTriple_fst]
    simpa using h
  have hpt_snd_w3 : pt (yoneda.obj U) w3u.snd = p2 ≫ t0 := by
    have h := pt_snd_objOf_a_app p R π ((𝟙 S0) ≫ p2)
    rw [← ht0def] at h
    rw [hw3udef, compTriple_snd]
    simpa using h
  have hA3s : u3 ≫ s0 = A1 ≫ s0 := by
    calc u3 ≫ s0 = fS ≫ pt (yoneda.obj U) w3u.fst :=
          (hs0def ▸ ux_comp_preimage_toSource p R π fS u3 w3u hlift3)
      _ = A1 ≫ s0 := by rw [hpt_fst_w3]; simp only [hA1def, Category.assoc]
  have hA3t : u3 ≫ t0 = A2 ≫ t0 := by
    calc u3 ≫ t0 = fS ≫ pt (yoneda.obj U) w3u.snd :=
          (ht0def ▸ ux_comp_preimage_toBase p R π fS u3 w3u hlift3)
      _ = A2 ≫ t0 := by rw [hpt_snd_w3]; simp only [hA2def, Category.assoc]
  have h2S : A2 ≫ t0 = u3 ≫ t0 := hA3t.symm
  have h1' : uφ ≫ t1 = uψ ≫ s1 := by
    rw [hs0def, ht0def] at h1
    exact h1
  set xX : X ⟶ S0 := pullback.lift uφ uψ h1' with hxXdef
  have hxX1 : xX ≫ p1 = uφ := pullback.lift_fst uφ uψ h1'
  have hxX2 : xX ≫ p2 = uψ := pullback.lift_snd uφ uψ h1'
  set P : Scheme.{u} := pullback xX fS with hPdef
  set gX : P ⟶ X := pullback.fst xX fS with hgXdef
  set gS : P ⟶ S := pullback.snd xX fS with hgSdef
  haveI : Etale gX := by infer_instance
  haveI : Surjective gX := by infer_instance
  have hcondP : gX ≫ xX = gS ≫ fS := pullback.condition
  set A1P : P ⟶ π.U := gS ≫ A1 with hA1Pdef
  set A2P : P ⟶ π.U := gS ≫ A2 with hA2Pdef
  set A3P : P ⟶ π.U := gS ≫ u3 with hA3Pdef
  set txP : P ⟶ U' := gX ≫ tx with htxPdef
  have hA1P : A1P = gX ≫ uφ := by
    calc A1P = (gS ≫ fS) ≫ p1 := by simp only [hA1Pdef, hA1def, Category.assoc]
      _ = (gX ≫ xX) ≫ p1 := by rw [← hcondP]
      _ = gX ≫ uφ := by simp only [Category.assoc, hxX1]
  have hA2P : A2P = gX ≫ uψ := by
    calc A2P = (gS ≫ fS) ≫ p2 := by simp only [hA2Pdef, hA2def, Category.assoc]
      _ = (gX ≫ xX) ≫ p2 := by rw [← hcondP]
      _ = gX ≫ uψ := by simp only [Category.assoc, hxX2]
  have h1P : A1P ≫ t0 = A2P ≫ s0 := by
    rw [hA1P, hA2P]; simp only [Category.assoc, h1]
  have h3P : A3P ≫ s0 = A1P ≫ s0 := by
    simp only [hA3Pdef, hA1Pdef, Category.assoc, hA3s]
  have h2P : A2P ≫ t0 = A3P ≫ t0 := by
    simp only [hA2Pdef, hA3Pdef, Category.assoc, hA3t]
  have htxPφ : txP ≫ q = A1P ≫ s0 := by
    rw [hA1P]; simp only [htxPdef, Category.assoc, hφ]
  have htxPA3 : txP ≫ q = A3P ≫ s0 := htxPφ.trans h3P.symm
  have htxPφψ : txP ≫ q = (gX ≫ uφψ) ≫ s0 := by
    have h := congrArg (fun m => gX ≫ m) (hφ.trans h3.symm)
    simpa only [htxPdef, Category.assoc] using h
  set e0 := E.1 with he0def
  have he0 : e0.hom ≫ pullback.snd q t0 = pullback.snd q s0 :=
    E.2.1
  set e1S := pbIsoAlong q e0 he0 A1 with he1Sdef
  set e2tS : pullback q (A1 ≫ t0) ≅ pullback q (A2 ≫ t0) :=
    eqToIso (congrArg (fun r => pullback q r) h1S) ≪≫ pbIsoAlong q e0 he0 A2 with he2tSdef
  set e13S : pullback q (A1 ≫ s0) ≅ pullback q (A2 ≫ t0) :=
    eqToIso (congrArg (fun r => pullback q r) hA3s.symm) ≪≫ pbIsoAlong q e0 he0 u3 ≪≫
      eqToIso (congrArg (fun r => pullback q r) h2S.symm) with he13Sdef
  set ecompS : pullback q (A1 ≫ s0) ≅ pullback q (A2 ≫ t0) := e1S ≪≫ e2tS with hecompSdef
  have hcond_compS : ecompS.hom ≫ pullback.snd q (A2 ≫ t0) =
      pullback.snd q (A1 ≫ s0) := by
    simp only [hecompSdef, he1Sdef, he2tSdef, Iso.trans_hom, eqToIso.hom, Category.assoc,
      pbIsoAlong_hom_snd, eqToHom_pullback_snd q h1S]
  have hcond_13S : e13S.hom ≫ pullback.snd q (A2 ≫ t0) =
      pullback.snd q (A1 ≫ s0) := by
    simp only [he13Sdef, Iso.trans_hom, eqToIso.hom, Category.assoc, pbIsoAlong_hom_snd,
      eqToHom_pullback_snd q h2S.symm, eqToHom_pullback_snd q hA3s.symm]
  have heteqS : ecompS = e13S :=
    hu S (A1 ≫ s0) (A2 ≫ t0) hs1Et ht2Et ecompS e13S
      ((isParamIso_pbIsoAlong q e0 he0 E.2 A1).trans ((isParamIso_eqToIso q h1S).trans
        (isParamIso_pbIsoAlong q e0 he0 E.2 A2)))
      ((isParamIso_eqToIso q hA3s.symm).trans ((isParamIso_pbIsoAlong q e0 he0 E.2 u3).trans
        (isParamIso_eqToIso q h2S.symm)))
  set e1P := pbIsoAlong q e0 he0 A1P with he1Pdef
  set e2tP : pullback q (A1P ≫ t0) ≅ pullback q (A2P ≫ t0) :=
    eqToIso (congrArg (fun r => pullback q r) h1P) ≪≫ pbIsoAlong q e0 he0 A2P with he2tPdef
  set e13P : pullback q (A1P ≫ s0) ≅ pullback q (A2P ≫ t0) :=
    eqToIso (congrArg (fun r => pullback q r) h3P.symm) ≪≫ pbIsoAlong q e0 he0 A3P ≪≫
      eqToIso (congrArg (fun r => pullback q r) h2P.symm) with he13Pdef
  set ecompP : pullback q (A1P ≫ s0) ≅ pullback q (A2P ≫ t0) := e1P ≪≫ e2tP with hecompPdef
  have hcond_compP : ecompP.hom ≫ pullback.snd q (A2P ≫ t0) =
      pullback.snd q (A1P ≫ s0) := by
    simp only [hecompPdef, he1Pdef, he2tPdef, Iso.trans_hom, eqToIso.hom, Category.assoc,
      pbIsoAlong_hom_snd, eqToHom_pullback_snd q h1P]
  have hcond_13P : e13P.hom ≫ pullback.snd q (A2P ≫ t0) =
      pullback.snd q (A1P ≫ s0) := by
    simp only [he13Pdef, Iso.trans_hom, eqToIso.hom, Category.assoc, pbIsoAlong_hom_snd,
      eqToHom_pullback_snd q h2P.symm, eqToHom_pullback_snd q h3P.symm]
  have heteqP : ecompP = e13P :=
    pbIsoAlong_comp_eq_gen q e0 he0 h1S h2S hA3s hcond_compS hcond_13S heteqS h1P h2P h3P
  set y1 : P ⟶ U' := localMap q E A1P txP htxPφ with hy1def
  have hy1mid : y1 ≫ q = A2P ≫ s0 :=
    (localMap_q q E A1P txP htxPφ).trans h1P
  have hP : localMap q E A2P y1 hy1mid =
      localMap q E A3P txP htxPA3 := by
    have heteq' : pbIsoAlong q e0 he0 A1P ≪≫
          (eqToIso (congrArg (fun r => pullback q r) h1P) ≪≫ pbIsoAlong q e0 he0 A2P) =
        eqToIso (congrArg (fun r => pullback q r) h3P.symm) ≪≫ pbIsoAlong q e0 he0 A3P ≪≫
          eqToIso (congrArg (fun r => pullback q r) h2P.symm) := heteqP
    exact localMap_comp_of_iso_eq_gen q E A1P A2P A3P txP htxPφ h1P h2P h3P heteq'
  set X1 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p xX.op).obj w3u with hX1def
  set X2 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f.op).obj ⟨a, c, φ ≪≫ ψ⟩ with hX2def
  have hpoint : R.pointOf X1 = R.pointOf X2 :=
    pointOf_compTriple_id_gen p R π a b c φ ψ f uφ uψ hlφ hlψ xX hxX1 hxX2
  have hcore : yoneda.map xX ≫ yonedaEquiv.symm (R.pointOf w3u) =
      yoneda.map f ≫ yonedaEquiv.symm (R.pointOf ⟨a, c, φ ≪≫ ψ⟩) := by
    calc yoneda.map xX ≫ yonedaEquiv.symm (R.pointOf w3u)
        = yonedaEquiv.symm (R.pointOf X1) := (pointMor_restrict p R xX w3u).symm
      _ = yonedaEquiv.symm (R.pointOf X2) := by rw [hpoint]
      _ = yoneda.map f ≫ yonedaEquiv.symm (R.pointOf ⟨a, c, φ ≪≫ ψ⟩) :=
          pointMor_restrict p R f ⟨a, c, φ ≪≫ ψ⟩
  have hR : yoneda.map A3P ≫ π.a = yoneda.map (gX ≫ uφψ) ≫ π.a := by
    calc yoneda.map A3P ≫ π.a
        = yoneda.map gS ≫ yoneda.map fS ≫ yonedaEquiv.symm (R.pointOf w3u) := by
          simp only [hA3Pdef, Functor.map_comp, Category.assoc, hlift3]
      _ = yoneda.map (gX ≫ xX) ≫ yonedaEquiv.symm (R.pointOf w3u) := by
          simp only [← Category.assoc, ← Functor.map_comp, ← hcondP]
      _ = yoneda.map gX ≫ yoneda.map f ≫ yonedaEquiv.symm (R.pointOf ⟨a, c, φ ≪≫ ψ⟩) := by
          simp only [Functor.map_comp, Category.assoc, hcore]
      _ = yoneda.map (gX ≫ uφψ) ≫ π.a := by
          simp only [Functor.map_comp, Category.assoc, hlφψ]
  have stepA3 : localMap q E A3P txP htxPA3 =
      localMap q E (gX ≫ uφψ) txP htxPφψ :=
    localMap_eq_of_Rpoint_eq p q r hu R π hs0def ht0def hs0 ht0 E A3P (gX ≫ uφψ) txP txP
      htxPA3 htxPφψ hR rfl
  have LMcongr : ∀ {u1 u2 : P ⟶ π.U} {y1 y2 : P ⟶ U'}
      (h1 : y1 ≫ q = u1 ≫ s0) (h2 : y2 ≫ q = u2 ≫ s0), u1 = u2 → y1 = y2 →
      localMap q E u1 y1 h1 = localMap q E u2 y2 h2 := by
    intro u1 u2 y1 y2 h1 h2 hu hy
    subst hu
    subst hy
    rfl
  apply eq_of_comp_etale_surjective gX
  calc gX ≫ localMap q E uψ (localMap q E uφ tx hφ)
          ((localMap_q q E uφ tx hφ).trans h1)
      = localMap q E A2P (localMap q E A1P txP htxPφ) hy1mid := by
        have s1 := (localMap_comp_map q E gX uψ
          (localMap q E uφ tx hφ)
          ((localMap_q q E uφ tx hφ).trans h1)).symm
        have s2 : gX ≫ localMap q E uφ tx hφ =
            localMap q E A1P txP htxPφ :=
          (localMap_comp_map q E gX uφ tx hφ).symm.trans
            (LMcongr _ _ hA1P.symm htxPdef.symm)
        exact s1.trans (LMcongr _ _ hA2P.symm s2)
    _ = localMap q E A3P txP htxPA3 := hP
    _ = localMap q E (gX ≫ uφψ) txP htxPφψ := stepA3
    _ = gX ≫ localMap q E uφψ tx (hφ.trans h3.symm) :=
        localMap_comp_map q E gX uφψ tx (hφ.trans h3.symm)

/-- Compatibility of the local action map with identities: over a lift of the identity point,
the local map is the identity on points over the common projection. -/
private lemma localMap_id {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (q : U' ⟶ U)
    {A : Scheme.{u}} (r : U' ⟶ A)
    (hu : ∀ (V : Scheme.{u}) (s t : V ⟶ U), Etale s → Etale t →
      ∀ e e' : pullback q s ≅ pullback q t, IsParamIso q r e → IsParamIso q r e' → e = e')
    (R : SpaceRep p p) (π : EtalePresentation R.space)
    {s0 t0 : π.U ⟶ U} (hs0def : s0 = yoneda.preimage (π.a ≫ R.toSource))
    (ht0def : t0 = yoneda.preimage (π.a ≫ R.toBase))
    (hs0 : Etale s0)
    (ht0 : Etale t0)
    (E : ParamIso q r s0
      t0)
    {T X : Scheme.{u}}
    (a : (schemeStack U).toSchPseudofunctor.obj ⟨Opposite.op T⟩) (f : X ⟶ T) (ux : X ⟶ π.U)
    (tx : X ⟶ U')
    (hlift : yoneda.map ux ≫ π.a =
      yoneda.map f ≫ yonedaEquiv.symm (R.pointOf ⟨a, a, Iso.refl _⟩))
    (htx : tx ≫ q = ux ≫ s0) :
    localMap q E ux tx htx = tx := by
  have hs_eq : ux ≫ s0 = f ≫ pt (yoneda.obj U) a :=
    (hs0def ▸ ux_comp_preimage_toSource p R π f ux ⟨a, a, Iso.refl _⟩ hlift)
  -- The universal identity point over `U`, and its section of `R.space`.
  set aU : (schemeStack U).toSchPseudofunctor.obj ⟨Opposite.op U⟩ := ⟨⟨𝟙 U⟩⟩ with haUdef
  have hpt_aU : pt (yoneda.obj U) aU = 𝟙 U := rfl
  set wU : CategoricalPullback (p.app ⟨Opposite.op U⟩).toFunctor
      (p.app ⟨Opposite.op U⟩).toFunctor := ⟨aU, aU, Iso.refl _⟩ with hwUdef
  set δ : yoneda.obj U ⟶ R.space := yonedaEquiv.symm (R.pointOf wU) with hδdef
  set hr := π.isEtaleAtlas.relativelyRepresentable with hrdef
  set L : Scheme.{u} := hr.pullback δ with hLdef
  set ℓπ : L ⟶ π.U := hr.fst' δ with hℓπdef
  set ℓU : L ⟶ U := hr.snd δ with hℓUdef
  have hw : yoneda.map ℓπ ≫ π.a = yoneda.map ℓU ≫ δ := by
    rw [hℓπdef, hℓUdef, hr.map_fst']
    exact hr.w δ
  have hℓUet : Etale ℓU := π.isEtaleAtlas.etale_snd δ
  have hsL : ℓπ ≫ s0 = ℓU := by
    have h : ℓπ ≫ s0 = ℓU ≫ pt (yoneda.obj U) aU :=
      (hs0def ▸ ux_comp_preimage_toSource p R π ℓU ℓπ wU hw)
    rw [hpt_aU, Category.comp_id] at h
    exact h
  have htL : ℓπ ≫ t0 = ℓU := by
    have h : ℓπ ≫ t0 = ℓU ≫ pt (yoneda.obj U) aU :=
      (ht0def ▸ ux_comp_preimage_toBase p R π ℓU ℓπ wU hw)
    rw [hpt_aU, Category.comp_id] at h
    exact h
  have hstL : ℓπ ≫ s0 = ℓπ ≫ t0 := hsL.trans htL.symm
  -- The identity point at `a` is the restriction of the universal one along `pt a`.
  set wX : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
      (p.app ⟨Opposite.op T⟩).toFunctor :=
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p (pt (yoneda.obj U) a).op).obj wU with hwXdef
  have hfst : wX.fst = a := by
    have h : pt (yoneda.obj U) wX.fst = pt (yoneda.obj U) a ≫ pt (yoneda.obj U) aU :=
      pt_map_fst p (pt (yoneda.obj U) a) wU
    rw [hpt_aU, Category.comp_id] at h
    exact pt_eq_of_pt_eq wX.fst a h
  have hsnd : wX.snd = a := by
    have h : pt (yoneda.obj U) wX.snd = pt (yoneda.obj U) a ≫ pt (yoneda.obj U) aU :=
      pt_map_snd p (pt (yoneda.obj U) a) wU
    rw [hpt_aU, Category.comp_id] at h
    exact pt_eq_of_pt_eq wX.snd a h
  have hisohom : wX.iso.hom = 𝟙 ((p.app ⟨Opposite.op T⟩).toFunctor.obj wX.snd) := by
    show (TauCeti.Stack.twoFiberProduct.mapIso p p (pt (yoneda.obj U) a).op wU).hom = 𝟙 _
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom]
    have hwUiso : wU.iso.hom = 𝟙 _ := rfl
    simp [hwUiso]
    have hnat := congrArg (fun η => η.toNatTrans.app aU)
      (Iso.hom_inv_id (p.naturality ((pt (yoneda.obj U) a).op.toLoc)))
    show (p.naturality ((pt (yoneda.obj U) a).op.toLoc)).hom.toNatTrans.app aU ≫
        (p.naturality ((pt (yoneda.obj U) a).op.toLoc)).inv.toNatTrans.app aU = 𝟙 _
    simpa using hnat
  have hpoint : R.pointOf wX = R.pointOf ⟨a, a, Iso.refl _⟩ := by
    apply (R.pointOf_eq_iff).2
    set r := wX.fst with hrdef
    have hfst_r : r = a := hfst
    have hsnd_r : r = a := hsnd
    have hiso_r : wX.iso.hom = 𝟙 ((p.app ⟨Opposite.op T⟩).toFunctor.obj r) := hisohom
    refine ⟨CategoricalPullback.mkIso (eqToIso hfst_r) (eqToIso hsnd_r) ?_⟩
    show (p.app ⟨Opposite.op T⟩).toFunctor.map (eqToHom hfst_r) ≫ 𝟙 _ =
      (wX.iso.hom : (p.app ⟨Opposite.op T⟩).toFunctor.obj r ⟶
        (p.app ⟨Opposite.op T⟩).toFunctor.obj r) ≫
        (p.app ⟨Opposite.op T⟩).toFunctor.map (eqToHom hsnd_r)
    rw [hiso_r, Category.comp_id, Subsingleton.elim hfst_r hsnd_r]
    exact (CategoryTheory.Category.id_comp _).symm
  have hptδ : yoneda.map (pt (yoneda.obj U) a) ≫ δ =
      yonedaEquiv.symm (R.pointOf ⟨a, a, Iso.refl _⟩) := by
    have h : yonedaEquiv.symm (R.pointOf wX) =
        yoneda.map (pt (yoneda.obj U) a) ≫ yonedaEquiv.symm (R.pointOf wU) :=
      pointMor_restrict p R (pt (yoneda.obj U) a) wU
    rw [hpoint] at h
    exact h.symm
  have hcone : yoneda.map ux ≫ π.a = yoneda.map (f ≫ pt (yoneda.obj U) a) ≫ δ := by
    rw [hlift]
    simp only [Functor.map_comp, Category.assoc, hptδ]
  -- Hence `ux` factors through `L`.
  set lX : X ⟶ L := hr.lift' ux (f ≫ pt (yoneda.obj U) a) hcone with hlXdef
  have hlπ : lX ≫ ℓπ = ux := by
    rw [hℓπdef]
    exact hr.lift'_fst ux (f ≫ pt (yoneda.obj U) a) hcone
  have hlU : lX ≫ ℓU = f ≫ pt (yoneda.obj U) a := by
    rw [hℓUdef]
    exact hr.lift'_snd ux (f ≫ pt (yoneda.obj U) a) hcone
  have htxL : tx ≫ q = lX ≫ (ℓπ ≫ s0) := by
    calc tx ≫ q = ux ≫ s0 := htx
      _ = f ≫ pt (yoneda.obj U) a := hs_eq
      _ = lX ≫ ℓU := hlU.symm
      _ = lX ≫ (ℓπ ≫ s0) := by rw [hsL]
  set e0 := E.1 with he0def
  have he0 : e0.hom ≫ pullback.snd q t0 = pullback.snd q s0 :=
    E.2.1
  have hsLet : Etale (ℓπ ≫ s0) := by
    rw [hsL]
    exact hℓUet
  have htLet : Etale (ℓπ ≫ t0) := by
    rw [htL]
    exact hℓUet
  have hpb_eq : pbIsoAlong q e0 he0 ℓπ =
      eqToIso (congrArg (fun r => pullback q r) hstL) := by
    exact hu L (ℓπ ≫ s0) (ℓπ ≫ t0) hsLet htLet _ _ (isParamIso_pbIsoAlong q e0 he0 E.2 ℓπ)
      (isParamIso_eqToIso q hstL)
  calc localMap q E ux tx htx
      = pullback.lift tx ux htx ≫ e0.hom ≫ pullback.fst q t0 :=
        localMap_eq_of_iso q E ux tx htx e0 he0def
    _ = pullback.lift tx lX htxL ≫ (pbIsoAlong q e0 he0 ℓπ).hom ≫
          pullback.fst q (ℓπ ≫ t0) := by
        have step := lift_pbIsoAlong_fst q e0 he0 ℓπ lX tx htxL
        simp only [hlπ] at step
        exact step.symm
    _ = pullback.lift tx lX htxL ≫
          eqToHom (congrArg (fun r => pullback q r) hstL) ≫
          pullback.fst q (ℓπ ≫ t0) := by
        simp only [hpb_eq, eqToIso.hom]
    _ = tx := by
        rw [eqToHom_pullback_fst q hstL, pullback.lift_fst]

/-- Descent of a groupoid action from comparison isomorphisms that preserve a map. Let
`p : h_U ⟶ W` be representable étale, `q : U' ⟶ U` and `r : U' ⟶ A` morphisms of schemes. Suppose
that for every two étale morphisms `s t : V ⟶ U` whose composites with `p` are isomorphic there is
an isomorphism `U' ×_{U,s} V ≅ U' ×_{U,t} V` over `V` preserving `r`, and that for any two étale
`s t` there is at most one. Then `q` carries an action of the groupoid `h_U ×_W h_U`, and the action
preserves `r`. -/
theorem exists_atlasAction_of_unique_paramIso (W : StackInGroupoids.{u}) {U U' A : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p) (q : U' ⟶ U) (r : U' ⟶ A)
    (hex : ∀ (V : Scheme.{u}) (s t : V ⟶ U), Etale s → Etale t →
      Nonempty ((p.app ⟨Opposite.op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
        (p.app ⟨Opposite.op V⟩).toFunctor.obj ⟨⟨t⟩⟩) →
      ∃ e : pullback q s ≅ pullback q t, e.hom ≫ pullback.snd q t = pullback.snd q s ∧
        e.hom ≫ pullback.fst q t ≫ r = pullback.fst q s ≫ r)
    (hu : ∀ (V : Scheme.{u}) (s t : V ⟶ U), Etale s → Etale t →
      ∀ e e' : pullback q s ≅ pullback q t,
        (e.hom ≫ pullback.snd q t = pullback.snd q s ∧
          e.hom ≫ pullback.fst q t ≫ r = pullback.fst q s ≫ r) →
        (e'.hom ≫ pullback.snd q t = pullback.snd q s ∧
          e'.hom ≫ pullback.fst q t ≫ r = pullback.fst q s ≫ r) → e = e') :
    ∃ a : AtlasAction p q, ∀ {T : Scheme.{u}}
      (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor (p.app ⟨Opposite.op T⟩).toFunctor)
      (t : T ⟶ U') (ht : t ≫ q = pt (yoneda.obj U) w.fst), a.act w t ht ≫ r = t ≫ r := by
  obtain ⟨R, π, hs0, ht0⟩ := exists_atlas_both W p hpEt
  let vR := yoneda.preimage (π.a ≫ R.toSource)
  let vB := yoneda.preimage (π.a ≫ R.toBase)
  obtain ⟨e0, he0⟩ := hex π.U vR vB hs0 ht0 (by
    let c := R.objOf (π.a.app (Opposite.op π.U) (𝟙 π.U))
    have h1 : c.fst = ⟨⟨vR⟩⟩ := pt_eq_of_pt_eq _ _
      ((pt_fst_objOf_a_app p R π (𝟙 π.U)).trans (Category.id_comp _))
    have h2 : c.snd = ⟨⟨vB⟩⟩ := pt_eq_of_pt_eq _ _
      ((pt_snd_objOf_a_app p R π (𝟙 π.U)).trans (Category.id_comp _))
    exact ⟨eqToIso (congrArg (p.app ⟨Opposite.op π.U⟩).toFunctor.obj h1.symm) ≪≫ c.iso ≪≫
      eqToIso (congrArg (p.app ⟨Opposite.op π.U⟩).toFunctor.obj h2)⟩)
  let E : ParamIso q r vR vB := ⟨e0, he0⟩
  have hchoose : ∀ {T : Scheme.{u}}
      (w : CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor
        (p.app ⟨Opposite.op T⟩).toFunctor)
      (t : T ⟶ U') (ht : t ≫ q = pt (yoneda.obj U) w.fst),
      (Classical.choose (exists_act W p q r hu R π hs0 ht0 E w t ht) ≫ q =
        pt (yoneda.obj U) w.snd) ∧
        ∀ {X : Scheme.{u}} (f : X ⟶ T) (ux : X ⟶ π.U)
          (hlift : yoneda.map ux ≫ π.a = yoneda.map f ≫ yonedaEquiv.symm (R.pointOf w))
          (htx : (f ≫ t) ≫ q = ux ≫ yoneda.preimage (π.a ≫ R.toSource)),
          f ≫ Classical.choose (exists_act W p q r hu R π hs0 ht0 E w t ht) =
            localMap q E ux (f ≫ t) htx :=
    fun {T} w t ht => Classical.choose_spec (exists_act W p q r hu R π hs0 ht0 E w t ht)
  refine ⟨⟨fun {T} w t ht => Classical.choose (exists_act W p q r hu R π hs0 ht0 E w t ht),
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro T w t ht
    exact (hchoose w t ht).1
  · intro T a t ht
    dsimp only
    obtain ⟨S, f, ux, hfE, hfS, hlift⟩ := exists_cover_lift p R π ⟨a, a, Iso.refl _⟩
    haveI : Etale f := hfE
    haveI : Surjective f := hfS
    have htx : (f ≫ t) ≫ q = ux ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      have e1 := ux_comp_preimage_toSource p R π f ux ⟨a, a, Iso.refl _⟩ hlift
      simp only [Category.assoc, ht, e1]
    apply eq_of_comp_etale_surjective f
    rw [(hchoose ⟨a, a, Iso.refl _⟩ t ht).2 f ux hlift htx]
    exact localMap_id p q r hu R π rfl rfl hs0 ht0 E a f ux (f ≫ t) hlift htx
  · intro T a b c φ ψ t ht
    dsimp only
    obtain ⟨S12, f12, ux12, hf12E, hf12S, hlift12⟩ :=
      exists_cover_lift p R π ⟨a, c, φ ≪≫ ψ⟩
    obtain ⟨Sφ, fφ, uxφ, hfφE, hfφS, hliftφ⟩ := exists_cover_lift p R π
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f12.op).obj ⟨a, b, φ⟩)
    obtain ⟨Sψ, fψ, uxψ, hfψE, hfψS, hliftψ⟩ := exists_cover_lift p R π
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p fφ.op).obj
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f12.op).obj ⟨b, c, ψ⟩))
    haveI : Etale f12 := hf12E
    haveI : Surjective f12 := hf12S
    haveI : Etale fφ := hfφE
    haveI : Surjective fφ := hfφS
    haveI : Etale fψ := hfψE
    haveI : Surjective fψ := hfψS
    haveI : Etale (fψ ≫ fφ) := Etale.etale_comp fψ fφ
    haveI : Etale (fψ ≫ fφ ≫ f12) := Etale.etale_comp (fψ ≫ fφ) f12
    haveI : Surjective (fψ ≫ fφ) := AlgebraicGeometry.instSurjectiveCompScheme fψ fφ
    haveI : Surjective (fψ ≫ fφ ≫ f12) := AlgebraicGeometry.instSurjectiveCompScheme (fψ ≫ fφ) f12
    have hlφψ : yoneda.map (fψ ≫ fφ ≫ ux12) ≫ π.a =
        yoneda.map (fψ ≫ fφ ≫ f12) ≫ yonedaEquiv.symm (R.pointOf ⟨a, c, φ ≪≫ ψ⟩) := by
      simp only [Functor.map_comp, hlift12, Category.assoc]
    have hlφ : yoneda.map (fψ ≫ uxφ) ≫ π.a =
        yoneda.map (fψ ≫ fφ ≫ f12) ≫ yonedaEquiv.symm (R.pointOf ⟨a, b, φ⟩) := by
      simp only [Functor.map_comp, hliftφ, pointMor_restrict, Category.assoc]
    have hlψ : yoneda.map uxψ ≫ π.a =
        yoneda.map (fψ ≫ fφ ≫ f12) ≫ yonedaEquiv.symm (R.pointOf ⟨b, c, ψ⟩) := by
      simp only [hliftψ, pointMor_restrict, Functor.map_comp, Category.assoc]
    have eφ0 := ux_comp_preimage_toSource p R π fφ uxφ
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f12.op).obj ⟨a, b, φ⟩) hliftφ
    rw [pt_map_fst p f12 ⟨a, b, φ⟩] at eφ0
    have eφ1 := ux_comp_preimage_toBase p R π fφ uxφ
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f12.op).obj ⟨a, b, φ⟩) hliftφ
    rw [pt_map_snd p f12 ⟨a, b, φ⟩] at eφ1
    have eψ0 := ux_comp_preimage_toSource p R π fψ uxψ
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p fφ.op).obj
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f12.op).obj ⟨b, c, ψ⟩)) hliftψ
    rw [pt_map_fst p fφ _, pt_map_fst p f12 ⟨b, c, ψ⟩] at eψ0
    have eψ1 := ux_comp_preimage_toBase p R π fψ uxψ
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p fφ.op).obj
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p f12.op).obj ⟨b, c, ψ⟩)) hliftψ
    rw [pt_map_snd p fφ _, pt_map_snd p f12 ⟨b, c, ψ⟩] at eψ1
    have eφψ0 := ux_comp_preimage_toSource p R π f12 ux12 ⟨a, c, φ ≪≫ ψ⟩ hlift12
    have eφψ1 := ux_comp_preimage_toBase p R π f12 ux12 ⟨a, c, φ ≪≫ ψ⟩ hlift12
    have hφ0 : ((fψ ≫ fφ ≫ f12) ≫ t) ≫ q =
        (fψ ≫ uxφ) ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      simp only [Category.assoc, ht, eφ0]
    have hφψ0 : ((fψ ≫ fφ ≫ f12) ≫ t) ≫ q =
        (fψ ≫ fφ ≫ ux12) ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      simp only [Category.assoc, ht, eφψ0]
    have h1 : (fψ ≫ uxφ) ≫ yoneda.preimage (π.a ≫ R.toBase) =
        uxψ ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      simp only [Category.assoc, eφ1, eψ0]
    have h2 : uxψ ≫ yoneda.preimage (π.a ≫ R.toBase) =
        (fψ ≫ fφ ≫ ux12) ≫ yoneda.preimage (π.a ≫ R.toBase) := by
      simp only [Category.assoc, eψ1, eφψ1]
    have h3 : (fψ ≫ fφ ≫ ux12) ≫ yoneda.preimage (π.a ≫ R.toSource) =
        (fψ ≫ uxφ) ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      simp only [Category.assoc, eφψ0, eφ0]
    have eφ := (hchoose ⟨a, b, φ⟩ t ht).2 (fψ ≫ fφ ≫ f12) (fψ ≫ uxφ) hlφ hφ0
    have htxψ : ((fψ ≫ fφ ≫ f12) ≫
        Classical.choose (exists_act W p q r hu R π hs0 ht0 E ⟨a, b, φ⟩ t ht)) ≫ q =
        uxψ ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      rw [eφ, localMap_q q E (fψ ≫ uxφ) ((fψ ≫ fφ ≫ f12) ≫ t) hφ0]
      exact h1
    have eψ := (hchoose ⟨b, c, ψ⟩
      (Classical.choose (exists_act W p q r hu R π hs0 ht0 E ⟨a, b, φ⟩ t ht))
      (hchoose ⟨a, b, φ⟩ t ht).1).2 (fψ ≫ fφ ≫ f12) uxψ hlψ htxψ
    have eφψ := (hchoose ⟨a, c, φ ≪≫ ψ⟩ t ht).2 (fψ ≫ fφ ≫ f12) (fψ ≫ fφ ≫ ux12) hlφψ hφψ0
    have step : ∀ (y : Sψ ⟶ U') (hy : y ≫ q = uxψ ≫ yoneda.preimage (π.a ≫ R.toSource))
        (h : y = localMap q E (fψ ≫ uxφ) ((fψ ≫ fφ ≫ f12) ≫ t) hφ0),
        localMap q E uxψ y hy =
          localMap q E uxψ
            (localMap q E (fψ ≫ uxφ) ((fψ ≫ fφ ≫ f12) ≫ t) hφ0)
            ((localMap_q q E (fψ ≫ uxφ) ((fψ ≫ fφ ≫ f12) ≫ t) hφ0).trans h1) := by
      intro y hy h
      subst h
      rfl
    apply eq_of_comp_etale_surjective (fψ ≫ fφ ≫ f12)
    calc (fψ ≫ fφ ≫ f12) ≫ Classical.choose (exists_act W p q r hu R π hs0 ht0 E ⟨b, c, ψ⟩
          (Classical.choose (exists_act W p q r hu R π hs0 ht0 E ⟨a, b, φ⟩ t ht))
          (hchoose ⟨a, b, φ⟩ t ht).1)
        = localMap q E uxψ ((fψ ≫ fφ ≫ f12) ≫
            Classical.choose (exists_act W p q r hu R π hs0 ht0 E ⟨a, b, φ⟩ t ht)) htxψ := eψ
      _ = localMap q E uxψ
            (localMap q E (fψ ≫ uxφ) ((fψ ≫ fφ ≫ f12) ≫ t) hφ0)
            ((localMap_q q E (fψ ≫ uxφ) ((fψ ≫ fφ ≫ f12) ≫ t) hφ0).trans h1) :=
          step _ htxψ eφ
      _ = localMap q E (fψ ≫ fφ ≫ ux12) ((fψ ≫ fφ ≫ f12) ≫ t) hφψ0 :=
          localMap_comp p q r hu R π rfl rfl hs0 ht0 E a b c φ ψ (fψ ≫ fφ ≫ f12)
            (fψ ≫ uxφ) uxψ (fψ ≫ fφ ≫ ux12) hlφ hlψ hlφψ
            ((fψ ≫ fφ ≫ f12) ≫ t) hφ0 h1 h2 h3
      _ = (fψ ≫ fφ ≫ f12) ≫ Classical.choose (exists_act W p q r hu R π hs0 ht0 E
            ⟨a, c, φ ≪≫ ψ⟩ t ht) := eφψ.symm
  · intro T T' g w t ht
    show Classical.choose (exists_act W p q r hu R π hs0 ht0 E
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p g.op).obj w) (g ≫ t)
        ((Category.assoc g t q).trans (congrArg (g ≫ ·) ht))) =
      g ≫ Classical.choose (exists_act W p q r hu R π hs0 ht0 E w t ht)
    obtain ⟨S, f, ux, hfE, hfS, hlift⟩ := exists_cover_lift p R π
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p g.op).obj w)
    haveI : Etale f := hfE
    haveI : Surjective f := hfS
    have hlift' : yoneda.map ux ≫ π.a =
        yoneda.map (f ≫ g) ≫ yonedaEquiv.symm (R.pointOf w) := by
      simp only [hlift, pointMor_restrict, Functor.map_comp, Category.assoc]
    have e1 := ux_comp_preimage_toSource p R π f ux
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p g.op).obj w) hlift
    rw [pt_map_fst p g w] at e1
    have htx1 : (f ≫ (g ≫ t)) ≫ q = ux ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      simp only [Category.assoc, ht, e1]
    have htx2 : ((f ≫ g) ≫ t) ≫ q = ux ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      rw [Category.assoc f g t]
      exact htx1
    have hfg : f ≫ (g ≫ Classical.choose (exists_act W p q r hu R π hs0 ht0 E w t ht)) =
        (f ≫ g) ≫ Classical.choose (exists_act W p q r hu R π hs0 ht0 E w t ht) :=
      (Category.assoc f g _).symm
    apply eq_of_comp_etale_surjective f
    rw [(hchoose ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p g.op).obj w) (g ≫ t)
        ((Category.assoc g t q).trans (congrArg (g ≫ ·) ht))).2 f ux hlift htx1,
      hfg, (hchoose w t ht).2 (f ≫ g) ux hlift' htx2]
    congr 1
  · intro T w t ht
    obtain ⟨S, f, ux, hfE, hfS, hlift⟩ := exists_cover_lift p R π w
    haveI : Etale f := hfE
    haveI : Surjective f := hfS
    have htx : (f ≫ t) ≫ q = ux ≫ yoneda.preimage (π.a ≫ R.toSource) := by
      have e1 := ux_comp_preimage_toSource p R π f ux w hlift
      simp only [Category.assoc, ht, e1]
    apply eq_of_comp_etale_surjective f
    rw [← Category.assoc, (hchoose w t ht).2 f ux hlift htx, localMap_param q E, Category.assoc]

/-- Descent of a groupoid action from unique comparison isomorphisms. Let `p : h_U ⟶ W` be
representable étale and `q : U' ⟶ U` a morphism of schemes such that for every scheme `V` and
every two étale morphisms `s t : V ⟶ U` there is exactly one isomorphism `U' ×_{U,s} V ≅ U' ×_{U,t} V`
over `V`. Then `q` carries an action of the groupoid `h_U ×_W h_U` (the unique isomorphisms on an
étale scheme presentation of `h_U ×_W h_U` descend, and satisfy the cocycle condition by
uniqueness; Stacks Project, Tags 0GMK, 04TK, and descent of morphisms, Tag 023Q). -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_action_exists.action_of_unique_isos"]
theorem nonempty_atlasAction_of_existsUnique_iso (W : StackInGroupoids.{u}) {U U' : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p) (q : U' ⟶ U)
    (huniq : ∀ (V : Scheme.{u}) (s t : V ⟶ U), Etale s → Etale t →
      ∃! e : pullback q s ≅ pullback q t, e.hom ≫ pullback.snd q t = pullback.snd q s) :
    Nonempty (AtlasAction p q) := by
  obtain ⟨a, -⟩ := exists_atlasAction_of_unique_paramIso W p hpEt q (terminal.from U')
    (fun V s t hs ht _ => by
      obtain ⟨e, he, -⟩ := huniq V s t hs ht
      exact ⟨e, he, Subsingleton.elim _ _⟩)
    (fun V s t hs ht e e' he he' => (huniq V s t hs ht).unique he.1 he'.1)
  exact ⟨a⟩

end HodgeAtoms.Stack
