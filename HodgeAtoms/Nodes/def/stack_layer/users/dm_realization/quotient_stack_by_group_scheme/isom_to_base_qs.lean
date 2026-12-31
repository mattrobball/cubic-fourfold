module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_fppf_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.separated_to_quasi_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.fppf_torsor_projection_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition

/-!
# The relative isomorphism space of `[P/G]` is quasi-separated over the base

For the quotient stack `[P/G]` of a group scheme `G` over a quasi-separated base scheme `S` acting
on a scheme `P` quasi-separated over `S`, and two of its objects `a`, `b` over a scheme `T`, the
projection `Isom_T(a, b) ⟶ h_T` of any representation of the iso-comma product is quasi-separated
in the affine-tested sense of `dmFiniteTypeProperStacks`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}

/-- Transport of a comparison over a pullback along two representable identifications:
given `m : X ×_{h_T} A ⟶ B ×_{h_T} A` over `A`, identifications of `A` and `B` with
representables `h_E` and `h_D` over `h_T` via scheme maps `v : E ⟶ T` and `w : D ⟶ T`,
there is a monomorphism from the base change of `X ⟶ h_T` along `v` to `h_{D ×_T E}`
whose composite with the second projection `D ×_T E ⟶ E` is the base-changed projection. -/
private theorem transportComparison_mono_snd {X A B' : SchemePresheaf.{u}} {T E D : Scheme.{u}}
    {q : X ⟶ yoneda.obj T} {aT : A ⟶ yoneda.obj T} {bT : B' ⟶ yoneda.obj T}
    {m : pullback q aT ⟶ pullback bT aT} (hm_mono : Mono m)
    (hm_snd : m ≫ pullback.snd bT aT = pullback.snd q aT)
    {eA : A ≅ yoneda.obj E} {eB : B' ≅ yoneda.obj D} {v : E ⟶ T} {w : D ⟶ T}
    (heA : eA.inv ≫ aT = yoneda.map v) (heB : eB.inv ≫ bT = yoneda.map w) :
    ∃ k : pullback q (yoneda.map v) ⟶ yoneda.obj (pullback w v),
      Mono k ∧ k ≫ yoneda.map (pullback.snd w v) = pullback.snd q (yoneda.map v) := by
  haveI := hm_mono
  set φ₁ : pullback q (yoneda.map v) ⟶ pullback q aT :=
    pullback.map q (yoneda.map v) q aT (𝟙 _) eA.inv (𝟙 _)
      (by simp) (by rw [Category.comp_id]; exact heA.symm) with hφ₁def
  set φ₂ : pullback bT aT ⟶ pullback (yoneda.map w) (yoneda.map v) :=
    pullback.map bT aT (yoneda.map w) (yoneda.map v) eB.hom eA.hom (𝟙 _)
      (by rw [Category.comp_id, ← heB, ← Category.assoc, Iso.hom_inv_id, Category.id_comp])
      (by rw [Category.comp_id, ← heA, ← Category.assoc, Iso.hom_inv_id, Category.id_comp])
    with hφ₂def
  haveI : IsIso φ₁ := by rw [hφ₁def]; infer_instance
  haveI : IsIso φ₂ := by rw [hφ₂def]; infer_instance
  have hiso_snd : (PreservesPullback.iso yoneda w v).inv ≫ yoneda.map (pullback.snd w v) =
      pullback.snd (yoneda.map w) (yoneda.map v) := by
    rw [← PreservesPullback.iso_hom_snd yoneda w v, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hφ₂snd : φ₂ ≫ pullback.snd (yoneda.map w) (yoneda.map v) =
      pullback.snd bT aT ≫ eA.hom := by
    rw [hφ₂def]; exact pullback.lift_snd _ _ _
  have hφ₁snd : φ₁ ≫ pullback.snd q aT = pullback.snd q (yoneda.map v) ≫ eA.inv := by
    rw [hφ₁def]; exact pullback.lift_snd _ _ _
  refine ⟨φ₁ ≫ m ≫ φ₂ ≫ (PreservesPullback.iso yoneda w v).inv, ?_, ?_⟩
  · haveI : Mono φ₁ := IsIso.mono_of_iso φ₁
    haveI : Mono φ₂ := IsIso.mono_of_iso φ₂
    haveI : Mono (PreservesPullback.iso yoneda w v).inv := IsIso.mono_of_iso _
    infer_instance
  · calc (φ₁ ≫ m ≫ φ₂ ≫ (PreservesPullback.iso yoneda w v).inv) ≫
          yoneda.map (pullback.snd w v)
        = φ₁ ≫ m ≫ φ₂ ≫ ((PreservesPullback.iso yoneda w v).inv ≫
            yoneda.map (pullback.snd w v)) := by
          rw [Category.assoc, Category.assoc, Category.assoc]
      _ = φ₁ ≫ m ≫ φ₂ ≫ pullback.snd (yoneda.map w) (yoneda.map v) := by
          rw [hiso_snd]
      _ = φ₁ ≫ m ≫ (pullback.snd bT aT ≫ eA.hom) := by
          rw [hφ₂snd]
      _ = φ₁ ≫ ((m ≫ pullback.snd bT aT) ≫ eA.hom) := by
          rw [← Category.assoc m (pullback.snd bT aT) eA.hom]
      _ = φ₁ ≫ (pullback.snd q aT ≫ eA.hom) := by
          rw [hm_snd]
      _ = (φ₁ ≫ pullback.snd q aT) ≫ eA.hom := by
          rw [← Category.assoc φ₁ (pullback.snd q aT) eA.hom]
      _ = (pullback.snd q (yoneda.map v) ≫ eA.inv) ≫ eA.hom := by
          rw [hφ₁snd]
      _ = pullback.snd q (yoneda.map v) := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- For the quotient stack `[P/G]` over a quasi-separated base, with `P` quasi-separated over `S`,
the projection `Isom_T(a, b) ⟶ h_T` from a representation `R` of `h_T ×_{a, [P/G], b} h_T` is
quasi-separated. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.isom_to_base_qs"]
theorem quotientStackByGroupScheme_isomToBase_qs (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P]
    [QuasiSeparatedSpace S] [QuasiSeparated P.hom]
    (T : Scheme.{u})
    (a b : StackInGroupoids.Hom (schemeStack T)
      (StackOver.ofSlice (quotientSlice G P)
        (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
        (quotientSlice_isStack G P)).X)
    (R : SpaceRep a b) :
    dmFiniteTypeProperStacks.IsQuasiSeparatedHom R.isomToBase := by
  -- The atlas representations of `a` and `b` from `quotientPointRep`, applied once with its
  -- universal clause at both `a` and `b` and the same atlas map `πP`.
  obtain ⟨πP, -, hrep, -⟩ := quotientPointRep G P
  obtain ⟨A, eA, -, heA⟩ := hrep T a
  obtain ⟨B, eB, -, heB⟩ := hrep T b
  -- The first torsor: its projection `v : E ⟶ T` is fppf, and `eA` identifies `A.space`
  -- with `h_E` over `h_T` via `v`.
  have packA : ∃ (E : Scheme.{u}) (v : E ⟶ T) (e : A.space ≅ yoneda.obj E),
      e.inv ≫ A.toBase = yoneda.map v ∧ Flat v ∧ Surjective v ∧
        LocallyOfFinitePresentation v := by
    refine ⟨_, _, eA, heA, ?_, ?_, ?_⟩
    · exact IsFppfGTorsor.isFlat G
    · exact IsFppfGTorsor.isSurjective G
    · exact IsFppfGTorsor.locallyOfFinitePresentation G
  obtain ⟨E, v, eA', heA', hflat, hsurj, hlfp⟩ := packA
  -- The second torsor: its projection `w : D ⟶ T` is separated since `G` is affine over `S`,
  -- and `eB` identifies `B.space` with `h_D` over `h_T` via `w`.
  have packB : ∃ (D : Scheme.{u}) (w : D ⟶ T) (e : B.space ≅ yoneda.obj D),
      e.inv ≫ B.toBase = yoneda.map w ∧ IsSeparated w := by
    refine ⟨_, _, eB, heB, ?_⟩
    exact fppfTorsor_projection_isSeparated (G := G) _
  obtain ⟨D, w, eB', heB', hwsep⟩ := packB
  haveI := hwsep
  -- Work with small presheaf variables for the three structure maps, and transport the
  -- comparison monomorphism along the two torsor identifications.
  set q := R.isomToBase with hqdef
  set aT := A.toBase with haTdef
  set bT := B.toBase with hbTdef
  obtain ⟨k, hmk, hk_snd⟩ := transportComparison_mono_snd
    (q := q) (aT := aT) (bT := bT) (eA := eA') (eB := eB')
    (spaceRepComparison_mono A B R) (spaceRepComparison_snd A B R) heA' heB'
  haveI := hmk
  -- The base change of `R.isomToBase` along `v` is separated: it factors through the
  -- monomorphism `k` followed by the separated scheme projection `D ×_T E ⟶ E`.
  have hsep_pb : IsSeparatedHom (pullback.snd q (yoneda.map v)) := by
    have h₁ : IsSeparatedHom (yoneda.map (pullback.snd w v)) :=
      (scheme_agreement (pullback.snd w v)).2.2.2.2.2.1.mpr inferInstance
    have h₂ : IsSeparatedHom (k ≫ yoneda.map (pullback.snd w v)) :=
      isSeparatedHom_comp_of_mono k _ h₁
    rwa [hk_snd] at h₂
  -- Separated implies quasi-separated for the base change, and quasi-separatedness descends
  -- along the fppf torsor projection `v`.
  exact (qcqs_fppf_descent q v hflat hsurj hlfp).2
    (dmFiniteTypeProperStacks_isQuasiSeparatedHom_of_isSeparatedHom _ hsep_pb)

end HodgeAtoms.Stack
