module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Separated presheaf morphisms are quasi-separated in the affine-tested sense

A morphism `q : F ⟶ h_T` of presheaves of sets on schemes whose diagonal is a closed
immersion in the sense of representable morphisms (`IsSeparatedHom`) is quasi-separated
in the affine-tested sense of `dmFiniteTypeProperStacks`: after every affine test into
`pullback q q`, the base change of the diagonal is quasi-compact, because it is
identified with the base change of a closed immersion of schemes (hence affine, hence
quasi-compact) along the representing scheme of the diagonal pullback.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A separated morphism of presheaves to a representable presheaf is quasi-separated in
the affine-tested sense of `dmFiniteTypeProperStacks`, since its diagonal is a closed
immersion and therefore quasi-compact after every affine test. -/
theorem dmFiniteTypeProperStacks_isQuasiSeparatedHom_of_isSeparatedHom
    {F : SchemePresheaf.{u}} {T : Scheme.{u}} (q : F ⟶ yoneda.obj T)
    (hsep : IsSeparatedHom q) :
    dmFiniteTypeProperStacks.IsQuasiSeparatedHom q := by
  have hcompactIso : ∀ {A B' : SchemePresheaf.{u}} (e : A ≅ B'),
      CompactSpace (Points A) ↔ CompactSpace (Points B') := by
    have pcomp : ∀ {A B' C : SchemePresheaf.{u}} (φ : A ⟶ B') (ψ : B' ⟶ C) (x : Points A),
        Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) :=
      fun φ ψ x => pointsMap_comp φ ψ x
    have pid : ∀ (A : SchemePresheaf.{u}) (x : Points A), Points.map (𝟙 A) x = x :=
      fun A x => pointsMap_id A x
    have pcont : ∀ {A B' : SchemePresheaf.{u}} (φ : A ⟶ B'), Continuous (Points.map φ) := by
      intro A B' φ
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      have h : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
          fun y => Points.map (u ≫ φ) (schemePoint U y) :=
        funext fun y => (pcomp u φ _).symm
      rw [h]
      exact continuous_iSup_rng (i := U)
        (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
    have phomeo : ∀ {A B' : SchemePresheaf.{u}} (φ : A ⟶ B') [IsIso φ],
        IsHomeomorph (Points.map φ) := by
      intro A B' φ _
      exact (Homeomorph.mk ⟨Points.map φ, Points.map (inv φ),
        fun x => by rw [← pcomp, IsIso.hom_inv_id, pid],
        fun x => by rw [← pcomp, IsIso.inv_hom_id, pid]⟩
        (pcont φ) (pcont (inv φ))).isHomeomorph
    intro A B' e
    constructor
    · intro h
      exact @Homeomorph.compactSpace _ _ _ _ h ((phomeo e.hom).homeomorph)
    · intro h
      exact @Homeomorph.compactSpace _ _ _ _ h ((phomeo e.inv).homeomorph)
  intro V hV s
  have hd := (isSeparatedHom_iff q).mp hsep
  set P := hd.rep.snd s with hPdef
  set fstP := hd.rep.fst s with hfstPdef
  set sndP := hd.rep.snd s with hsndPdef
  have hpb := hd.rep.isPullback s
  have hciP := hd.property_snd s
  have hsnd : Limits.pullback.snd (Limits.pullback.diagonal q) s =
      hpb.isoPullback.inv ≫ yoneda.map sndP :=
    (IsPullback.isoPullback_inv_snd hpb).symm
  have hqc2 : IsQuasiCompactHom (hpb.isoPullback.inv ≫ yoneda.map sndP) := by
    intro S hS t
    haveI := hV
    have hqc : IsQuasiCompactHom (yoneda.map sndP) :=
      (scheme_agreement sndP).2.2.2.2.2.2.1.mpr (instQuasiCompactOfIsAffineHom sndP)
    have hp : Limits.pullback (hpb.isoPullback.inv ≫ yoneda.map sndP) (yoneda.map t) ≅
        Limits.pullback (yoneda.map sndP) (yoneda.map t) :=
      ⟨Limits.pullback.lift (Limits.pullback.fst _ _ ≫ hpb.isoPullback.inv)
        (Limits.pullback.snd _ _)
        (by simpa [CategoryTheory.Category.assoc] using Limits.pullback.condition (f := hpb.isoPullback.inv ≫ yoneda.map sndP) (g := yoneda.map t)),
      Limits.pullback.lift (Limits.pullback.fst _ _ ≫ hpb.isoPullback.hom)
        (Limits.pullback.snd _ _)
        (by simp [CategoryTheory.Category.assoc, Limits.pullback.condition]),
      by apply Limits.pullback.hom_ext <;> simp [CategoryTheory.Category.assoc],
      by apply Limits.pullback.hom_ext <;> simp [CategoryTheory.Category.assoc]⟩
    exact (hcompactIso hp).mpr (hqc S hS t)
  exact hsnd.symm ▸ hqc2

end HodgeAtoms.Stack
