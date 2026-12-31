module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Quasi-separatedness of a representing projection does not depend on the representation

New-layer restatement (pseudofunctors on all schemes of a universe `u`, no base) of the old
`representation_qs_independence` (stated there over schemes over `Spec ℂ` at universe 0, with
comma-category fibres).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Quasi-separatedness of the projection `X ⟶ h_T` of a representation of `F ×_G h_T` by an
algebraic space `X` is independent of the chosen representation. -/
@[blueprint "def.stack_layer.users.dm_realization.representation_qs_independence"]
theorem representation_qs_independence {F G : SchPseudofunctor.{u}} {f : F ⟶ G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor ⟶ G} (R R' : SpaceRep f t) :
    dmFiniteTypeProperStacks.IsQuasiSeparatedHom R.toBase ↔
      dmFiniteTypeProperStacks.IsQuasiSeparatedHom R'.toBase := by
  -- The point-space topology is functorial, so a presheaf iso induces a homeomorphism.
  have pcomp : ∀ {X Y Z : SchemePresheaf.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
      (x : Points X), Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) := by
    exact pointsMap_comp
  have pid : ∀ (X : SchemePresheaf.{u}) (x : Points X), Points.map (𝟙 X) x = x := by
    exact pointsMap_id
  have pcont : ∀ {X Y : SchemePresheaf.{u}} (φ : X ⟶ Y), Continuous (Points.map φ) := by
    intro X Y φ
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have hcomp : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
        fun y => Points.map (u ≫ φ) (schemePoint U y) :=
      funext fun y => (pcomp u φ _).symm
    rw [hcomp]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
  have compactIso {X Y : SchemePresheaf.{u}} (d : X ≅ Y) :
      CompactSpace (Points X) ↔ CompactSpace (Points Y) := by
    let H : Points X ≃ₜ Points Y :=
      Homeomorph.mk
        ⟨Points.map d.hom, Points.map d.inv,
          fun x => by rw [← pcomp, d.hom_inv_id, pid],
          fun x => by rw [← pcomp, d.inv_hom_id, pid]⟩
        (pcont d.hom) (pcont d.inv)
    exact ⟨fun hX => @Homeomorph.compactSpace _ _ _ _ hX H,
      fun hY => @Homeomorph.compactSpace _ _ _ _ hY H.symm⟩
  -- Transport each affine test of the diagonal, then each affine base change of it.
  have qsIso {X Y : SchemePresheaf.{u}} {B : Scheme.{u}}
      (q : X ⟶ yoneda.obj B) (q' : Y ⟶ yoneda.obj B)
      (d : X ≅ Y) (hd : d.hom ≫ q' = q)
      (hq : dmFiniteTypeProperStacks.IsQuasiSeparatedHom q) :
      dmFiniteTypeProperStacks.IsQuasiSeparatedHom q' := by
    change ∀ (S : Scheme.{u}) (_ : IsAffine S) (s : yoneda.obj S ⟶ pullback q q),
      IsQuasiCompactHom (pullback.snd (pullback.diagonal q) s) at hq
    change ∀ (S : Scheme.{u}) (_ : IsAffine S) (s : yoneda.obj S ⟶ pullback q' q'),
      IsQuasiCompactHom (pullback.snd (pullback.diagonal q') s)
    intro S hS s
    let D : pullback q q ≅ pullback q' q' := asIso
      (pullback.map q q q' q' d.hom d.hom (𝟙 _)
        (by simpa using hd.symm) (by simpa using hd.symm))
    have hDfst : D.hom ≫ pullback.fst q' q' = pullback.fst q q ≫ d.hom := by
      simp [D, pullback.map]
    have hDsnd : D.hom ≫ pullback.snd q' q' = pullback.snd q q ≫ d.hom := by
      simp [D, pullback.map]
    have hdiag : pullback.diagonal q ≫ D.hom = d.hom ≫ pullback.diagonal q' := by
      apply pullback.hom_ext
      · simp only [Category.assoc, hDfst, pullback.diagonal_fst,
          pullback.diagonal_fst_assoc, Category.comp_id]
      · simp only [Category.assoc, hDsnd, pullback.diagonal_snd,
          pullback.diagonal_snd_assoc, Category.comp_id]
    let s' : yoneda.obj S ⟶ pullback q q := s ≫ D.inv
    let E : pullback (pullback.diagonal q) s' ≅ pullback (pullback.diagonal q') s := asIso
      (pullback.map (pullback.diagonal q) s' (pullback.diagonal q') s
        d.hom (𝟙 _) D.hom hdiag (by simp [s']))
    have hE : E.hom ≫ pullback.snd (pullback.diagonal q') s =
        pullback.snd (pullback.diagonal q) s' := by
      simp [E, pullback.map]
    intro S' hS' r
    let E' :
        pullback (pullback.snd (pullback.diagonal q) s') (yoneda.map r) ≅
        pullback (pullback.snd (pullback.diagonal q') s) (yoneda.map r) := asIso
      (pullback.map (pullback.snd (pullback.diagonal q) s') (yoneda.map r)
        (pullback.snd (pullback.diagonal q') s) (yoneda.map r)
        E.hom (𝟙 _) (𝟙 _) (by simpa using hE.symm) (by simp))
    exact (compactIso E').mp (hq S hS s' S' hS' r)
  obtain ⟨e, he⟩ := space_representation_iso_over_base R R'
  constructor
  · exact qsIso R.toBase R'.toBase e he
  · have he_inv : e.inv ≫ R.toBase = R'.toBase := by
      rw [← he]
      simp
    exact qsIso R'.toBase R.toBase e.symm he_inv

end HodgeAtoms.Stack
