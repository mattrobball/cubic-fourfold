module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A section of a presheaf over the spectrum of a separably closed field lifts through
an etale presentation: the representing pullback of the atlas along the section is
etale and surjective over the field spectrum, hence has a point over the separably
closed field. -/
@[blueprint "field_triple_atlas_lift"]
theorem fieldTriple_atlasLift {F : SchemePresheaf.{u}} (π : EtalePresentation F)
    (Ksep : Type u) [Field Ksep] [IsSepClosed Ksep]
    (x : F.obj (Opposite.op (Spec (.of Ksep)))) :
    ∃ l : Spec (.of Ksep) ⟶ π.U, π.a.app _ l = x := by
  classical
  set t : yoneda.obj (Spec (.of Ksep)) ⟶ F := yonedaEquiv.symm x with htdef
  set E := π.isEtaleAtlas.relativelyRepresentable.pullback t with hEdef
  set fst' := π.isEtaleAtlas.relativelyRepresentable.fst' t with hfst'def
  set snd := π.isEtaleAtlas.relativelyRepresentable.snd t with hsnddef
  have hrep : IsPullback (yoneda.map fst') (yoneda.map snd) π.a t :=
    π.isEtaleAtlas.relativelyRepresentable.isPullback' t
  have hets : Etale snd := π.isEtaleAtlas.etale_snd t
  have hsurj : Surjective snd := π.isEtaleAtlas.surjective_snd t
  obtain ⟨e, he⟩ := hsurj.surj ((𝟙 (Spec (.of Ksep))) default)
  obtain ⟨l0, hl0snd, -⟩ :=
    Scheme.exists_fac_of_etale_of_isSepClosed snd (𝟙 (Spec (.of Ksep))) e he
  refine ⟨l0 ≫ fst', ?_⟩
  have hx : x = yonedaEquiv t := (Equiv.apply_symm_apply yonedaEquiv x).symm
  rw [hx]
  have step1 : π.a.app (Opposite.op (Spec (.of Ksep))) (l0 ≫ fst')
      = yonedaEquiv (yoneda.map (l0 ≫ fst') ≫ π.a) := by
    simp [yonedaEquiv, yoneda_map_app]
  have step2 : yoneda.map (l0 ≫ fst') ≫ π.a = yoneda.map (l0 ≫ snd) ≫ t := by
    calc yoneda.map (l0 ≫ fst') ≫ π.a
        = yoneda.map l0 ≫ (yoneda.map fst' ≫ π.a) := by
          simp only [yoneda.map_comp, Category.assoc]
      _ = yoneda.map l0 ≫ (yoneda.map snd ≫ t) := by rw [hrep.w]
      _ = yoneda.map (l0 ≫ snd) ≫ t := by
          simp only [yoneda.map_comp, Category.assoc]
  have step3 : yonedaEquiv (yoneda.map (l0 ≫ snd) ≫ t) = yonedaEquiv t := by
    rw [hl0snd]
    simp [yonedaEquiv]
  exact step1.trans (by rw [step2, step3])

end HodgeAtoms.Stack
