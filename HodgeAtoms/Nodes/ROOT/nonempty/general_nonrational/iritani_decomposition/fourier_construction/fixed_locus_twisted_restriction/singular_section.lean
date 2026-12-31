module
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Sites.BigZariski
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- An étale family of nodes on an étale base change gives a section
over an affine étale neighbourhood. The section is open and closed in
the new relative singular subscheme, even over a nonreduced base. -/
theorem bigJFixed_singular_section {R L : Type} [CommRing R] [CommRing L]
    [Algebra R L] [Algebra.Etale R L]
    {X C : Scheme.{0}} [X.Over (Spec (.of R))] [C.Over (Spec (.of L))]
    [PrestableFamily (X ↘ Spec (.of R))] [PrestableFamily (C ↘ Spec (.of L))]
    {p : C ⟶ X} (pb : IsPullback p (C ↘ Spec (.of L)) (X ↘ Spec (.of R)) (Spec.algebraMap R L))
    {D : Scheme.{0}} (d : D ⟶ (C.singularLocus L).subscheme)
    (hd : Etale (d ≫ (C.singularLocus L).subschemeι ≫ (C ↘ Spec (.of L))))
    {x : X} (hx : x ∈ Set.range (d ≫ (C.singularLocus L).subschemeι ≫ p)) :
    ∃ (A : Type) (_ : CommRing A) (a : Spec (.of A) ⟶ Spec (.of R)) (Y : Scheme.{0})
      (_ : Y.Over (Spec (.of A))) (_ : PrestableFamily (Y ↘ Spec (.of A))) (u : Y ⟶ X)
      (s : Spec (.of A) ⟶ (Y.singularLocus A).subscheme),
      Etale a ∧ IsPullback u (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) a ∧
      s ≫ (Y.singularLocus A).subschemeι ≫ (Y ↘ Spec (.of A)) = 𝟙 _ ∧
      IsOpenImmersion s ∧ IsClosedImmersion s ∧
      x ∈ Set.range (s ≫ (Y.singularLocus A).subschemeι ≫ u) := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨i,v,hv⟩ := D.affineCover.exists_eq y
  obtain ⟨A,hA⟩ := D.exists_spec_affineCover_X i
  let f := (eqToIso hA).inv ≫ D.affineCover.f i
  have : IsOpenImmersion f := by unfold f; infer_instance
  let j := (C.singularLocus L).subschemeι
  let π := (C ↘ Spec (.of L))
  obtain ⟨r,hr⟩ := Spec.map_surjective (f ≫ d ≫ j ≫ π)
  let : Algebra L A := r.hom.toAlgebra
  let t := Spec.algebraMap L A
  have ht : t = f ≫ d ≫ j ≫ π := hr
  have : Etale t := by rw [ht]; exact inferInstanceAs (Etale (f ≫ d ≫ (C.singularLocus L).subschemeι ≫ (C ↘ Spec (.of L))))
  let Y := pullback π t
  let g := pullback.fst π t
  let q := pullback.snd π t
  let : Y.Over (Spec (.of A)) := ⟨q⟩
  have h : IsPullback g (Y ↘ Spec (.of A)) (C ↘ Spec (.of L)) (Spec.algebraMap L A) :=
    IsPullback.of_hasPullback π t
  have hY : PrestableFamily (Y ↘ Spec (.of A)) :=
    MorphismProperty.of_isPullback (P := @PrestableFamily) h inferInstance
  have hZ := Scheme.isPullback_singularLocus_subschemeι (R := L) (R' := A) h
  let b := pullback.lift (f ≫ d ≫ j) (𝟙 _) (show (f ≫ d ≫ j) ≫ π = 𝟙 _ ≫ t by
    rw [Category.id_comp,ht,Category.assoc f,Category.assoc d])
  have bg : b ≫ g = f ≫ d ≫ j := pullback.lift_fst ..
  have bq : b ≫ (Y ↘ Spec (.of A)) = 𝟙 _ := pullback.lift_snd ..
  let s := hZ.lift b (f ≫ d) (by rw [bg,Category.assoc]; rfl)
  let k := (Y.singularLocus A).subschemeι
  have sk : s ≫ k = b := hZ.lift_fst ..
  have sec : s ≫ k ≫ (Y ↘ Spec (.of A)) = 𝟙 _ := by rw [← Category.assoc,sk,bq]
  have : Unramified (k ≫ (Y ↘ Spec (.of A))) :=
    ((atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec _ (Iso.refl _)).mp
      hY.atWorstNodalOfRelativeDimensionOne).unramified_singularLocus
  refine ⟨A,_,t ≫ Spec.algebraMap R L,Y,inferInstance,hY,g ≫ p,s,by infer_instance,
    h.paste_horiz pb,sec,s.isOpenImmersion_of_comp_eq_id sec,s.isClosedImmersion_of_comp_eq_id sec,?_⟩
  have eq : s ≫ k ≫ g ≫ p = f ≫ d ≫ j ≫ p := by
    rw [← Category.assoc,sk,← Category.assoc,bg,Category.assoc f,Category.assoc d]
  change x ∈ Set.range (s ≫ k ≫ (g ≫ p))
  rw [eq]
  refine ⟨(eqToIso hA).hom v,?_⟩
  have fv : f ((eqToIso hA).hom v) = y := by
    rw [← Scheme.Hom.comp_apply]
    unfold f
    rw [Iso.hom_inv_id_assoc,hv]
  rw [Scheme.Hom.comp_apply,fv]
  exact hy

end HodgeAtoms
