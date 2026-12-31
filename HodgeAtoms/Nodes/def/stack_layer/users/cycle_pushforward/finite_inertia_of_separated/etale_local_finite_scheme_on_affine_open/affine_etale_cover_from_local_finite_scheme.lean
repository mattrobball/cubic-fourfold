module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_scheme_on_affine_open.affine_etale_cover_from_local_finite_scheme.base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_scheme_on_affine_open.affine_etale_cover_from_local_finite_scheme.finite_sigma

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- For an algebraic space presheaf, pointwise finite representatives over affine étale
neighborhoods of an affine open can be refined to one affine étale surjection carrying a finite
representative. -/
@[blueprint "finite_inertia_of_separated.affine_etale_cover_from_local_finite_scheme"]
theorem affine_etale_cover_from_local_finite_scheme
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    (U : E.Opens) (hU : IsAffineOpen U)
    (hLoc : ∀ e : E, e ∈ U → ∃ (V : Scheme.{u}) (v : V ⟶ E),
      IsAffine V ∧ Etale v ∧ e ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V) (iso : yoneda.obj Z ≅ pullback q (yoneda.map v)),
          IsFinite f ∧ iso.hom ≫ pullback.snd q (yoneda.map v) = yoneda.map f) :
    ∃ (V : Scheme.{u}) (v : V ⟶ U),
      IsAffine V ∧ Etale v ∧ Surjective v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ pullback q
            (yoneda.map (v ≫ Scheme.Opens.ι U))),
          IsFinite f ∧
            iso.hom ≫ pullback.snd q (yoneda.map (v ≫ Scheme.Opens.ι U)) = yoneda.map f := by
  classical
  -- For each point of `U`: an affine open of the given neighborhood, lying over `U`, whose image
  -- contains the point and which carries a finite representative.
  have hPt : ∀ e : U, ∃ (W : Scheme.{u}) (a : W ⟶ U), IsAffine W ∧ Etale a ∧
      e ∈ Set.range a ∧
      ∃ (Z : Scheme.{u}) (f : Z ⟶ W)
        (iso : yoneda.obj Z ≅ pullback q (yoneda.map (a ≫ Scheme.Opens.ι U))),
        IsFinite f ∧
          iso.hom ≫ pullback.snd q (yoneda.map (a ≫ Scheme.Opens.ι U)) = yoneda.map f := by
    intro e
    obtain ⟨V, v, hV, hv, ⟨x, hx⟩, Z, f, iso, hf, hc⟩ := hLoc e.1 e.2
    have hxU : x ∈ v ⁻¹ᵁ U := by
      show v x ∈ (U : Set E)
      rw [hx]; exact e.2
    obtain ⟨W, hWaff, hxW, hle⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens) hxU
    let a : (W : Scheme.{u}) ⟶ U := v.resLE U W hle
    have ha : a ≫ Scheme.Opens.ι U = Scheme.Opens.ι W ≫ v := Scheme.Hom.resLE_comp_ι _ _
    have haff : IsAffine (W : Scheme.{u}) := hWaff
    have hEt : Etale a := inferInstance
    refine ⟨W, a, haff, hEt, ⟨⟨x, hxW⟩, ?_⟩, ?_⟩
    · apply Subtype.ext
      have : (Scheme.Opens.ι U) (a ⟨x, hxW⟩) = v x := by
        show (a ≫ Scheme.Opens.ι U) ⟨x, hxW⟩ = v x
        rw [ha]; rfl
      rw [hx] at this
      exact this
    · rw [ha]
      exact finite_representative_base_change q v f iso hf hc (Scheme.Opens.ι W)
  choose W a hWaff hEt hmem hrep using hPt
  -- `U` is quasi-compact; finitely many of these images cover it.
  have : IsAffine (U : Scheme.{u}) := hU
  obtain ⟨t, ht⟩ := (isCompact_univ (X := (U : Scheme.{u}))).elim_finite_subcover
    (fun e : U => Set.range (a e)) (fun e => (a e).isOpenMap.isOpen_range)
    (fun e _ => Set.mem_iUnion.2 ⟨e, hmem e⟩)
  let W' : t → Scheme.{u} := fun j => W j.1
  let a' : ∀ j : t, W' j ⟶ U := fun j => a j.1
  have hdesc : Sigma.desc a' ≫ Scheme.Opens.ι U =
      Sigma.desc (fun j : t => a' j ≫ Scheme.Opens.ι U) := by
    ext j; simp
  refine ⟨∐ W', Sigma.desc a', inferInstance, ?_, ?_, ?_⟩
  · have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
    exact IsZariskiLocalAtSource.sigmaDesc (fun j => hEt j.1)
  · apply Surjective.sigmaDesc_of_union_range_eq_univ
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨e, he, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨⟨e, he⟩, hy⟩
  · rw [hdesc]
    exact finite_representative_sigma hF q W' (fun j => a' j ≫ Scheme.Opens.ι U)
      (fun j => hrep j.1)

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
