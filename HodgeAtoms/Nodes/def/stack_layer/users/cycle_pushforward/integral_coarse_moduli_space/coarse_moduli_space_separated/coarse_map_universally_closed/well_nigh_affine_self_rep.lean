module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The self 2-fibre product of a well-nigh affine presentation is represented by an affine
scheme whose second-factor projection is finite, flat, locally finitely presented and
surjective (Stacks Project, Lemma 106.13.2, Tag 0DUM). -/
@[blueprint "well_nigh_affine_self_rep"]
theorem wellNighAffine_self_rep (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) [hV : IsAffine V]
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) v) :
    ∃ (Rrep : SpaceRep v v) (R : Scheme.{u}) (hR : IsAffine R)
      (ε : yoneda.obj R ≅ Rrep.space) (t : R ⟶ V),
      ε.hom ≫ Rrep.toBase = yoneda.map t ∧
      IsFinite t ∧ Flat t ∧ LocallyOfFinitePresentation t ∧ Surjective t := by
  obtain ⟨_, _, hrep⟩ := hv
  obtain ⟨Rrep, hP⟩ := hrep V v
  obtain ⟨Z, T', p, hp, ⟨e⟩⟩ := hP
  obtain ⟨⟨⟨hfin, hflat⟩, hlfp⟩, hsurj⟩ := hp
  let εL : yoneda.obj Z ≅ Rrep.space := asIso e.hom.left
  let ρ : yoneda.obj T' ≅ yoneda.obj V := asIso e.hom.right
  let τ : T' ≅ V := yoneda.preimageIso ρ
  have hτ : yoneda.map τ.hom = ρ.hom := by simp [τ]
  have hw : εL.hom ≫ Rrep.toBase = yoneda.map p ≫ ρ.hom := by
    simp only [εL, ρ, asIso_hom]
    exact e.hom.w
  have hcomp : εL.hom ≫ Rrep.toBase = yoneda.map (p ≫ τ.hom) := by
    rw [yoneda.map_comp, hτ]
    exact hw
  haveI := hfin
  haveI := hflat
  haveI := hlfp
  haveI := hsurj
  refine ⟨Rrep, Z, ?_, εL, p ≫ τ.hom, hcomp, ?_, ?_, ?_, ?_⟩
  · haveI : IsFinite (p ≫ τ.hom) := inferInstance
    exact isAffine_of_isAffineHom (p ≫ τ.hom)
  · exact inferInstance
  · exact inferInstance
  · exact inferInstance
  · exact inferInstance

end HodgeAtoms.Stack
