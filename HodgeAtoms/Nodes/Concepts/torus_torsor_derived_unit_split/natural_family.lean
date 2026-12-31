module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Tactic.Choose
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_retraction
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_naturality
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.appTop_weight

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open scoped CategoryTheory.Obj MonObj

namespace HodgeAtoms.Stack

universe u

/-- Simultaneous retractions on functions on a family of affine torsors
commute with every equivariant square, including changes of base. -/
theorem natural_affine_torsor_retractions {R Λ : Type u} [CommRing R] [CommGroup Λ]
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    (e : G ≅ ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X) [IsMonHom e.hom]
    {I : Type*} (U W : I → Over (Spec (CommRingCat.of R)))
    (π : ∀ i, W i ⟶ U i) (act : ∀ i, ModObj G (W i))
    (hT : ∀ i, letI := act i; IsFppfGTorsor (G := G) (π i))
    (hU : ∀ i, IsAffine (U i).left) (hπ : ∀ i, IsAffineHom (π i).left) :
    ∃ ρ : ∀ i, Γ((W i).left, ⊤) →+ Γ((U i).left, ⊤),
      (∀ i b a, ρ i ((π i).left.appTop.hom b * a) = b * ρ i a) ∧
      (∀ i b, ρ i ((π i).left.appTop.hom b) = b) ∧
      ∀ i j (f : W i ⟶ W j) (k : U i ⟶ U j),
        letI := act i
        letI := act j
        f ≫ π j = π i ≫ k → IsModHom G f →
        ∀ a, k.left.appTop.hom (ρ j a) = ρ i (f.left.appTop.hom a) := by
  have hW (i : I) : IsAffine (W i).left := by
    haveI := hU i
    haveI := hπ i
    exact isAffine_of_isAffineHom (π i).left
  have h := fun i : I =>
    letI := act i
    haveI := hT i
    haveI := hU i
    haveI := hW i
    affineSplitTorusTorsorGammaRetraction e (π i)
  choose a inst ρ ha hm hl hr hw using h
  refine ⟨ρ, hl, hr, ?_⟩
  intro i j f k hfk hf
  haveI := (hT i).isFlat
  haveI := (hT i).isSurjective
  haveI := hW i
  haveI := hW j
  letI := act i
  letI := act j
  letI : Algebra R Γ((W i).left, ⊤) :=
    ((W i).hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
  letI : Algebra R Γ((W j).left, ⊤) :=
    ((W j).hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
  letI := inst i
  letI := inst j
  exact affineTorsorRetraction_naturality (π i).left (π j).left f.left k.left
    (congrArg CommaMorphism.left hfk) (ρ i) (ρ j)
    (Comodule.weightProj R Λ Γ((W i).left, ⊤) 1)
    (Comodule.weightProj R Λ Γ((W j).left, ⊤) 1) (hw i) (hw j)
    (weightProj_appTop_of_isModHom e f (a i) (a j) (ha i) (ha j) (hm i) (hm j) 1)

end HodgeAtoms.Stack
