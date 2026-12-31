module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_hopf
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_presentation
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open scoped CategoryTheory.Obj TensorProduct MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The left coordinate maps on global functions of affine schemes acted on by the same affine group are natural for pullbacks of functions along all equivariant morphisms. -/
theorem frameActionOnGamma {R H : Type u} [CommRing R] [CommRing H] [Algebra R H]
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    (e : G ≅ (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
    {I : Type*} (W : I → Over (Spec (CommRingCat.of R)))
    [∀ j, IsAffine (W j).left] [∀ j, ModObj G (W j)] :
    let br : (algSpec (CommRingCat.of R)).Braided := AlgebraicGeometry.braidedAlgSpec
    let A : I → Type u := fun j => Γ((W j).left, ⊤)
    let alg : ∀ j, Algebra R (A j) := fun j =>
      ((W j).hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    let B := op (CommAlgCat.of R H)
    let D := fun j => op (CommAlgCat.of R (A j))
    ∃ (i : ∀ j, W j ≅ (algSpec (CommRingCat.of R)).obj (D j))
      (θ : ∀ j, A j →ₐ[R] H ⊗[R] A j),
      (∀ j, (i j).hom.left = (W j).left.isoSpec.hom) ∧
      (∀ j, (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (θ j)).op =
        Functor.OplaxMonoidal.δ (algSpec (CommRingCat.of R)) B (D j) ≫
        (e.inv ⊗ₘ (i j).inv) ≫ γ[G,W j] ≫ (i j).hom) ∧
      ∀ j k (u : W j ⟶ W k) [IsModHom G u],
        ∃ f : A k →ₐ[R] A j, f.toRingHom = u.left.appTop.hom ∧
          ∀ x, θ j (f x) = Algebra.TensorProduct.map (AlgHom.id R H) f (θ k x) := by
  intro br A alg B D
  have : (algSpec (CommRingCat.of R)).Faithful := algSpec.instFaithful
  have : (algSpec (CommRingCat.of R)).Full := algSpec.instFull
  have hi : ∀ j, ∃ i : W j ≅ (algSpec (CommRingCat.of R)).obj (D j),
      i.hom.left = (W j).left.isoSpec.hom := fun j => Stack.affine_over_presentation (W j)
  choose i hi using hi
  obtain ⟨θ,ht,hn⟩ := frameActionOnFunctions (R := R) (H := H)
    (algSpec (CommRingCat.of R)) e W A i
  refine ⟨i,θ,hi,ht,?_⟩
  intro j k u hu
  have hcomp : (W j).hom.appTop = (W k).hom.appTop ≫ u.left.appTop := by
    rw [← Scheme.Hom.comp_appTop, Over.w u]
  let f : A k →ₐ[R] A j :=
    { toRingHom := u.left.appTop.hom
      commutes' := fun x => congrArg (fun p : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ((W j).left, ⊤) =>
        p.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x)) hcomp.symm }
  refine ⟨f,rfl,hn j k u f ?_⟩
  apply (cancel_epi (i j).hom).1
  rw [Iso.hom_inv_id_assoc]
  apply (cancel_mono (i k).hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, TauCeti.algSpec_map_left_ofAlgHom R f, hi, hi]
  exact Scheme.isoSpec_hom_naturality u.left

end HodgeAtoms
