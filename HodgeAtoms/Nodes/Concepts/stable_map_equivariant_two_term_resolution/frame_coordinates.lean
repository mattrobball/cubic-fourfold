module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_regular
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_delta
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_gamma
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_presentation
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj TensorProduct MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate coaction on affine schemes with group action fixes functions pulled back along any invariant map to an affine base, is natural for equivariant maps and becomes regular on equivariant products. -/
theorem frameTorsorCoordinateAlgebraOverBase {R : Type u} [CommRing R]
    (G : Grp (Over (Spec (CommRingCat.of R)))) [IsAffineHom G.X.hom]
    {I : Type*} (W : I → Over (Spec (CommRingCat.of R)))
    [∀ j, IsAffine (W j).left] [∀ j, ModObj G.X (W j)] :
    let A : I → Type u := fun j => Γ((W j).left, ⊤)
    let _alg : ∀ j, Algebra R (A j) := fun j =>
      ((W j).hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    ∃ (H : CommHopfAlgCat.{u} R) (θ : ∀ j, A j →ₐ[R] H ⊗[R] A j),
      (∀ j k (u : W j ⟶ W k) [IsModHom G.X u],
        ∃ f : A k →ₐ[R] A j, f.toRingHom = u.left.appTop.hom ∧
          ∀ x, θ j (f x) = Algebra.TensorProduct.map (AlgHom.id R H) f (θ k x)) ∧
      (∀ j (U : Over (Spec (CommRingCat.of R))) [IsAffine U.left]
        (π : W j ⟶ U), γ[G.X,W j] ≫ π = snd G.X (W j) ≫ π →
          ∀ x, θ j (π.left.appTop.hom x) = 1 ⊗ₜ[R] π.left.appTop.hom x) ∧
      ∀ j (U : Over (Spec (CommRingCat.of R))) [IsAffine U.left]
        (π : W j ⟶ U) (w : G.X ⊗ U ≅ W j),
        w.hom ≫ π = snd G.X U →
        @IsModHom _ _ _ _ _ _ G.X _ _ (W j) (TauCeti.freeModObj G.X U) _ w.hom →
        let _algU : Algebra R Γ(U.left, ⊤) :=
          (U.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
        ∃ b : A j ≃ₐ[R] H ⊗[R] Γ(U.left, ⊤),
          (∀ a, b (π.left.appTop.hom a) = 1 ⊗ₜ[R] a) ∧
          ∀ x, Algebra.TensorProduct.map (AlgHom.id R H) b.toAlgHom (θ j x) =
            (TensorProduct.assoc R H H Γ(U.left, ⊤)) (Algebra.TensorProduct.map
              (Bialgebra.comulAlgHom R H) (AlgHom.id R _) (b x)) := by
  intro A alg
  let br : (algSpec (CommRingCat.of R)).Braided := braidedAlgSpec
  have : (algSpec (CommRingCat.of R)).Faithful := algSpec.instFaithful
  have : (algSpec (CommRingCat.of R)).Full := algSpec.instFull
  obtain ⟨H,e,hm⟩ := frameHopfPresentation G
  obtain ⟨i,θ,hi,ht,hn⟩ := frameActionOnGamma (R := R) (H := H) e W
  refine ⟨H,θ,hn,?_,?_⟩
  · intro j U hU π hπ x
    let algU : Algebra R Γ(U.left, ⊤) :=
      (U.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    obtain ⟨l, hl⟩ := Stack.affine_over_presentation (R := R) U
    have hcomp : (W j).hom.appTop = U.hom.appTop ≫ π.left.appTop := by
      rw [← Scheme.Hom.comp_appTop, Over.w π]
    let f : Γ(U.left, ⊤) →ₐ[R] A j :=
      { toRingHom := π.left.appTop.hom
        commutes' := fun x => congrArg (fun p : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ((W j).left, ⊤) =>
          p.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x)) hcomp.symm }
    have hp : (i j).hom ≫ (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op =
        π ≫ l.hom := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, Over.comp_left, TauCeti.algSpec_map_left_ofAlgHom R f, hi, hl]
      exact Scheme.isoSpec_hom_naturality π.left
    let B := op (CommAlgCat.of R H)
    let C := op (CommAlgCat.of R (A j))
    let p := (CommAlgCat.ofHom f).op
    have h : (CommAlgCat.ofHom (θ j)).op ≫ p = snd B C ≫ p := by
      apply (algSpec (CommRingCat.of R)).map_injective
      dsimp only [p]
      rw [Functor.map_comp, ht, Category.assoc, Category.assoc, Category.assoc,
        hp, ← Category.assoc γ[G.X,W j], hπ, Category.assoc,
        ← Category.assoc (e.inv ⊗ₘ (i j).inv), tensorHom_snd, Category.assoc,
        ← hp, Iso.inv_hom_id_assoc, ← Category.assoc, Functor.OplaxMonoidal.δ_snd,
        Functor.map_comp]
    exact congrArg (fun g => g.unop.hom x) h
  intro j U hU π w hw he algU
  obtain ⟨l, hl⟩ := Stack.affine_over_presentation (R := R) U
  have hcomp : (W j).hom.appTop = U.hom.appTop ≫ π.left.appTop := by
    rw [← Scheme.Hom.comp_appTop, Over.w π]
  let f : Γ(U.left, ⊤) →ₐ[R] A j :=
    { toRingHom := π.left.appTop.hom
      commutes' := fun x => congrArg (fun p : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ((W j).left, ⊤) =>
        p.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x)) hcomp.symm }
  have hp : (i j).hom ≫ (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op =
      π ≫ l.hom := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, TauCeti.algSpec_map_left_ofAlgHom R f, hi, hl]
    exact Scheme.isoSpec_hom_naturality π.left
  exact frameRegularCoordinates (R := R) (H := H) (A := Γ(U.left, ⊤)) (B := A j)
    (algSpec (CommRingCat.of R)) e l (i j) w π hw he f (Bialgebra.comulAlgHom R H)
    (θ j) hp hm (ht j)

set_option backward.isDefEq.respectTransparency false in
/-- For any family of affine schemes with an action of an affine group, one Hopf algebra gives natural left coordinate maps throughout the family. Every equivariant product trivialization over an affine scheme identifies the coordinate map with comultiplication on the first factor and the base map with the inclusion on the right. -/
theorem frameTorsorCoordinateAlgebra {R : Type u} [CommRing R]
    (G : Grp (Over (Spec (CommRingCat.of R)))) [IsAffineHom G.X.hom]
    {I : Type*} (W : I → Over (Spec (CommRingCat.of R)))
    [∀ j, IsAffine (W j).left] [∀ j, ModObj G.X (W j)] :
    let A : I → Type u := fun j => Γ((W j).left, ⊤)
    let _alg : ∀ j, Algebra R (A j) := fun j =>
      ((W j).hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    ∃ (H : CommHopfAlgCat.{u} R) (θ : ∀ j, A j →ₐ[R] H ⊗[R] A j),
      (∀ j k (u : W j ⟶ W k) [IsModHom G.X u],
        ∃ f : A k →ₐ[R] A j, f.toRingHom = u.left.appTop.hom ∧
          ∀ x, θ j (f x) = Algebra.TensorProduct.map (AlgHom.id R H) f (θ k x)) ∧
      ∀ j (U : Over (Spec (CommRingCat.of R))) [IsAffine U.left]
        (π : W j ⟶ U) (w : G.X ⊗ U ≅ W j),
        w.hom ≫ π = snd G.X U →
        @IsModHom _ _ _ _ _ _ G.X _ _ (W j) (TauCeti.freeModObj G.X U) _ w.hom →
        let _algU : Algebra R Γ(U.left, ⊤) :=
          (U.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
        ∃ b : A j ≃ₐ[R] H ⊗[R] Γ(U.left, ⊤),
          (∀ a, b (π.left.appTop.hom a) = 1 ⊗ₜ[R] a) ∧
          ∀ x, Algebra.TensorProduct.map (AlgHom.id R H) b.toAlgHom (θ j x) =
            (TensorProduct.assoc R H H Γ(U.left, ⊤)) (Algebra.TensorProduct.map
              (Bialgebra.comulAlgHom R H) (AlgHom.id R _) (b x)) := by
  intro A alg
  obtain ⟨H,θ,hn,_,ht⟩ := frameTorsorCoordinateAlgebraOverBase G W
  exact ⟨H,θ,hn,ht⟩

end HodgeAtoms
