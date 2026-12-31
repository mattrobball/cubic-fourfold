module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.affine_character
public import Mathlib.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- The weight of a natural scalar action on a connected affine scheme
determines its value on every affine scheme mapping to that chart. -/
theorem bigJFixed_spec_character (U : Scheme.{u}) [IsAffine U] [ConnectedSpace U]
    (s : ∀ (V : Scheme.{u}), (V ⟶ U) → Γ(V, ⊤)ˣ →* Γ(V, ⊤))
    (hs : ∀ {V W : Scheme.{u}} (f : W ⟶ V) (a : V ⟶ U) (x : Γ(V, ⊤)ˣ),
      f.appTop.hom (s V a x) = s W (f ≫ a) (Units.map f.appTop.hom.toMonoidHom x)) :
    ∃ n : ℤ, ∀ (V : Scheme.{u}) [IsAffine V] (a : V ⟶ U) (x : Γ(V, ⊤)ˣ),
      s V a x = ((x ^ n : Γ(V, ⊤)ˣ) : Γ(V, ⊤)) := by
  let R := ↥Γ(U, ⊤)
  let : ConnectedSpace (PrimeSpectrum R) := U.isoSpec.hom.homeomorph.connectedSpace_iff.mp inferInstance
  let q (A : Type u) [CommRing A] [Algebra R A] :=
    Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ U.isoSpec.inv
  let e (A : Type u) [CommRing A] := Scheme.ΓSpecIso (CommRingCat.of A)
  let t (A : Type u) [CommRing A] [Algebra R A] : Aˣ →* A :=
    (e A).hom.hom.toMonoidHom.comp ((s _ (q A)).comp
      (Units.map (e A).inv.hom.toMonoidHom))
  have ht : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (f : A →ₐ[R] B) (x : Aˣ), f (t A x) = t B (Units.map f.toMonoidHom x) := by
    intro A B _ _ _ _ f x
    let g := Spec.map (CommRingCat.ofHom f.toRingHom)
    have hg : g ≫ q A = q B := by
      dsimp only [g, q]
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show f.toRingHom.comp (algebraMap R A) = algebraMap R B from
          RingHom.ext (fun r => f.commutes r)]
    have hn (y : Γ(Spec (CommRingCat.of A), ⊤)) :
        (e B).hom.hom (g.appTop.hom y) = f ((e A).hom.hom y) := by
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom f.toRingHom)) y
    have hx : Units.map g.appTop.hom.toMonoidHom (Units.map (e A).inv.hom.toMonoidHom x) =
        Units.map (e B).inv.hom.toMonoidHom (Units.map f.toMonoidHom x) := by
      apply Units.ext
      apply (ConcreteCategory.bijective_of_isIso (e B).hom).injective
      change (e B).hom.hom (g.appTop.hom ((e A).inv.hom x.val)) =
        (e B).hom.hom ((e B).inv.hom (f x.val))
      rw [hn]
      simp [e]
    change f ((e A).hom.hom (s _ (q A) _)) = (e B).hom.hom (s _ (q B) _)
    rw [← hn, hs, hg, hx]
  obtain ⟨n, hn, -⟩ := bigJFixed_affine_character R t ht
  refine ⟨n, ?_⟩
  intro V _ a x
  let A := ↥Γ(V, ⊤)
  let : Algebra R A := a.appTop.hom.toAlgebra
  have hq : q A = V.isoSpec.inv ≫ a := Scheme.isoSpec_inv_naturality a
  have h := hn A x
  change (e A).hom.hom (s _ (q A) (Units.map (e A).inv.hom.toMonoidHom x)) = _ at h
  rw [hq] at h
  have he : (e A).inv = V.isoSpec.inv.appTop := (Scheme.isoSpec_inv_appTop V).symm
  rw [he, ← hs, ← he] at h
  simpa [e] using h

end HodgeAtoms
