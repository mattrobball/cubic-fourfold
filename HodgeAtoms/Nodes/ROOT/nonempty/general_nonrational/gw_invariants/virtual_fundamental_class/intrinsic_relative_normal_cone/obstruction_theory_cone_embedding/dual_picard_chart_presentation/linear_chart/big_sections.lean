module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.polynomial_scale

public section
open CategoryTheory AlgebraicGeometry Polynomial
namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- An automorphism of the section rings of schemes over a fixed scheme
that commutes with all pullbacks is the identity at every affine test. -/
theorem affineSectionsEquiv_fixed {W : Scheme.{u}}
    (e : ∀ {T : Scheme.{u}}, (T ⟶ W) → (Γ(T, ⊤) ≃+* Γ(T, ⊤)))
    (he : ∀ {T U : Scheme.{u}} (t : T ⟶ W) (v : U ⟶ W) (f : U ⟶ T),
      f ≫ t = v → ∀ x, e v (f.appTop x) = f.appTop (e t x))
    (R : CommRingCat.{u}) (a : Spec R ⟶ W) (x : Γ(Spec R, ⊤)) :
    e a x = x := by
  let j (B : CommRingCat.{u}) := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
  let E (B : CommRingCat.{u}) (b : Spec B ⟶ W) : B ≃+* B :=
    ((j B).symm.trans (e b)).trans (j B)
  have nat {B D : CommRingCat.{u}} (b : Spec B ⟶ W) (d : Spec D ⟶ W) (f : B ⟶ D)
      (h : Spec.map f ≫ b = d) (r : B) : E D d (f r) = f (E B b r) := by
    have hi : (j D).symm (f r) = (Spec.map f).appTop ((j B).symm r) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) r
    change j D (e d ((j D).symm (f r))) = f (j B (e b ((j B).symm r)))
    rw [hi, he b d _ h]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) _
  let P := CommRingCat.of R[X]
  let c : R ⟶ P := CommRingCat.ofHom C
  let b := Spec.map c ≫ a
  have fixed : ∀ r : R, E R a r = r := by
    refine polynomialScaleEquiv_fixed (E R a) (E P b) (nat a b c rfl) ?_ ?_
    · let z : P ⟶ R := CommRingCat.ofHom (evalRingHom 0)
      have hc : c ≫ z = 𝟙 R := by
        ext r
        exact eval_C
      have h : Spec.map z ≫ b = a := by
        dsimp only [b]
        rw [← Category.assoc, ← Spec.map_comp, hc, Spec.map_id, Category.id_comp]
      exact fun p => (nat b a z h p).symm
    · intro r
      let m : P ⟶ P := CommRingCat.ofHom (compRingHom (X * C r))
      have hc : c ≫ m = c := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro t
        exact Polynomial.C_comp (a := t) (p := X * C r)
      have h : Spec.map m ≫ b = b := by
        dsimp only [b]
        rw [← Category.assoc, ← Spec.map_comp, hc]
      exact nat b b m h
  have hx := fixed (j R x)
  change j R (e a ((j R).symm (j R x))) = j R x at hx
  rw [RingEquiv.symm_apply_apply] at hx
  exact (j R).injective hx

/-- The big structure presheaf has no nonidentity automorphism as a
presheaf of rings. Affine tests suffice to detect equality of sections. -/
theorem bigSectionsEquiv_fixed {W : Scheme.{u}}
    (e : ∀ {T : Scheme.{u}}, (T ⟶ W) → (Γ(T, ⊤) ≃+* Γ(T, ⊤)))
    (he : ∀ {T U : Scheme.{u}} (t : T ⟶ W) (v : U ⟶ W) (f : U ⟶ T),
      f ≫ t = v → ∀ x, e v (f.appTop x) = f.appTop (e t x))
    {T : Scheme.{u}} (t : T ⟶ W) (x : Γ(T, ⊤)) :
    e t x = x := by
  let j (r : Γ(T, ⊤)) := AffineSpace.homOfVector t (fun _ : PUnit.{u+1} => r)
  have h : j (e t x) = j x := by
    apply T.affineCover.hom_ext
    intro i
    let f := T.affineCover.f i
    have h' : f.appTop (e t x) = f.appTop x := by
      rw [← he t (f ≫ t) f rfl]
      exact affineSectionsEquiv_fixed e he _ (f ≫ t) _
    dsimp only [j]
    rw [AffineSpace.comp_homOfVector, AffineSpace.comp_homOfVector]
    simp only [Function.comp_def, show (T.affineCover.f i).appTop (e t x) = _ from h']
    rfl
  have hc := congrArg (fun f => Scheme.Hom.appTop f (AffineSpace.coord W (PUnit.unit : PUnit.{u+1}))) h
  simpa only [j, AffineSpace.homOfVector_appTop_coord] using hc

end HodgeAtoms.Stack
