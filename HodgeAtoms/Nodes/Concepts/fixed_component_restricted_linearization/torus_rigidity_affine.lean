module

public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.laurent_idempotent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_fiber_product_global_functions
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.unit_eval.api
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.Unramified.Pi
public import TauCeti.RingTheory.Flat.Pi

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

universe u

/-- The identity section of the split torus of rank `r` over the affine base `U`, pulled back
to a section of the torus pullback `T ×_S U → U`. -/
noncomputable def torusUnitSection {k : Type u} [Field k] (r : ℕ) {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) :
    U ⟶ pullback (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X.hom g :=
  pullback.lift
    (g ≫ (η[(splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X]).left)
    (𝟙 U)
    (by
      let S := Spec (CommRingCat.of k)
      let T := splitTorusOver S (ULift.{u} (Fin r))
      have hη : (η[T.X]).left ≫ T.X.hom = 𝟙 S := by
        simpa using (η[T.X]).w
      rw [Category.assoc, hη, Category.comp_id]
      rw [Category.id_comp])

/-- The identity section's projection to the base is the identity. -/
theorem torusUnitSection_snd {k : Type u} [Field k] (r : ℕ) {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) :
    torusUnitSection r g ≫
        pullback.snd (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X.hom g =
      𝟙 U :=
  pullback.lift_snd _ _ _

/-- The identity section's projection to the torus is the base change of the identity section. -/
theorem torusUnitSection_fst {k : Type u} [Field k] (r : ℕ) {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) :
    torusUnitSection r g ≫
        pullback.fst (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X.hom g =
      g ≫ (η[(splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X]).left :=
  pullback.lift_fst _ _ _

/-- Sections of a finite formally unramified morphism over a torus pullback over an affine base,
which agree after pullback along the identity section, are equal. -/
theorem sections_eq_of_unit_section {k : Type u} [Field k] {r : ℕ} {U I : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) [IsAffine U]
    (f : I ⟶ pullback (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X.hom g)
    [IsFinite f] [FormallyUnramified f]
    (s s' :
      pullback (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X.hom g ⟶ I)
    (hs : s ≫ f = 𝟙 _) (hs' : s' ≫ f = 𝟙 _)
    (h : torusUnitSection r g ≫ s = torusUnitSection r g ≫ s') : s = s' := by
  classical
  let S := Spec (CommRingCat.of k)
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let Λ := Multiplicative (Fin r →₀ ℤ)
  let V := pullback T.X.hom g
  let A := (Γ(U, ⊤) : Type u)
  let R := (Γ(V, ⊤) : Type u)
  let B := (Γ(I, ⊤) : Type u)
  haveI : IsAffine V := inferInstance
  haveI : IsAffine I := isAffine_of_isAffineHom f
  let u : U ⟶ V := torusUnitSection r g
  have hu_snd : u ≫ pullback.snd T.X.hom g = 𝟙 U := pullback.lift_snd _ _ _
  have hu_fst : u ≫ pullback.fst T.X.hom g = g ≫ (η[T.X]).left := pullback.lift_fst _ _ _
  obtain ⟨e0, he_mono0, he_snd0⟩ :=
    splitTorusFiberProductGlobalFunctions_tracked (r := r) g
  let e : R ≃+* MonoidAlgebra A Λ := e0
  have he_mono : ∀ χ : Fin r → ℤ,
      e ((Scheme.Γ.map (pullback.fst T.X.hom g).op) (splitTorusMonomial S χ)) =
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm χ)) 1 :=
    he_mono0
  have he_snd : ∀ a : A,
      e ((Scheme.Γ.map (pullback.snd T.X.hom g).op) a) =
        MonoidAlgebra.single 1 a :=
    he_snd0
  have h_eps : ∀ x : R, u.appTop.hom x =
      MonoidAlgebra.augmentation A Λ (e x) := by
    have hcomp : u.appTop.hom.comp e.symm.toRingHom =
        MonoidAlgebra.augmentation A Λ := by
      apply MonoidAlgebra.ringHom_ext
      · intro a
        have hsymm : e.symm (MonoidAlgebra.single 1 a) =
            (Scheme.Γ.map (pullback.snd T.X.hom g).op) a := by
          apply e.injective
          rw [e.apply_symm_apply]
          exact (he_snd a).symm
        change u.appTop.hom (e.symm (MonoidAlgebra.single 1 a)) =
          MonoidAlgebra.augmentation A Λ (MonoidAlgebra.single 1 a)
        rw [hsymm, MonoidAlgebra.augmentation_single,
          Scheme.Γ_map (pullback.snd T.X.hom g).op]
        have htop := congrArg Scheme.Hom.appTop hu_snd
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at htop
        -- Apply the identity on global sections to `a`.
        have hres : u.appTop.hom
            ((pullback.snd T.X.hom g).appTop.hom a) = a := by
          have h2 := congrArg (fun φ : Γ(U, ⊤) ⟶ Γ(U, ⊤) =>
            CommRingCat.Hom.hom φ a) htop
          rw [CommRingCat.hom_comp, CommRingCat.hom_id] at h2
          simpa [RingHom.comp_apply] using h2
        exact hres
      · intro m
        let χ : Fin r → ℤ := fun i => (Multiplicative.toAdd m) i
        have hχm : Finsupp.equivFunOnFinite.symm χ = Multiplicative.toAdd m := by
          apply Finsupp.ext
          intro i
          rw [Finsupp.equivFunOnFinite_symm_apply_apply]
        have hof : (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm χ) : Λ) = m := by
          change Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm χ) =
            Multiplicative.ofAdd (Multiplicative.toAdd m)
          rw [hχm]
        have hsymm : e.symm (MonoidAlgebra.single m 1) =
            (Scheme.Γ.map (pullback.fst T.X.hom g).op) (splitTorusMonomial S χ) := by
          apply e.injective
          rw [e.apply_symm_apply]
          have hmono := he_mono χ
          rw [hof] at hmono
          exact hmono.symm
        change u.appTop.hom (e.symm (MonoidAlgebra.single m 1)) =
          MonoidAlgebra.augmentation A Λ (MonoidAlgebra.single m 1)
        rw [hsymm, MonoidAlgebra.augmentation_single]
        -- Evaluate the pulled-back monomial along the identity section.
        have hmono_eval :
            Scheme.Γ.map u.op ((Scheme.Γ.map (pullback.fst T.X.hom g).op)
              (splitTorusMonomial S χ)) = 1 := by
          have hstep1 :
              Scheme.Γ.map u.op ((Scheme.Γ.map (pullback.fst T.X.hom g).op)
                (splitTorusMonomial S χ)) =
              Scheme.Γ.map (u ≫ pullback.fst T.X.hom g).op (splitTorusMonomial S χ) := by
            rw [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp,
              ConcreteCategory.comp_apply]
          have h3 : Scheme.Γ.map (η[T.X]).left.op (splitTorusMonomial S χ) = 1 := by
            simpa using (splitTorusMonomial_pullback_one (S := S) (r := r) χ)
          have h2 :
              Scheme.Γ.map (g ≫ (η[T.X]).left).op (splitTorusMonomial S χ) =
              Scheme.Γ.map g.op (Scheme.Γ.map (η[T.X]).left.op
                (splitTorusMonomial S χ)) := by
            rw [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp,
              ConcreteCategory.comp_apply]
          calc
            Scheme.Γ.map u.op ((Scheme.Γ.map (pullback.fst T.X.hom g).op)
                (splitTorusMonomial S χ))
                = Scheme.Γ.map (u ≫ pullback.fst T.X.hom g).op
                    (splitTorusMonomial S χ) := hstep1
            _ = Scheme.Γ.map (g ≫ (η[T.X]).left).op (splitTorusMonomial S χ) := by
                  rw [hu_fst]
            _ = Scheme.Γ.map g.op (Scheme.Γ.map (η[T.X]).left.op
                  (splitTorusMonomial S χ)) := h2
            _ = Scheme.Γ.map g.op 1 := by rw [h3]
            _ = 1 := map_one _
        change (Scheme.Γ.map u.op) ((Scheme.Γ.map (pullback.fst T.X.hom g).op)
          (splitTorusMonomial S χ)) = 1
        exact hmono_eval
    intro x
    have hx := congrArg (fun f => f (e x)) hcomp
    have hx' : u.appTop.hom (e.symm (e x)) =
        MonoidAlgebra.augmentation A Λ (e x) := hx
    rw [e.symm_apply_apply] at hx'
    exact hx'
  letI : Algebra R B := f.appTop.hom.toAlgebra
  have hFin : f.appTop.hom.Finite :=
    IsFinite.finite_app f ⊤ (isAffineOpen_top V)
  have hEss : Algebra.EssFiniteType R B := by
    rw [← RingHom.essFiniteType_algebraMap]
    change f.appTop.hom.EssFiniteType
    exact hFin.finiteType.essFiniteType
  have hUnram : Algebra.FormallyUnramified R B := by
    rw [← RingHom.formallyUnramified_algebraMap]
    change f.appTop.hom.FormallyUnramified
    exact HasRingHomProperty.appTop (P := @FormallyUnramified) f
      (inferInstance : FormallyUnramified f)
  have hR : ∀ x : R, IsIdempotentElem x → u.appTop.hom x = 1 → x = 1 := by
    intro x hx hx1
    have hxS_idem : IsIdempotentElem (e x) := hx.map e.toRingHom
    have hxS_aug : MonoidAlgebra.augmentation A Λ (e x) = 1 := by
      rw [← h_eps x]
      exact hx1
    have hxS : e x = 1 :=
      eq_one_of_idempotent_of_augmentation (r := r) (e x) hxS_idem hxS_aug
    apply e.injective
    rw [hxS, map_one]
  let sAlg : B →ₐ[R] R :=
    { toRingHom := s.appTop.hom
      commutes' := by
        intro r
        change s.appTop.hom (f.appTop.hom r) = r
        have htop := congrArg Scheme.Hom.appTop hs
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at htop
        have h2 := congrArg (fun φ : Γ(V, ⊤) ⟶ Γ(V, ⊤) =>
          CommRingCat.Hom.hom φ r) htop
        rw [CommRingCat.hom_comp, CommRingCat.hom_id] at h2
        simpa [RingHom.comp_apply] using h2 }
  let s'Alg : B →ₐ[R] R :=
    { toRingHom := s'.appTop.hom
      commutes' := by
        intro r
        change s'.appTop.hom (f.appTop.hom r) = r
        have htop := congrArg Scheme.Hom.appTop hs'
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at htop
        have h2 := congrArg (fun φ : Γ(V, ⊤) ⟶ Γ(V, ⊤) =>
          CommRingCat.Hom.hom φ r) htop
        rw [CommRingCat.hom_comp, CommRingCat.hom_id] at h2
        simpa [RingHom.comp_apply] using h2 }
  have hpoint : ∀ b : B, u.appTop.hom (sAlg b) = u.appTop.hom (s'Alg b) := by
    intro b
    change u.appTop.hom (s.appTop.hom b) = u.appTop.hom (s'.appTop.hom b)
    have htop := congrArg Scheme.Hom.appTop h
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at htop
    have h2 := congrArg (fun φ : Γ(I, ⊤) ⟶ Γ(U, ⊤) =>
      CommRingCat.Hom.hom φ b) htop
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at h2
    simpa [RingHom.comp_apply] using h2
  have hsAlg : sAlg = s'Alg :=
    HodgeAtoms.sections_eq_of_unramified (R := R) (B := B) (A := A)
      u.appTop.hom hR sAlg s'Alg hpoint
  have htop : s.appTop = s'.appTop := by
    apply CommRingCat.hom_ext
    exact congrArg (fun φ : B →ₐ[R] R => φ.toRingHom) hsAlg
  exact ext_of_isAffine htop

end HodgeAtoms.EquivariantFixedComponentData
