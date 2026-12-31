module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme

import StacksFrontier.AlgebraicGeometry.Spaces.AffineSpaceSiteObject
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineDirectImageFree
import Mathlib.Algebra.MvPolynomial.Equiv

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A natural isomorphism between two functors to an over category, both strictly over a
fibred projection to the big fppf site over `Spec K`, has identity underlying component at
an object lying over an affine scheme: the component is the canonical `eqToHom` between
the two (equal) bases. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data_fibre_extraction_snd_sigma_natiso_left_affine"]
theorem natIsoOverLeftEqToHomAffine
    (K : Type u) [Field K]
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    {𝒟 : Type*} [Category 𝒟]
    (p : 𝒟 ⥤ Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (hp : p.IsFibered)
    {S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS}
    {F G : 𝒟 ⥤ Over S}
    (hF : F ⋙ Over.forget S = p) (hG : G ⋙ Over.forget S = p)
    (α : F ≅ G) (x : 𝒟)
    (hxaff : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x))) :
    (α.hom.app x).left = eqToHom ((Functor.congr_obj hF x).trans (Functor.congr_obj hG x).symm) := by
  haveI : p.IsFibered := hp
  haveI : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x)) := hxaff
  -- The automorphism `β` of `p` obtained by whiskering `α` along `Over.forget S`
  -- and conjugating by the strict commutations `hF`, `hG`.
  let β : p ⟶ p := eqToHom hF.symm ≫ Functor.whiskerRight α.hom (Over.forget S) ≫ eqToHom hG
  have hβapp : ∀ y : 𝒟, β.app y =
      eqToHom (Functor.congr_obj hF.symm y) ≫ (α.hom.app y).left ≫
        eqToHom (Functor.congr_obj hG y) := by
    intro y
    simp [β]
  -- The affine line over `p.obj x` in the big fppf category, and its projection.
  let Aobj := Stacks.AlgebraicGeometry.BigFppfOver.affineSpace B (Spec (CommRingCat.of K)) hS 1 (p.obj x)
  let πC := Stacks.AlgebraicGeometry.BigFppfOver.affineSpaceProj B (Spec (CommRingCat.of K)) hS 1 (p.obj x)
  -- A cartesian lift of `x` along the projection `πC`.
  let b := Functor.IsPreFibered.pullbackObj (show p.obj x = p.obj x from rfl) πC
  let φ := Functor.IsPreFibered.pullbackMap (show p.obj x = p.obj x from rfl) πC
  have hpb : p.obj b = Aobj :=
    Functor.IsPreFibered.pullbackObj_proj (show p.obj x = p.obj x from rfl) πC
  -- `β` at `b`, transported to an endomorphism of `Aobj`.
  let βA : Aobj ⟶ Aobj := eqToHom hpb.symm ≫ β.app b ≫ eqToHom hpb
  have hφmap : p.map φ = eqToHom hpb ≫ πC := by
    have h := IsHomLift.fac' (p := p) πC φ
    have hd : IsHomLift.domain_eq (p := p) πC φ = hpb := Subsingleton.elim _ _
    have hc : IsHomLift.codomain_eq (p := p) πC φ = rfl := Subsingleton.elim _ _
    rw [hd, hc] at h
    simpa using h
  have hβAπ : βA ≫ πC = πC ≫ β.app x := by
    have hnat := β.naturality φ
    show (eqToHom hpb.symm ≫ β.app b ≫ eqToHom hpb) ≫ πC = πC ≫ β.app x
    simp only [Category.assoc]
    rw [←hφmap, ←hnat, hφmap]
    simp [←Category.assoc, eqToHom_trans]
  -- The scaling maps `X ↦ aX` on the affine line over `Y = T.obj (p.obj x)`, as scheme
  -- morphisms and as morphisms of the big fppf category.
  let πsch : 𝔸(ULift.{u} (Fin 1);
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x)) ⟶
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x) :=
    (𝔸(ULift.{u} (Fin 1);
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x)) ↘
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x))
  let sSch : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x), ⊤) →
      (𝔸(ULift.{u} (Fin 1);
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x)) ⟶
        𝔸(ULift.{u} (Fin 1);
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x))) :=
    fun a => AffineSpace.homOfVector (n := ULift.{u} (Fin 1)) πsch (fun _ => πsch.appTop a *
      AffineSpace.coord ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x))
        (⟨0⟩ : ULift.{u} (Fin 1)))
  have hsSchπ : ∀ a, sSch a ≫ πsch = πsch := by
    intro a
    show AffineSpace.homOfVector πsch _ ≫ πsch = πsch
    exact AffineSpace.homOfVector_over πsch _
  let pstruct : 𝔸(ULift.{u} (Fin 1);
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x)) ⟶
      Spec (CommRingCat.of K) :=
    πsch ≫ B.inclusion.map (p.obj x).hom
  have htri : πsch ≫ B.inclusion.map (p.obj x).hom = B.inclusion.map Aobj.hom := by
    have hw := congrArg B.inclusion.map πC.w
    rw [Functor.map_comp] at hw
    rw [←hw]
    congr 1
  have hw : ∀ a, sSch a ≫ pstruct = B.inclusion.map Aobj.hom := by
    intro a
    show sSch a ≫ (πsch ≫ B.inclusion.map (p.obj x).hom) = B.inclusion.map Aobj.hom
    rw [←Category.assoc, hsSchπ a]
    exact htri
  let sC : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x), ⊤) →
      (Aobj ⟶ Aobj) :=
    fun a => Stacks.AlgebraicGeometry.BigFppfOver.homMk B (Spec (CommRingCat.of K)) hS
      (B.contains_affineSpace (p.obj x).left.property 1) pstruct (sSch a) (hw a)
  have hsCmap : ∀ a, (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map (sC a) =
      sSch a :=
    fun a => Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_homMk (T := Aobj) B _ hS _ pstruct (sSch a) (hw a)
  have hsCπ : ∀ a, sC a ≫ πC = πC := by
    intro a
    apply Stacks.AlgebraicGeometry.BigFppfOver.map_toScheme_injective
    show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map (sC a ≫ πC) =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map πC
    rw [Functor.map_comp, hsCmap a,
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_affineSpaceProj B (Spec (CommRingCat.of K)) hS 1 (p.obj x)]
    exact hsSchπ a
  -- The scaling morphism lifts to an endomorphism of `b`: factor `φ` through the
  -- cartesian lift `μ` of `b` along the scaling morphism, using that `μ ≫ φ` is
  -- cartesian over the projection (the scaling is over the projection).
  have hψ : ∀ a, ∃ ψ : b ⟶ b, p.IsHomLift (sC a) ψ := by
    intro a
    let cObj := Functor.IsPreFibered.pullbackObj hpb (sC a)
    let μ := Functor.IsPreFibered.pullbackMap hpb (sC a)
    have hcompcart : p.IsCartesian (sC a ≫ πC) (μ ≫ φ) := inferInstance
    rw [hsCπ a] at hcompcart
    haveI : p.IsCartesian πC (μ ≫ φ) := hcompcart
    refine ⟨Functor.IsCartesian.map p πC (μ ≫ φ) φ ≫ μ, ?_⟩
    have h1 : p.IsHomLift (𝟙 Aobj) (Functor.IsCartesian.map p πC (μ ≫ φ) φ) :=
      inferInstance
    have h2 : p.IsHomLift (sC a) μ := inferInstance
    have h3 := IsHomLift.comp (p := p) (𝟙 Aobj) (sC a)
      (Functor.IsCartesian.map p πC (μ ≫ φ) φ) μ
    simpa using h3
  -- Hence `βA` commutes with every scaling morphism in the site category.
  have hcommC : ∀ (a : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x), ⊤))
      (ψ : b ⟶ b), p.IsHomLift (sC a) ψ → sC a ≫ βA = βA ≫ sC a := by
    intro a ψ hψlift
    haveI : p.IsHomLift (sC a) ψ := hψlift
    have hψmap : p.map ψ = eqToHom hpb ≫ sC a ≫ eqToHom hpb.symm := by
      have h := IsHomLift.fac' (p := p) (sC a) ψ
      have hd : IsHomLift.domain_eq (p := p) (sC a) ψ = hpb := Subsingleton.elim _ _
      have hc : IsHomLift.codomain_eq (p := p) (sC a) ψ = hpb := Subsingleton.elim _ _
      rw [hd, hc] at h
      exact h
    have hnat := β.naturality ψ
    have key := congrArg (fun t => eqToHom hpb.symm ≫ t ≫ eqToHom hpb) hnat
    rw [hψmap] at key
    simp only [Category.assoc] at key
    show sC a ≫ (eqToHom hpb.symm ≫ β.app b ≫ eqToHom hpb) =
      (eqToHom hpb.symm ≫ β.app b ≫ eqToHom hpb) ≫ sC a
    simp only [Category.assoc]
    simpa [←Category.assoc, eqToHom_trans] using key
  -- Transfer to schemes: `β` at the affine line commutes with scaling and lies over
  -- `β` at `x`.
  let Y := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj x)
  haveI : IsAffine Y := hxaff
  let βAsch : (𝔸(ULift.{u} (Fin 1); Y) ⟶ 𝔸(ULift.{u} (Fin 1); Y)) :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map βA
  let βxsch : (Y ⟶ Y) := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map (β.app x)
  have hcommSch : ∀ a, sSch a ≫ βAsch = βAsch ≫ sSch a := by
    intro a
    obtain ⟨ψ, hψ⟩ := hψ a
    have hc := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map
      (hcommC a ψ hψ)
    rw [Functor.map_comp, Functor.map_comp, hsCmap a] at hc
    exact hc
  have hβπSch : βAsch ≫ πsch = πsch ≫ βxsch := by
    have hc := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map hβAπ
    rw [Functor.map_comp, Functor.map_comp,
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_affineSpaceProj B _ hS 1 (p.obj x)] at hc
    exact hc
  -- The induced ring endomorphisms.
  let E : MvPolynomial (ULift.{u} (Fin 1)) Γ(Y, ⊤) ≃+* Γ(𝔸(ULift.{u} (Fin 1); Y), ⊤) :=
    Stacks.AlgebraicGeometry.Space.affineSpaceGlobalSectionsRingEquiv _ Y
  let ΘΓ : Γ(𝔸(ULift.{u} (Fin 1); Y), ⊤) →+* Γ(𝔸(ULift.{u} (Fin 1); Y), ⊤) :=
    βAsch.appTop.hom
  let φ : Γ(Y, ⊤) →+* Γ(Y, ⊤) := βxsch.appTop.hom
  let Θ : MvPolynomial (ULift.{u} (Fin 1)) Γ(Y, ⊤) →+*
      MvPolynomial (ULift.{u} (Fin 1)) Γ(Y, ⊤) :=
    E.symm.toRingHom.comp (ΘΓ.comp E.toRingHom)
  let SΓ : Γ(Y, ⊤) → (Γ(𝔸(ULift.{u} (Fin 1); Y), ⊤) →+* Γ(𝔸(ULift.{u} (Fin 1); Y), ⊤)) :=
    fun a => (sSch a).appTop.hom
  let SMv : Γ(Y, ⊤) → (MvPolynomial (ULift.{u} (Fin 1)) Γ(Y, ⊤) →+*
      MvPolynomial (ULift.{u} (Fin 1)) Γ(Y, ⊤)) :=
    fun a => E.symm.toRingHom.comp ((SΓ a).comp E.toRingHom)
  have hE_C : ∀ c : Γ(Y, ⊤), E (MvPolynomial.C c) = πsch.appTop.hom c := by
    intro c
    exact Stacks.AlgebraicGeometry.Space.affineSpaceGlobalSectionsRingEquiv_C _ Y c
  have hE_X : ∀ i : ULift.{u} (Fin 1), E (MvPolynomial.X i) = AffineSpace.coord Y i := by
    intro i
    show Stacks.AlgebraicGeometry.Space.affineSpaceGlobalSectionsRingEquiv _ Y (MvPolynomial.X i) = _
    simp [Stacks.AlgebraicGeometry.Space.affineSpaceGlobalSectionsRingEquiv]
  have happTop_comp : ∀ {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (z : Γ(C, ⊤)),
      (f ≫ g).appTop.hom z = f.appTop.hom (g.appTop.hom z) := by
    intro A B C f g z
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  have hΓβπ : ∀ c : Γ(Y, ⊤), ΘΓ (πsch.appTop.hom c) = πsch.appTop.hom (φ c) := by
    intro c
    have h := congrArg Scheme.Hom.appTop hβπSch
    have h2 := congrArg (fun t => t.hom c) h
    show βAsch.appTop.hom (πsch.appTop.hom c) = πsch.appTop.hom (βxsch.appTop.hom c)
    rw [happTop_comp βAsch πsch c, happTop_comp πsch βxsch c] at h2
    exact h2
  have hΓcomm : ∀ (a : Γ(Y, ⊤)) (t : Γ(𝔸(ULift.{u} (Fin 1); Y), ⊤)),
      SΓ a (ΘΓ t) = ΘΓ (SΓ a t) := by
    intro a t
    have h := congrArg Scheme.Hom.appTop (hcommSch a)
    have h2 := congrArg (fun s => s.hom t) h
    show (sSch a).appTop.hom (βAsch.appTop.hom t) = βAsch.appTop.hom ((sSch a).appTop.hom t)
    rw [happTop_comp (sSch a) βAsch t, happTop_comp βAsch (sSch a) t] at h2
    exact h2
  have hΘC : ∀ c : Γ(Y, ⊤), Θ (MvPolynomial.C c) = MvPolynomial.C (φ c) := by
    intro c
    apply E.injective
    show E (Θ (MvPolynomial.C c)) = E (MvPolynomial.C (φ c))
    have h1 : E (Θ (MvPolynomial.C c)) = ΘΓ (πsch.appTop.hom c) := by
      show E ((E.symm.toRingHom.comp (ΘΓ.comp E.toRingHom)) (MvPolynomial.C c)) = _
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply, hE_C]
    rw [h1, hΓβπ c, hE_C]
  have hΘSMv : ∀ (a : Γ(Y, ⊤)) (p : MvPolynomial (ULift.{u} (Fin 1)) Γ(Y, ⊤)),
      Θ (SMv a p) = SMv a (Θ p) := by
    intro a p
    apply E.injective
    show E (Θ (SMv a p)) = E (SMv a (Θ p))
    show E ((E.symm.toRingHom.comp (ΘΓ.comp E.toRingHom))
        ((E.symm.toRingHom.comp ((SΓ a).comp E.toRingHom)) p)) =
      E ((E.symm.toRingHom.comp ((SΓ a).comp E.toRingHom))
        ((E.symm.toRingHom.comp (ΘΓ.comp E.toRingHom)) p))
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
    exact (hΓcomm a (E p)).symm
  have hSC : ∀ (a c : Γ(Y, ⊤)), SMv a (MvPolynomial.C c) = MvPolynomial.C c := by
    intro a c
    apply E.injective
    show E (SMv a (MvPolynomial.C c)) = E (MvPolynomial.C c)
    show E ((E.symm.toRingHom.comp (((sSch a).appTop.hom).comp E.toRingHom))
      (MvPolynomial.C c)) = _
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, hE_C]
    have h := congrArg Scheme.Hom.appTop (hsSchπ a)
    have h2 := congrArg (fun t => t.hom c) h
    rw [happTop_comp (sSch a) πsch c] at h2
    exact h2
  have hsSch_def : ∀ a : Γ(Y, ⊤), sSch a =
      AffineSpace.homOfVector πsch (fun _ => πsch.appTop.hom a * AffineSpace.coord Y ⟨0⟩) :=
    fun a => rfl
  have hcoord : ∀ (f : 𝔸(ULift.{u} (Fin 1); Y) ⟶ Y)
      (v : ULift.{u} (Fin 1) → Γ(𝔸(ULift.{u} (Fin 1); Y), ⊤)) (i : ULift.{u} (Fin 1)),
      (AffineSpace.homOfVector f v).appTop.hom (AffineSpace.coord Y i) = v i :=
    fun f v i => AffineSpace.homOfVector_appTop_coord f v i
  have hSX : ∀ (a : Γ(Y, ⊤)) (i : ULift.{u} (Fin 1)),
      SMv a (MvPolynomial.X i) = MvPolynomial.C a * MvPolynomial.X i := by
    intro a i
    apply E.injective
    show E (SMv a (MvPolynomial.X i)) = E (MvPolynomial.C a * MvPolynomial.X i)
    show E ((E.symm.toRingHom.comp (((sSch a).appTop.hom).comp E.toRingHom))
      (MvPolynomial.X i)) = _
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, map_mul, hE_C, hE_X]
    show (sSch a).appTop.hom (AffineSpace.coord Y i) =
      πsch.appTop.hom a * AffineSpace.coord Y i
    have hi : i = (⟨0⟩ : ULift.{u} (Fin 1)) := Unique.eq_default i
    rw [hi, hsSch_def a]
    exact hcoord πsch _ ⟨0⟩
  have hβAiso : IsIso βA := by
    have hβb : IsIso (β.app b) := by
      rw [hβapp b]
      haveI : IsIso ((Over.forget S).map (α.hom.app b)) := inferInstance
      infer_instance
    show IsIso (eqToHom hpb.symm ≫ β.app b ≫ eqToHom hpb)
    infer_instance
  have hΘΓsurj : Function.Surjective ΘΓ := by
    haveI : IsIso βAsch := by
      show IsIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map βA)
      infer_instance
    intro t
    refine ⟨(inv βAsch).appTop.hom t, ?_⟩
    show βAsch.appTop.hom ((inv βAsch).appTop.hom t) = t
    rw [←happTop_comp, IsIso.hom_inv_id]
    simp [Scheme.Hom.id_appTop]
  have hΘsurj : Function.Surjective Θ := by
    intro t
    obtain ⟨s, hs⟩ := hΘΓsurj (E t)
    refine ⟨E.symm s, ?_⟩
    show Θ (E.symm s) = t
    show (E.symm.toRingHom.comp (ΘΓ.comp E.toRingHom)) (E.symm s) = t
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
    rw [hs]
    simp
  -- Transport to one-variable polynomials.
  let U : MvPolynomial (ULift.{u} (Fin 1)) Γ(Y, ⊤) ≃ₐ[Γ(Y, ⊤)] Polynomial Γ(Y, ⊤) :=
    MvPolynomial.uniqueAlgEquiv Γ(Y, ⊤) (ULift.{u} (Fin 1))
  let ΘP : Polynomial Γ(Y, ⊤) →+* Polynomial Γ(Y, ⊤) :=
    U.toRingEquiv.toRingHom.comp (Θ.comp U.symm.toRingEquiv.toRingHom)
  have hU_C : ∀ c : Γ(Y, ⊤), U (MvPolynomial.C c) = Polynomial.C c := by
    intro c
    have h := U.commutes c
    simpa using h
  have hU_X : ∀ i : ULift.{u} (Fin 1), U (MvPolynomial.X i) = Polynomial.X := by
    intro i
    rw [MvPolynomial.uniqueAlgEquiv_apply]
    exact MvPolynomial.eval₂_X _ _ _
  have hUsymm_C : ∀ c : Γ(Y, ⊤), U.symm (Polynomial.C c) = MvPolynomial.C c := by
    intro c
    rw [AlgEquiv.symm_apply_eq]
    exact (hU_C c).symm
  have hUsymm_X : U.symm Polynomial.X = MvPolynomial.X ⟨0⟩ := by
    rw [AlgEquiv.symm_apply_eq]
    exact (hU_X ⟨0⟩).symm
  have hΘP_C : ∀ c : Γ(Y, ⊤), ΘP (Polynomial.C c) = Polynomial.C (φ c) := by
    intro c
    show U.toRingEquiv.toRingHom (Θ (U.symm.toRingEquiv.toRingHom (Polynomial.C c))) = _
    simp only [RingHom.comp_apply, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, hUsymm_C, hΘC]
    exact hU_C (φ c)
  have hΘP_surj : Function.Surjective ΘP := by
    intro p
    obtain ⟨q, hq⟩ := hΘsurj (U.symm p)
    refine ⟨U q, ?_⟩
    show ΘP (U q) = p
    show U.toRingEquiv.toRingHom (Θ (U.symm.toRingEquiv.toRingHom (U q))) = p
    simp only [RingHom.comp_apply, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgEquiv.symm_apply_apply, hq, AlgEquiv.apply_symm_apply]
  have hscale : ∀ a : Γ(Y, ⊤),
      (U.toRingEquiv.toRingHom.comp ((SMv a).comp U.symm.toRingEquiv.toRingHom)) =
        (Polynomial.aeval (Polynomial.C a * Polynomial.X)).toRingHom := by
    intro a
    apply Polynomial.ringHom_ext
    · intro c
      show U.toRingEquiv.toRingHom (SMv a (U.symm.toRingEquiv.toRingHom (Polynomial.C c))) =
        (Polynomial.aeval (Polynomial.C a * Polynomial.X)).toRingHom (Polynomial.C c)
      simp only [RingHom.comp_apply, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, hUsymm_C, hSC a c]
      simp [hU_C, Polynomial.aeval_C]
    · show U.toRingEquiv.toRingHom (SMv a (U.symm.toRingEquiv.toRingHom Polynomial.X)) =
        (Polynomial.aeval (Polynomial.C a * Polynomial.X)).toRingHom Polynomial.X
      simp only [RingHom.comp_apply, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, hUsymm_X, hSX a ⟨0⟩]
      simp [map_mul, hU_C, hU_X, Polynomial.aeval_X]
  have hSP : ∀ (a : Γ(Y, ⊤)) (p : Polynomial Γ(Y, ⊤)),
      ΘP ((Polynomial.aeval (Polynomial.C a * Polynomial.X)) p) =
        (Polynomial.aeval (Polynomial.C a * Polynomial.X)) (ΘP p) := by
    intro a p
    have h1 : ΘP ((Polynomial.aeval (Polynomial.C a * Polynomial.X)) p) =
        U.toRingEquiv.toRingHom (Θ (SMv a (U.symm.toRingEquiv.toRingHom p))) := by
      show ΘP (((Polynomial.aeval (Polynomial.C a * Polynomial.X))).toRingHom p) = _
      rw [←hscale a]
      show U.toRingEquiv.toRingHom (Θ (U.symm.toRingEquiv.toRingHom
        ((U.toRingEquiv.toRingHom.comp ((SMv a).comp U.symm.toRingEquiv.toRingHom)) p))) = _
      simp only [RingHom.comp_apply, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, AlgEquiv.symm_apply_apply]
    have h2 : (Polynomial.aeval (Polynomial.C a * Polynomial.X)) (ΘP p) =
        U.toRingEquiv.toRingHom (SMv a (Θ (U.symm.toRingEquiv.toRingHom p))) := by
      show ((Polynomial.aeval (Polynomial.C a * Polynomial.X)).toRingHom) (ΘP p) = _
      rw [←hscale a]
      show U.toRingEquiv.toRingHom (SMv a (U.symm.toRingEquiv.toRingHom
        (U.toRingEquiv.toRingHom (Θ (U.symm.toRingEquiv.toRingHom p))))) = _
      simp only [RingHom.comp_apply, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, AlgEquiv.symm_apply_apply]
    rw [h1, h2, hΘSMv]
  -- The coefficient argument: `φ` is the identity.
  have hφid : ∀ a : Γ(Y, ⊤), φ a = a := by
    intro a
    let fP : Polynomial Γ(Y, ⊤) := ΘP Polynomial.X
    have hrw : ∀ (n : ℕ) (c : Γ(Y, ⊤)),
        (Polynomial.C c * Polynomial.X^(n+1)) =
          (Polynomial.C c * Polynomial.X^n) * Polynomial.X := by
      intro n c
      rw [pow_succ]
      ring
    have hcoeff0S : ∀ (b : Γ(Y, ⊤)) (p : Polynomial Γ(Y, ⊤)),
        ((Polynomial.aeval (Polynomial.C b * Polynomial.X)) p).coeff 0 = p.coeff 0 := by
      intro b p
      induction p using Polynomial.induction_on with
      | C c => simp [Polynomial.aeval_C]
      | add p q ihp ihq => simp [ihp, ihq]
      | monomial n c ih =>
        have hz : ∀ q : Polynomial Γ(Y, ⊤),
            (q * (Polynomial.C b * Polynomial.X)).coeff 0 = 0 := by
          intro q
          have hqq : q * (Polynomial.C b * Polynomial.X) =
              Polynomial.X * (q * Polynomial.C b) := by ring
          rw [hqq]
          exact Polynomial.coeff_X_mul_zero _
        rw [hrw, map_mul, Polynomial.aeval_X, hz, Polynomial.coeff_mul_X_zero]
    have hcoeff1S : ∀ (b : Γ(Y, ⊤)) (p : Polynomial Γ(Y, ⊤)),
        ((Polynomial.aeval (Polynomial.C b * Polynomial.X)) p).coeff 1 = b * p.coeff 1 := by
      intro b p
      induction p using Polynomial.induction_on with
      | C c => simp [Polynomial.aeval_C]
      | add p q ihp ihq => simp [ihp, ihq, mul_add]
      | monomial n c ih =>
        rw [hrw, map_mul, Polynomial.aeval_X]
        have h1 : (Polynomial.aeval (Polynomial.C b * Polynomial.X)) (Polynomial.C c * Polynomial.X^n) *
            (Polynomial.C b * Polynomial.X) =
            Polynomial.C b * ((Polynomial.aeval (Polynomial.C b * Polynomial.X))
              (Polynomial.C c * Polynomial.X^n) * Polynomial.X) := by ring
        rw [h1]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
        rw [hcoeff0S, Polynomial.coeff_C_mul]
    have haeval0 : ∀ p : Polynomial Γ(Y, ⊤),
        (Polynomial.aeval (0 : Polynomial Γ(Y, ⊤))) p = Polynomial.C (p.coeff 0) := by
      intro p
      induction p using Polynomial.induction_on with
      | C c => simp [Polynomial.aeval_C]
      | add p q ihp ihq => simp [ihp, ihq]
      | monomial n c ih =>
        rw [hrw]
        simp [ih, Polynomial.coeff_mul_X_zero]
    have hf0 : fP.coeff 0 = 0 := by
      have h := hSP 0 Polynomial.X
      simp only [Polynomial.C_0, zero_mul, Polynomial.aeval_X, map_zero] at h
      rw [haeval0] at h
      have h2 := congrArg (fun q : Polynomial Γ(Y, ⊤) => q.coeff 0) h
      simpa using h2.symm
    obtain ⟨hfP, hfh⟩ := Polynomial.X_dvd_iff.mpr hf0
    have hprod : ∀ q : Polynomial Γ(Y, ⊤), (q * fP).coeff 1 = q.coeff 0 * fP.coeff 1 := by
      intro q
      rw [hfh]
      have h1 : q * (Polynomial.X * hfP) = Polynomial.X * (q * hfP) := by ring
      rw [h1]
      show (Polynomial.X * (q * hfP)).coeff 1 = q.coeff 0 * (Polynomial.X * hfP).coeff 1
      rw [show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
      simp [Polynomial.coeff_mul]
    have hprod0 : ∀ q : Polynomial Γ(Y, ⊤), (q * fP).coeff 0 = 0 := by
      intro q
      rw [hfh]
      have h1 : q * (Polynomial.X * hfP) = Polynomial.X * (q * hfP) := by ring
      rw [h1]
      exact Polynomial.coeff_X_mul_zero _
    have hcoeff0Θ : ∀ p : Polynomial Γ(Y, ⊤), (ΘP p).coeff 0 = φ (p.coeff 0) := by
      intro p
      induction p using Polynomial.induction_on with
      | C c => simp [hΘP_C]
      | add p q ihp ihq => simp [ihp, ihq]
      | monomial n c ih =>
        rw [hrw, map_mul]
        show ((ΘP (Polynomial.C c * Polynomial.X^n)) * fP).coeff 0 =
          φ (((Polynomial.C c * Polynomial.X^n) * Polynomial.X).coeff 0)
        rw [hprod0, Polynomial.coeff_mul_X_zero]
        simp
    have hcoeff1Θ : ∀ p : Polynomial Γ(Y, ⊤),
        (ΘP p).coeff 1 = φ (p.coeff 1) * fP.coeff 1 := by
      intro p
      induction p using Polynomial.induction_on with
      | C c => simp [hΘP_C]
      | add p q ihp ihq => simp [ihp, ihq, add_mul]
      | monomial n c ih =>
        rw [hrw, map_mul]
        show ((ΘP (Polynomial.C c * Polynomial.X^n)) * fP).coeff 1 =
          φ (((Polynomial.C c * Polynomial.X^n) * Polynomial.X).coeff 1) * fP.coeff 1
        rw [hprod, hcoeff0Θ]
        congr 1
        exact congrArg φ (Polynomial.coeff_mul_X _ 0).symm
    obtain ⟨q, hq⟩ := hΘP_surj Polynomial.X
    have hu : IsUnit (fP.coeff 1) := by
      have h1 : φ (q.coeff 1) * fP.coeff 1 = 1 := by
        have h3 := congrArg (fun r : Polynomial Γ(Y, ⊤) => r.coeff 1) hq
        rw [hcoeff1Θ q] at h3
        simpa using h3
      exact ⟨⟨fP.coeff 1, φ (q.coeff 1), by rw [mul_comm]; exact h1, h1⟩, rfl⟩
    have h2 : φ a * fP.coeff 1 = a * fP.coeff 1 := by
      have h := hSP a Polynomial.X
      have h3 := congrArg (fun r : Polynomial Γ(Y, ⊤) => r.coeff 1) h
      rw [Polynomial.aeval_X] at h3
      have h3' : (ΘP (Polynomial.C a * Polynomial.X)).coeff 1 =
          ((Polynomial.aeval (Polynomial.C a * Polynomial.X)) fP).coeff 1 := h3
      calc φ a * fP.coeff 1 = (ΘP (Polynomial.C a * Polynomial.X)).coeff 1 := by
            show φ a * (ΘP Polynomial.X).coeff 1 = (ΘP (Polynomial.C a * Polynomial.X)).coeff 1
            simp [map_mul, hΘP_C]
        _ = ((Polynomial.aeval (Polynomial.C a * Polynomial.X)) fP).coeff 1 := h3'
        _ = a * fP.coeff 1 := hcoeff1S a fP
    exact hu.mul_right_cancel h2
  -- Hence `β` at `x` is the identity, and the component formula gives the goal.
  have hβxsch : βxsch = 𝟙 Y := by
    apply AlgebraicGeometry.ext_of_isAffine
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    show φ c = (Scheme.Hom.appTop (𝟙 Y)).hom c
    simp [hφid c]
  have hβxC : β.app x = 𝟙 (p.obj x) := by
    apply Stacks.AlgebraicGeometry.BigFppfOver.map_toScheme_injective
    show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map (β.app x) =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map (𝟙 (p.obj x))
    rw [CategoryTheory.Functor.map_id]
    exact hβxsch
  have hβx := hβapp x
  rw [hβxC] at hβx
  have hgoal : (α.hom.app x).left =
      eqToHom (Functor.congr_obj hF x) ≫ eqToHom (Functor.congr_obj hG x).symm := by
    have h := congrArg (fun t => eqToHom (Functor.congr_obj hF x) ≫ t ≫
      eqToHom (Functor.congr_obj hG x).symm) hβx
    simpa [Category.assoc, eqToHom_trans] using h.symm
  rw [hgoal]
  exact eqToHom_trans (Functor.congr_obj hF x) (Functor.congr_obj hG x).symm

end HodgeAtoms.Stack.IntegralSubstack
