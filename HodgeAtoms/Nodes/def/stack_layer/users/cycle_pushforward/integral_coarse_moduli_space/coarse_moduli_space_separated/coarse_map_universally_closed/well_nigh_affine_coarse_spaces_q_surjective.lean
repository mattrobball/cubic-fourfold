module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_atlas_injective
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.ULift
import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

/-! # The comparison morphism `q` of a well-nigh affine coarse space is surjective

Under the hypotheses of `well_nigh_affine_coarse_among_spaces_unique` (before the conclusion),
the integral morphism `q : V ⟶ U` with `v ≫ w` related to `q` by a modification is surjective.
The route: initiality of `w` among affine targets makes precomposition with `w` a bijection from
morphisms `U ⟶ 𝔸¹` to strong transformations `W ⟶ h_{𝔸¹}`; precomposition with the atlas `v`
is injective on such transformations (well_nigh_affine_coarse_spaces_atlas_injective), so
precomposition with `q` is injective on global sections of `U`; for an integral morphism from
an affine scheme this forces dominant, hence (the image being closed) surjective.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The integral comparison morphism `q : V ⟶ U` of a well-nigh affine coarse space is
surjective. -/
@[blueprint "well_nigh_affine_coarse_spaces_q_surjective"]
theorem wellNighAffine_coarse_spaces_q_surjective (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun X T (g : X ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ X) (p : Z ⟶ T),
          e.hom ≫ g = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h)) :
    Surjective q := by
  classical
  letI := hV
  letI := hU
  have hInt : (q.appTop.hom).IsIntegral := hq.isIntegral_app ⊤ (AlgebraicGeometry.isAffineOpen_top U)
  have hφinj : Function.Injective q.appTop.hom := by
    let i : ULift.{u} ℤ →+* ↥(Γ(U, ⊤)) :=
      (Int.castRingHom ↥(Γ(U, ⊤))).comp ULift.ringEquiv.toRingHom
    let ALp : CommRingCat.{u} := CommRingCat.of (Polynomial (ULift.{u} ℤ))
    let AA : Scheme.{u} := Spec ALp
    have hAA : IsAffine AA := isAffine_Spec ALp
    have hφcomp : ∀ c : ↥(Γ(U, ⊤)),
        (q.appTop.hom).comp (Polynomial.eval₂RingHom i c) =
          Polynomial.eval₂RingHom ((q.appTop.hom).comp i) ((q.appTop.hom) c) := by
      intro c
      apply Polynomial.ringHom_ext
      · intro r
        simp [RingHom.coe_comp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · simp [RingHom.coe_comp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hψcomp : ∀ c : ↥(Γ(U, ⊤)),
        CommRingCat.ofHom (Polynomial.eval₂RingHom i c) ≫ q.appTop =
          CommRingCat.ofHom (Polynomial.eval₂RingHom
            ((q.appTop.hom).comp i) ((q.appTop.hom) c)) := by
      intro c
      apply CommRingCat.hom_ext
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      exact hφcomp c
    let f := fun c =>
      U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i c))
    have hfac : ∀ c : ↥(Γ(U, ⊤)),
        q ≫ f c = V.isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
            ((q.appTop.hom).comp i) ((q.appTop.hom) c))) := by
      intro c
      have h1 : q ≫ U.isoSpec.hom = V.isoSpec.hom ≫ Spec.map q.appTop :=
        (Scheme.isoSpec_hom_naturality q).symm
      calc q ≫ f c
          = q ≫ U.isoSpec.hom ≫
              Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i c)) := rfl
        _ = (q ≫ U.isoSpec.hom) ≫
              Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i c)) := by rw [Category.assoc]
        _ = (V.isoSpec.hom ≫ Spec.map q.appTop) ≫
              Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i c)) := by rw [h1]
        _ = V.isoSpec.hom ≫
              (Spec.map q.appTop ≫
                Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i c))) := by
            rw [Category.assoc]
        _ = V.isoSpec.hom ≫
              Spec.map ((CommRingCat.ofHom (Polynomial.eval₂RingHom i c)) ≫ q.appTop) := by
            rw [← Spec.map_comp]
        _ = V.isoSpec.hom ≫
              Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
                ((q.appTop.hom).comp i) ((q.appTop.hom) c))) := by
            rw [hψcomp c]
    intro a b hab
    have hqf_ab : q ≫ f a = q ≫ f b := by
      rw [hfac a, hfac b, hab]
    let F := fun c =>
      w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (f c)))
    have hmod' := (HodgeAtoms.Stack.modification_pointwise_iff).mp hmod
    have hkey : ∀ (T : Scheme.{u})
        (x : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op T⟩) (c : ↥(Γ(U, ⊤))),
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj AA) (Opposite.op T)
          (((v.vcomp (F c)).app ⟨Opposite.op T⟩).toFunctor.obj x)
        = Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T) x ≫ q ≫ f c := by
      intro T x c
      have hx : Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
          (((v.vcomp w).app ⟨Opposite.op T⟩).toFunctor.obj x)
        = Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T) x ≫ q := by
        rw [hmod' T x]
        rfl
      have h2 : ∀ z : (schemeStack U).toSchPseudofunctor.obj ⟨Opposite.op T⟩,
          Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj AA) (Opposite.op T)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (f c))).app ⟨Opposite.op T⟩).toFunctor.obj z)
          = Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T) z ≫ f c := fun z => rfl
      have h1 : ((v.vcomp (F c)).app ⟨Opposite.op T⟩).toFunctor.obj x
          = ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (f c))).app ⟨Opposite.op T⟩).toFunctor.obj
              (((v.vcomp w).app ⟨Opposite.op T⟩).toFunctor.obj x) := rfl
      rw [h1, h2 _, hx, Category.assoc]
    have hfg : ∀ (T : Scheme.{u})
        (x : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op T⟩),
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj AA) (Opposite.op T)
          (((v.vcomp (F a)).app ⟨Opposite.op T⟩).toFunctor.obj x) =
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj AA) (Opposite.op T)
          (((v.vcomp (F b)).app ⟨Opposite.op T⟩).toFunctor.obj x) := by
      intro T x
      rw [hkey T x a, hkey T x b, hqf_ab]
    have hY : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj AA) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    obtain ⟨_, m_ba⟩ :=
      wellNighAffine_coarse_spaces_atlas_injective W V v hv (Y := yoneda.obj AA) hY
        (f := F a) (g := F b) hfg
    have ha_mod : Nonempty (Pseudofunctor.StrongTrans.Modification (F a) (F a)) :=
      ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
    have hb_mod : Nonempty (Pseudofunctor.StrongTrans.Modification (F b) (F a)) := m_ba
    obtain ⟨d, -, huniq⟩ := haff AA hAA (F a)
    have hfd : f a = d := huniq (f a) ha_mod
    have hfd' : f b = d := huniq (f b) hb_mod
    have hfab : f a = f b := hfd.trans hfd'.symm
    have hSpecm : Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i a))
        = Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i b)) :=
      (cancel_epi U.isoSpec.hom).mp hfab
    have hof : CommRingCat.ofHom (Polynomial.eval₂RingHom i a)
        = CommRingCat.ofHom (Polynomial.eval₂RingHom i b) := Spec.map_inj.mp hSpecm
    have hψ : Polynomial.eval₂RingHom i a = Polynomial.eval₂RingHom i b :=
      congrArg CommRingCat.Hom.hom hof
    have hX := congrArg
      (fun (g : Polynomial (ULift.{u} ℤ) →+* ↥(Γ(U, ⊤))) => g Polynomial.X) hψ
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hX
    exact hX
  have hSpec : Surjective (Spec.map q.appTop) :=
    ⟨RingHom.IsIntegral.comap_surjective hInt hφinj⟩
  have hqfac : q = V.isoSpec.hom ≫ Spec.map q.appTop ≫ U.isoSpec.inv := by
    have h := Scheme.isoSpec_hom_naturality q
    calc q = (q ≫ U.isoSpec.hom) ≫ U.isoSpec.inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (V.isoSpec.hom ≫ Spec.map q.appTop) ≫ U.isoSpec.inv := by rw [h]
  rw [hqfac]
  haveI := hSpec
  infer_instance

end HodgeAtoms.Stack
