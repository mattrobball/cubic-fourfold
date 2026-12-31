module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_affine
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_q_surjective
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_atlas_injective

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The morphism `q : V ⟶ U` from an affine scheme `V` to the categorical moduli scheme
`U` of a well-nigh affine algebraic stack `W`, transported across the uniqueness of the initial
morphism `w : W ⟶ h_U` among morphisms into algebraic spaces, is integral and surjective, its map on sections of structure sheaves is injective over every open
of `U`, and `v` followed by `w` is related to the morphism into `h_U` induced by `q` by a modification
(Stacks Project, Lemma 106.13.4, Tag 0DUP: `U ⟶ ... ` is integral; Tag 106.13.6, Tag 0DUT:
the coarse moduli map is universally bijective, in particular surjective). -/
@[blueprint "well_nigh_affine_coarse_mod_map"]
theorem wellNighAffine_coarse_mod_map {S : Scheme.{u}}
    {W : StackOver S} (hW : IsAlgebraicStack W.X)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W.X)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.X),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : Scheme.{u})
    (w : StackInGroupoids.Hom W.X (schemeStack U))
    (hInit : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W.X (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∃ q : V ⟶ U, IsIntegralHom q ∧ Surjective q ∧
      (∀ O : U.Opens, Function.Injective (q.app O)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (v.vcomp w) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))) := by
  classical
  obtain ⟨U₀, w₀, q₀, hU₀, hq₀, hmod₀, hInit₀⟩ :=
    wellNighAffine_coarse_affine W.X hW V hV v hv
  letI := hV
  letI := hU₀
  obtain ⟨d₀, hd₀, -⟩ := hInit₀ (AlgSpace.ofScheme.obj U) w
  let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
  let d : U₀ ⟶ U := FF.preimage d₀
  have hd₀map : AlgSpace.ofScheme.map d = d₀ :=
    FF.map_preimage d₀
  have hd₀hom : d₀.hom = yoneda.map d := by
    rw [← hd₀map]
    simpa using AlgSpace.ofScheme_map_hom d
  let q : V ⟶ U := q₀ ≫ d
  have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))) := by
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    let y := (v.app ⟨Opposite.op T⟩).toFunctor.obj x
    have hpoint₀ := (HodgeAtoms.Stack.modification_pointwise_iff.mp hmod₀)
    have hpointd := (HodgeAtoms.Stack.modification_pointwise_iff.mp hd₀)
    have hpointd' :
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
            (((w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom d₀.hom)).app
              ⟨Opposite.op T⟩).toFunctor.obj y) =
          Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
            ((w.app ⟨Opposite.op T⟩).toFunctor.obj y) := hpointd T y
    have hval₀ :
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
            ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj y) =
          Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T) x ≫ q₀ := by
      calc
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
            ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj y) =
          Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
            (((v.vcomp w₀).app ⟨Opposite.op T⟩).toFunctor.obj x) := by rfl
        _ = Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q₀)).app
              ⟨Opposite.op T⟩).toFunctor.obj x) := hpoint₀ T x
        _ = Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T) x ≫ q₀ := by rfl
    have hsource :
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
            (((v.vcomp w).app ⟨Opposite.op T⟩).toFunctor.obj x) =
          Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
            ((w.app ⟨Opposite.op T⟩).toFunctor.obj y) := rfl
    have hmap :
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
            (((w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom d₀.hom)).app
              ⟨Opposite.op T⟩).toFunctor.obj y) =
          Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
            ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj y) ≫ d := by
      rw [hd₀hom]
      rfl
    rw [hsource, hpointd'.symm, hmap, hval₀]
    calc
      Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T) x ≫ q₀ ≫ d =
          Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T) x ≫ (q₀ ≫ d) := by
        rfl
      _ = Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T)
          (((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map q₀ ≫ yoneda.map d)).app ⟨Opposite.op T⟩).toFunctor.obj x) := by
        rfl
  obtain ⟨e₀, he₀, -⟩ := hInit (AlgSpace.ofScheme.obj U₀) w₀
  let e : U ⟶ U₀ := FF.preimage e₀
  have he₀map : AlgSpace.ofScheme.map e = e₀ := FF.map_preimage e₀
  have he₀hom : e₀.hom = yoneda.map e := by
    rw [← he₀map]
    simpa using AlgSpace.ofScheme_map_hom e
  have hpointd : ∀ (T : Scheme.{u})
      (x : W.X.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      pt (yoneda.obj U₀) ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ d =
        pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
    intro T x
    obtain ⟨m⟩ := hd₀
    have heq := hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U))
      ((m.app ⟨Opposite.op T⟩).toNatTrans.app x)
    have hpt :
        pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U))
            (((w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom d₀.hom)).app
              ⟨Opposite.op T⟩).toFunctor.obj x) =
          d₀.hom.app (Opposite.op T)
            (pt (yoneda.obj U₀) ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj x)) := by rfl
    rw [hpt] at heq
    have hdapp : d₀.hom.app (Opposite.op T)
        (pt (yoneda.obj U₀) ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
      pt (yoneda.obj U₀) ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ d := by
      rw [hd₀hom]
      rfl
    rw [hdapp] at heq
    exact heq
  have hpointE : ∀ (T : Scheme.{u})
      (x : W.X.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ e =
        pt (yoneda.obj U₀) ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
    intro T x
    obtain ⟨m⟩ := he₀
    have heq := hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U₀))
      ((m.app ⟨Opposite.op T⟩).toNatTrans.app x)
    have hpt :
        pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U₀))
            (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom e₀.hom)).app
              ⟨Opposite.op T⟩).toFunctor.obj x) =
          e₀.hom.app (Opposite.op T)
            (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) := by rfl
    rw [hpt] at heq
    have heapp : e₀.hom.app (Opposite.op T)
        (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
      pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ e := by
      rw [he₀hom]
      rfl
    rw [heapp] at heq
    exact heq
  have mapPointwise : ∀ {A B : Scheme.{u}} (f : A ⟶ B)
      (z : StackInGroupoids.Hom W.X (schemeStack A)) (T : Scheme.{u})
      (x : W.X.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      pt (yoneda.obj B) (((z.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f))).app
        ⟨Opposite.op T⟩).toFunctor.obj x) =
        pt (yoneda.obj A) ((z.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ f := by
    intro A B f z T x
    rfl
  have hcomp₀ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (d ≫ e)).hom)) w₀) := by
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    change pt (yoneda.obj U₀)
        (((w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (d ≫ e)).hom)).app
          ⟨Opposite.op T⟩).toFunctor.obj x) =
      pt (yoneda.obj U₀) ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj x)
    calc
      _ = pt (yoneda.obj U₀) ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ (d ≫ e) := by
        change pt (yoneda.obj U₀)
            (((w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (d ≫ e)))).app ⟨Opposite.op T⟩).toFunctor.obj x) = _
        exact mapPointwise (d ≫ e) w₀ T x
      _ = pt (yoneda.obj U₀) ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
        rw [← Category.assoc, hpointd T x, hpointE T x]
  have hid₀ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (𝟙 U₀)).hom)) w₀) := by
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    change pt (yoneda.obj U₀)
        (((w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (𝟙 U₀)))).app
          ⟨Opposite.op T⟩).toFunctor.obj x) =
      pt (yoneda.obj U₀) ((w₀.app ⟨Opposite.op T⟩).toFunctor.obj x)
    simpa only [Category.comp_id] using
      mapPointwise (𝟙 U₀) w₀ T x
  have hcomp : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (e ≫ d)).hom)) w) := by
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    change pt (yoneda.obj U)
        (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (e ≫ d)).hom)).app
          ⟨Opposite.op T⟩).toFunctor.obj x) =
      pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)
    calc
      _ = pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ (e ≫ d) := by
        change pt (yoneda.obj U)
            (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (e ≫ d)))).app ⟨Opposite.op T⟩).toFunctor.obj x) = _
        exact mapPointwise (e ≫ d) w T x
      _ = pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
        rw [← Category.assoc, hpointE T x, hpointd T x]
  have hid : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (𝟙 U)).hom)) w) := by
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    change pt (yoneda.obj U)
        (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (𝟙 U)))).app
          ⟨Opposite.op T⟩).toFunctor.obj x) =
      pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)
    simpa only [Category.comp_id] using
      mapPointwise (𝟙 U) w T x
  obtain ⟨_, _, huniq₀⟩ := hInit₀ (AlgSpace.ofScheme.obj U₀) w₀
  have hdeAlg : AlgSpace.ofScheme.map (d ≫ e) = 𝟙 (AlgSpace.ofScheme.obj U₀) :=
    (huniq₀ (AlgSpace.ofScheme.map (d ≫ e)) hcomp₀).trans
      (huniq₀ (𝟙 (AlgSpace.ofScheme.obj U₀)) hid₀).symm
  obtain ⟨_, _, huniq⟩ := hInit (AlgSpace.ofScheme.obj U) w
  have hedAlg : AlgSpace.ofScheme.map (e ≫ d) = 𝟙 (AlgSpace.ofScheme.obj U) :=
    (huniq (AlgSpace.ofScheme.map (e ≫ d)) hcomp).trans
      (huniq (𝟙 (AlgSpace.ofScheme.obj U)) hid).symm
  have hde : d ≫ e = 𝟙 U₀ := by
    apply FF.map_injective
    simpa using hdeAlg
  have hed : e ≫ d = 𝟙 U := by
    apply FF.map_injective
    simpa using hedAlg
  have hIso : IsIso d := by
    exact ⟨⟨e, hde, hed⟩⟩
  have hqint : IsIntegralHom q := by
    change IsIntegralHom (q₀ ≫ d)
    letI : IsIntegralHom q₀ := hq₀
    letI : IsIso d := hIso
    infer_instance
  have hv' : IsRepresentableWith
      (fun X T (g : X ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ X) (p : Z ⟶ T),
          e.hom ≫ g = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v :=
    ⟨(schemeStack V).isGroupoid, W.X.isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, h⟩ := hv T t
      exact ⟨R, Z, e, p, h⟩⟩
  have haff₀ : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W.X (schemeStack A)),
      ∃! f : U₀ ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f))) h) := by
    intro A _hA h
    obtain ⟨f₀, hf₀, huniqA⟩ := hInit₀ (AlgSpace.ofScheme.obj A) h
    let f : U₀ ⟶ A := FF.preimage f₀
    have hmapf : AlgSpace.ofScheme.map f = f₀ := FF.map_preimage f₀
    have hf₀hom : f₀.hom = yoneda.map f := by
      rw [← hmapf]
      simpa using AlgSpace.ofScheme_map_hom f
    refine ⟨f, ?_, ?_⟩
    · change Nonempty (Pseudofunctor.StrongTrans.Modification
        (w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f))) h)
      rw [← hf₀hom]
      exact hf₀
    · intro g hg
      have hg' : Nonempty (Pseudofunctor.StrongTrans.Modification
          (w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map g).hom)) h) := by
        rw [AlgSpace.ofScheme_map_hom]
        exact hg
      have hEq := huniqA (AlgSpace.ofScheme.map g) hg'
      apply FF.map_injective
      exact hEq.trans hmapf.symm
  have hq₀surj := wellNighAffine_coarse_spaces_q_surjective
    W.X hW V hV v hv' U₀ w₀ q₀ hU₀ hq₀ hmod₀ haff₀
  have hqsurj : Surjective q := by
    change Surjective (q₀ ≫ d)
    letI : Surjective q₀ := hq₀surj
    letI : IsIso d := hIso
    infer_instance
  have hq₀topinj : Function.Injective q₀.appTop.hom := by
    let i : ULift.{u} ℤ →+* ↥(Γ(U₀, ⊤)) :=
      (Int.castRingHom ↥(Γ(U₀, ⊤))).comp ULift.ringEquiv.toRingHom
    let ALp : CommRingCat.{u} := CommRingCat.of (Polynomial (ULift.{u} ℤ))
    let AA : Scheme.{u} := Spec ALp
    have hAA : IsAffine AA := isAffine_Spec ALp
    have hφcomp : ∀ c : ↥(Γ(U₀, ⊤)),
        (q₀.appTop.hom).comp (Polynomial.eval₂RingHom i c) =
          Polynomial.eval₂RingHom ((q₀.appTop.hom).comp i) ((q₀.appTop.hom) c) := by
      intro c
      apply Polynomial.ringHom_ext
      · intro r
        simp [RingHom.coe_comp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · simp [RingHom.coe_comp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hψcomp : ∀ c : ↥(Γ(U₀, ⊤)),
        CommRingCat.ofHom (Polynomial.eval₂RingHom i c) ≫ q₀.appTop =
          CommRingCat.ofHom (Polynomial.eval₂RingHom
            ((q₀.appTop.hom).comp i) ((q₀.appTop.hom) c)) := by
      intro c
      apply CommRingCat.hom_ext
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      exact hφcomp c
    let f := fun c =>
      U₀.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i c))
    have hfac : ∀ c : ↥(Γ(U₀, ⊤)),
        q₀ ≫ f c = V.isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
            ((q₀.appTop.hom).comp i) ((q₀.appTop.hom) c))) := by
      intro c
      have h1 : q₀ ≫ U₀.isoSpec.hom = V.isoSpec.hom ≫ Spec.map q₀.appTop :=
        (Scheme.isoSpec_hom_naturality q₀).symm
      calc q₀ ≫ f c
          = q₀ ≫ U₀.isoSpec.hom ≫
              Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i c)) := rfl
        _ = (q₀ ≫ U₀.isoSpec.hom) ≫
              Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i c)) := by rw [Category.assoc]
        _ = (V.isoSpec.hom ≫ Spec.map q₀.appTop) ≫
              Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i c)) := by rw [h1]
        _ = V.isoSpec.hom ≫
              (Spec.map q₀.appTop ≫
                Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i c))) := by
            rw [Category.assoc]
        _ = V.isoSpec.hom ≫
              Spec.map ((CommRingCat.ofHom (Polynomial.eval₂RingHom i c)) ≫ q₀.appTop) := by
            rw [← Spec.map_comp]
        _ = V.isoSpec.hom ≫
              Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
                ((q₀.appTop.hom).comp i) ((q₀.appTop.hom) c))) := by
            rw [hψcomp c]
    intro a b hab
    have hqf_ab : q₀ ≫ f a = q₀ ≫ f b := by
      rw [hfac a, hfac b, hab]
    let F := fun c =>
      w₀.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (f c)))
    have hmod' := (HodgeAtoms.Stack.modification_pointwise_iff).mp hmod₀
    have hkey : ∀ (T : Scheme.{u})
        (x : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op T⟩)
        (c : ↥(Γ(U₀, ⊤))),
        Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj AA) (Opposite.op T)
          (((v.vcomp (F c)).app ⟨Opposite.op T⟩).toFunctor.obj x)
        = Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T) x ≫ q₀ ≫ f c := by
      intro T x c
      have hx : Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U₀) (Opposite.op T)
          (((v.vcomp w₀).app ⟨Opposite.op T⟩).toFunctor.obj x)
        = Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj V) (Opposite.op T) x ≫ q₀ := by
        rw [hmod' T x]
        rfl
      have h2 : ∀ z : (schemeStack U₀).toSchPseudofunctor.obj ⟨Opposite.op T⟩,
          Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj AA) (Opposite.op T)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (f c))).app ⟨Opposite.op T⟩).toFunctor.obj z)
          = Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (Opposite.op T) z ≫ f c := fun z => rfl
      have h1 : ((v.vcomp (F c)).app ⟨Opposite.op T⟩).toFunctor.obj x
          = ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (f c))).app ⟨Opposite.op T⟩).toFunctor.obj
              (((v.vcomp w₀).app ⟨Opposite.op T⟩).toFunctor.obj x) := rfl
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
      wellNighAffine_coarse_spaces_atlas_injective W.X V v hv' (Y := yoneda.obj AA) hY
        (f := F a) (g := F b) hfg
    have ha_mod : Nonempty (Pseudofunctor.StrongTrans.Modification (F a) (F a)) :=
      ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
    have hb_mod : Nonempty (Pseudofunctor.StrongTrans.Modification (F b) (F a)) := m_ba
    obtain ⟨d', -, huniq⟩ := haff₀ AA hAA (F a)
    have hfd : f a = d' := huniq (f a) ha_mod
    have hfd' : f b = d' := huniq (f b) hb_mod
    have hfab : f a = f b := hfd.trans hfd'.symm
    have hSpecm : Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i a)) =
        Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom i b)) :=
      (cancel_epi U₀.isoSpec.hom).mp hfab
    have hof : CommRingCat.ofHom (Polynomial.eval₂RingHom i a) =
        CommRingCat.ofHom (Polynomial.eval₂RingHom i b) := Spec.map_inj.mp hSpecm
    have hψ : Polynomial.eval₂RingHom i a = Polynomial.eval₂RingHom i b :=
      congrArg CommRingCat.Hom.hom hof
    have hX := congrArg
      (fun (g : Polynomial (ULift.{u} ℤ) →+* ↥(Γ(U₀, ⊤))) => g Polynomial.X) hψ
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hX
    exact hX
  letI : IsIso d := hIso
  have hUaff : IsAffine U := by
    exact (IsAffine.iff_of_isIso d).1 hU₀
  letI : IsAffine U := hUaff
  have hIsoTop : IsIso d.appTop := by
    refine ⟨⟨e.appTop, ?_, ?_⟩⟩
    · rw [← Scheme.Hom.comp_appTop, hed]
      simp
    · rw [← Scheme.Hom.comp_appTop, hde]
      simp
  have hdTopinj : Function.Injective d.appTop.hom := by
    exact (ConcreteCategory.bijective_of_isIso d.appTop).1
  have hqTop : Function.Injective q.appTop.hom := by
    have hcomp : q.appTop.hom = q₀.appTop.hom.comp d.appTop.hom := by
      change (q₀ ≫ d).appTop.hom = _
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
    rw [hcomp]
    intro a b hab
    apply hdTopinj
    apply hq₀topinj
    exact hab
  have hqdom : IsSchemeTheoreticallyDominant q :=
    (isSchemeTheoreticallyDominant_iff_appTop_injective q).2 hqTop
  letI : IsSchemeTheoreticallyDominant q := hqdom
  letI : IsIntegralHom q := hqint
  have hqapp : ∀ O : U.Opens, Function.Injective (q.app O) := by
    intro O
    exact Scheme.Hom.app_injective q O
  exact ⟨q, hqint, hqsurj, hqapp, hmod⟩

end HodgeAtoms.Stack
