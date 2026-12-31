module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_ff_groupoid_invariants_integral
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_affines
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.AffineQuotientPoints
import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
import StacksFrontier.AlgebraicGeometry.Groupoids.GroupoidObjectComparison
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.BaseChangeGlobalSections
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two geometric points of the atlas scheme `V` lying over the same geometric point of the
coarse scheme `U` have isomorphic images in `W`. Here `q : V ⟶ U` is the comparison morphism
of the constructed coarse map (integral, surjective, injective on sections over every open,
and compatible with `v ≫ w` up to modification). The fibre of `q` over a geometric point is a
single orbit of the finite flat groupoid presenting `W`: the morphism from the relation
scheme to `V ×_U V` is surjective, so a point of `V ×_U V` over `Spec K` comes from the
relation, and a relation point is an isomorphism in `W` between the two images
(Stacks Project, Tag 0DUP). -/
@[blueprint "well_nigh_affine_coarse_geometric_injective_fibre_related"]
theorem wellNighAffine_coarse_geometric_injective_fibre_related (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    (U : Scheme.{u}) (hU : IsAffine U)
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (q : V ⟶ U) (hq : IsIntegralHom q) (hqsurj : Surjective q)
    (hqapp : ∀ O : U.Opens, Function.Injective (q.app O))
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (K : Type u) [Field K] [IsAlgClosed K]
    (a b : (schemeStack V).toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (hpt : pt (yoneda.obj U)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
          ⟨op (Spec (.of K))⟩).toFunctor.obj a) =
      pt (yoneda.obj U)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
          ⟨op (Spec (.of K))⟩).toFunctor.obj b)) :
    Nonempty (((v.app ⟨op (Spec (.of K))⟩).toFunctor.obj a) ≅
      ((v.app ⟨op (Spec (.of K))⟩).toFunctor.obj b)) := by
  classical
  -- The underlying scheme points of `a` and `b`.
  let ua : Spec (.of K) ⟶ V := pt (yoneda.obj V) a
  let ub : Spec (.of K) ⟶ V := pt (yoneda.obj V) b
  -- The well-nigh affine hypothesis in the universally quantified form.
  have hv_all : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p := by
    rcases hv with ⟨-, -, hcov⟩
    exact fun T t => hcov T t
  have hvMap : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) v :=
    ⟨(schemeStack V).isGroupoid, W.isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hv_all T t
      exact ⟨R, ⟨Z, T, p, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩,
        ⟨Arrow.isoMk e (Iso.refl _) (by simp [hcomm])⟩⟩⟩⟩
  -- The finite flat groupoid presenting `W`.
  obtain ⟨Rrep, R, hR, ε, G, ht_id, hs_id, hsFin, hsFlat, hsLfp, hsSurj,
      htFin, htFlat, htLfp, htSurj⟩ :=
    wellNighAffine_groupoid_data W hW V (hV := hV) v hvMap
  letI := hR
  -- The spectrum of the invariant ring, with its quotient map `q0`.
  let U0 : Scheme.{u} :=
    Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))
  let q0 : V ⟶ U0 :=
    V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))
  have hq0 : IsIntegralHom q0 :=
    finite_ff_groupoid_invariants_integral G hsFin hsFlat hsLfp htFin htFlat htLfp
  -- The constructed coarse map to `Spec` of invariants, initial among spaces.
  obtain ⟨w0, hmod0, haff0⟩ :=
    wellNighAffine_coarse_among_affines W hW V hV v hv Rrep R ε G.source G.target G.unit
      ht_id hs_id G.unit_source G.unit_target hR hsFin hsFlat hsLfp hsSurj
      htFin htFlat htLfp htSurj U0 q0 rfl (by
        change q0 ≫ 𝟙 _ = _
        rw [Category.comp_id]
        show V.isoSpec.hom ≫
            Spec.map (CommRingCat.ofHom
              (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))) =
          G.source.affineCoequalizerπ G.target
        rw [Scheme.Hom.affineCoequalizerπ_def]
        simp only [Scheme.isoSpec_hom, Subring.subtype])
  have hInit0 : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U0 ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h) :=
    wellNighAffine_coarse_among_spaces W hW V hV v hv_all U0 w0 q0 inferInstance hq0
      hmod0 haff0
  -- The two points agree in `U0`: both initial coarse maps are identified by an iso.
  have hptq0 : ua ≫ q0 = ub ≫ q0 := by
    obtain ⟨d₀, hd₀, -⟩ := hInit0 (AlgSpace.ofScheme.obj U) w
    let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
    let d : U0 ⟶ U := FF.preimage d₀
    have hd₀map : AlgSpace.ofScheme.map d = d₀ := FF.map_preimage d₀
    have hd₀hom : d₀.hom = yoneda.map d := by
      rw [← hd₀map]
      simpa using AlgSpace.ofScheme_map_hom d
    obtain ⟨e₀, he₀, -⟩ := hw_init (AlgSpace.ofScheme.obj U0) w0
    let e : U ⟶ U0 := FF.preimage e₀
    have he₀map : AlgSpace.ofScheme.map e = e₀ := FF.map_preimage e₀
    have he₀hom : e₀.hom = yoneda.map e := by
      rw [← he₀map]
      simpa using AlgSpace.ofScheme_map_hom e
    have hpointd : ∀ (T : Scheme.{u})
        (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
        pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ d =
          pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
      intro T x
      obtain ⟨m⟩ := hd₀
      have heq := hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U))
        ((m.app ⟨Opposite.op T⟩).toNatTrans.app x)
      have hpt :
          pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U))
              (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom d₀.hom)).app
                ⟨Opposite.op T⟩).toFunctor.obj x) =
            d₀.hom.app (Opposite.op T)
              (pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x)) := by rfl
      rw [hpt] at heq
      have hdapp : d₀.hom.app (Opposite.op T)
          (pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
        pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ d := by
        rw [hd₀hom]
        rfl
      rw [hdapp] at heq
      exact heq
    have hpointE : ∀ (T : Scheme.{u})
        (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
        pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ e =
          pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
      intro T x
      obtain ⟨m⟩ := he₀
      have heq := hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U0))
        ((m.app ⟨Opposite.op T⟩).toNatTrans.app x)
      have hpt :
          pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U0))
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
        (z : StackInGroupoids.Hom W (schemeStack A)) (T : Scheme.{u})
        (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
        pt (yoneda.obj B) (((z.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f))).app
          ⟨Opposite.op T⟩).toFunctor.obj x) =
          pt (yoneda.obj A) ((z.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ f := by
      intro A B f z T x
      rfl
    have hcomp₀ : Nonempty (Pseudofunctor.StrongTrans.Modification
        (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (d ≫ e)).hom)) w0) := by
      apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
      intro T x
      change pt (yoneda.obj U0)
          (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (d ≫ e)).hom)).app
            ⟨Opposite.op T⟩).toFunctor.obj x) =
        pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x)
      calc
        _ = pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ (d ≫ e) := by
          change pt (yoneda.obj U0)
              (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
                (yoneda.map (d ≫ e)))).app ⟨Opposite.op T⟩).toFunctor.obj x) = _
          exact mapPointwise (d ≫ e) w0 T x
        _ = pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
          rw [← Category.assoc, hpointd T x, hpointE T x]
    have hid₀ : Nonempty (Pseudofunctor.StrongTrans.Modification
        (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (𝟙 U0)).hom)) w0) := by
      apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
      intro T x
      change pt (yoneda.obj U0)
          (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (𝟙 U0)))).app
            ⟨Opposite.op T⟩).toFunctor.obj x) =
        pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x)
      simpa only [Category.comp_id] using
        mapPointwise (𝟙 U0) w0 T x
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
    obtain ⟨_, _, huniq₀⟩ := hInit0 (AlgSpace.ofScheme.obj U0) w0
    have hdeAlg : AlgSpace.ofScheme.map (d ≫ e) = 𝟙 (AlgSpace.ofScheme.obj U0) :=
      (huniq₀ (AlgSpace.ofScheme.map (d ≫ e)) hcomp₀).trans
        (huniq₀ (𝟙 (AlgSpace.ofScheme.obj U0)) hid₀).symm
    obtain ⟨_, _, huniq⟩ := hw_init (AlgSpace.ofScheme.obj U) w
    have hedAlg : AlgSpace.ofScheme.map (e ≫ d) = 𝟙 (AlgSpace.ofScheme.obj U) :=
      (huniq (AlgSpace.ofScheme.map (e ≫ d)) hcomp).trans
        (huniq (𝟙 (AlgSpace.ofScheme.obj U)) hid).symm
    have hde : d ≫ e = 𝟙 U0 := by
      apply FF.map_injective
      simpa using hdeAlg
    have hed : e ≫ d = 𝟙 U := by
      apply FF.map_injective
      simpa using hedAlg
    haveI : IsIso d := ⟨⟨e, hde, hed⟩⟩
    -- Pointwise compatibility of `q0 ≫ d` with `q` at `a` and at `b`.
    have hmodpt := modification_pointwise_iff.mp hmod
    have hmod0pt := modification_pointwise_iff.mp hmod0
    have hqa : (ua ≫ q0) ≫ d = ua ≫ q := by
      have key0 : ua ≫ q0 =
          pt (yoneda.obj U0)
            ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
              ((v.app ⟨op (Spec (.of K))⟩).toFunctor.obj a)) :=
        (hmod0pt (Spec (.of K)) a).symm
      have key : pt (yoneda.obj U)
            ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj
              ((v.app ⟨op (Spec (.of K))⟩).toFunctor.obj a)) = ua ≫ q :=
        hmodpt (Spec (.of K)) a
      rw [key0, hpointd (Spec (.of K)) _, key]
    have hqb : (ub ≫ q0) ≫ d = ub ≫ q := by
      have key0 : ub ≫ q0 =
          pt (yoneda.obj U0)
            ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
              ((v.app ⟨op (Spec (.of K))⟩).toFunctor.obj b)) :=
        (hmod0pt (Spec (.of K)) b).symm
      have key : pt (yoneda.obj U)
            ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj
              ((v.app ⟨op (Spec (.of K))⟩).toFunctor.obj b)) = ub ≫ q :=
        hmodpt (Spec (.of K)) b
      rw [key0, hpointd (Spec (.of K)) _, key]
    have hpt' : ua ≫ q = ub ≫ q := hpt
    have hcomp_eq : (ua ≫ q0) ≫ d = (ub ≫ q0) ≫ d := hqa.trans (hpt'.trans hqb.symm)
    exact (cancel_mono d).mp hcomp_eq
  -- Tag 03BL for the groupoid: a common arrow over `Spec K`.
  obtain ⟨r, hr_source, hr_target⟩ :
      ∃ r : Spec (.of K) ⟶ R, r ≫ G.source = ua ∧ r ≫ G.target = ub := by
    -- Transport `G` to a groupoid object in `Over (Spec ULift ℤ)`.
    let S0 : Scheme.{u} := Spec (.of (ULift.{u} ℤ))
    have hterm : ∀ {X : Scheme.{u}} (f g : X ⟶ S0), f = g := fun f g =>
      AlgebraicGeometry.specULiftZIsTerminal.hom_ext f g
    let tV : V ⟶ S0 := AlgebraicGeometry.specULiftZIsTerminal.from V
    let tR : R ⟶ S0 := AlgebraicGeometry.specULiftZIsTerminal.from R
    let srcO : Over.mk tR ⟶ Over.mk tV := Over.homMk G.source (hterm _ _)
    let tgtO : Over.mk tR ⟶ Over.mk tV := Over.homMk G.target (hterm _ _)
    let idO : Over.mk tV ⟶ Over.mk tR := Over.homMk G.unit (hterm _ _)
    let invO : Over.mk tR ⟶ Over.mk tR := Over.homMk G.inverse (hterm _ _)
    let hpST : pullback G.source G.target ⟶ S0 :=
      AlgebraicGeometry.specULiftZIsTerminal.from _
    let fstO : Over.mk hpST ⟶ Over.mk tR := Over.homMk (pullback.fst G.source G.target) (hterm _ _)
    let sndO : Over.mk hpST ⟶ Over.mk tR := Over.homMk (pullback.snd G.source G.target) (hterm _ _)
    let compO : Over.mk hpST ⟶ Over.mk tR :=
      Over.homMk ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) (hterm _ _)
    let hpTr : pullback (pullback.snd G.source G.target)
        (pullback.fst G.source G.target) ⟶ S0 :=
      AlgebraicGeometry.specULiftZIsTerminal.from _
    let fst3O : Over.mk hpTr ⟶ Over.mk hpST := Over.homMk (pullback.fst (pullback.snd G.source G.target) (pullback.fst G.source G.target)) (hterm _ _)
    let snd3O : Over.mk hpTr ⟶ Over.mk hpST := Over.homMk (pullback.snd (pullback.snd G.source G.target) (pullback.fst G.source G.target)) (hterm _ _)
    have swap_lift : ∀ {T : Scheme.{u}} (x y : T ⟶ R)
        (w : x ≫ G.source = y ≫ G.target),
        pullback.lift x y w ≫ (pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) =
          pullback.lift y x w.symm := by
      intro T x y w
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_snd]
    have comp_eq : ∀ {T : Scheme.{u}} (k : T ⟶ pullback G.source G.target),
        k ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) =
          pullback.lift (k ≫ pullback.snd G.source G.target)
            (k ≫ pullback.fst G.source G.target)
            (by rw [Category.assoc, Category.assoc]; exact (congrArg (fun φ => k ≫ φ) pullback.condition).symm) ≫
            G.composition := by
      intro T k
      have hk : k = pullback.lift (k ≫ pullback.fst G.source G.target)
          (k ≫ pullback.snd G.source G.target) (congrArg (fun φ => k ≫ φ) pullback.condition) :=
        (pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).symm
      calc k ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition)
          = (pullback.lift (k ≫ pullback.fst G.source G.target)
              (k ≫ pullback.snd G.source G.target)
              (congrArg (fun φ => k ≫ φ) pullback.condition) ≫ (pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm)) ≫ G.composition := by
            rw [← hk, Category.assoc]
        _ = pullback.lift (k ≫ pullback.snd G.source G.target)
              (k ≫ pullback.fst G.source G.target)
              (by rw [Category.assoc, Category.assoc]; exact (congrArg (fun φ => k ≫ φ) pullback.condition).symm) ≫
              G.composition :=
            congrArg (· ≫ G.composition) (swap_lift _ _ _)
    let H : Stacks.Deformation.GroupoidObject (Over S0) := {
      objects := Over.mk tV
      arrows := Over.mk tR
      pairs := Over.mk hpST
      triples := Over.mk hpTr
      source := srcO
      target := tgtO
      identity := idO
      inverse := invO
      fst := fstO
      snd := sndO
      isPullback_pairs := by
        apply (Stacks.CategoryTheory.Over.isPullback_iff_left fstO sndO srcO tgtO ?_).mpr
        · refine { w := ?_, isLimit' := ⟨?_⟩ }
          · exact pullback.condition
          · exact pullbackIsPullback G.source G.target
        · apply CategoryTheory.Over.OverMorphism.ext
          show pullback.fst G.source G.target ≫ G.source =
            pullback.snd G.source G.target ≫ G.target
          exact pullback.condition
      comp := compO
      fst₃ := fst3O
      snd₃ := snd3O
      isPullback_triples := by
        apply (Stacks.CategoryTheory.Over.isPullback_iff_left fst3O snd3O sndO fstO ?_).mpr
        · refine { w := ?_, isLimit' := ⟨?_⟩ }
          · exact pullback.condition
          · exact pullbackIsPullback _ _
        · apply CategoryTheory.Over.OverMorphism.ext
          show pullback.fst (pullback.snd G.source G.target)
              (pullback.fst G.source G.target) ≫
              pullback.snd G.source G.target =
            pullback.snd (pullback.snd G.source G.target)
              (pullback.fst G.source G.target) ≫
              pullback.fst G.source G.target
          exact pullback.condition
      identity_source := by
        apply CategoryTheory.Over.OverMorphism.ext
        show G.unit ≫ G.source = 𝟙 V
        exact G.unit_source
      identity_target := by
        apply CategoryTheory.Over.OverMorphism.ext
        show G.unit ≫ G.target = 𝟙 V
        exact G.unit_target
      inverse_source := by
        apply CategoryTheory.Over.OverMorphism.ext
        show G.inverse ≫ G.source = G.target
        exact G.inverse_source
      inverse_target := by
        apply CategoryTheory.Over.OverMorphism.ext
        show G.inverse ≫ G.target = G.source
        exact G.inverse_target
      comp_source := by
        apply CategoryTheory.Over.OverMorphism.ext
        show ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) ≫ G.source =
          pullback.snd G.source G.target ≫ G.source
        rw [Category.assoc, G.composition_source, ← Category.assoc, pullback.lift_fst]
      comp_target := by
        apply CategoryTheory.Over.OverMorphism.ext
        show ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) ≫ G.target =
          pullback.fst G.source G.target ≫ G.target
        rw [Category.assoc, G.composition_target, ← Category.assoc, pullback.lift_snd]
      comp_identity_left := by
        intro X a k hk1 hk2
        apply CategoryTheory.Over.OverMorphism.ext
        have hk1' : k.left ≫ pullback.fst G.source G.target =
            a.left ≫ G.target ≫ G.unit := congrArg Over.Hom.left hk1
        have hk2' : k.left ≫ pullback.snd G.source G.target = a.left :=
          congrArg Over.Hom.left hk2
        have hk_eq : k.left = pullback.lift (a.left ≫ G.target ≫ G.unit) a.left (by simp only [Category.assoc, G.unit_source, Category.comp_id]) :=
          pullback.hom_ext (hk1'.trans (pullback.lift_fst _ _ _).symm) (hk2'.trans (pullback.lift_snd _ _ _).symm)
        show k.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) = a.left
        calc k.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition)
            = (pullback.lift (a.left ≫ G.target ≫ G.unit) a.left (by simp only [Category.assoc, G.unit_source, Category.comp_id]) ≫ (pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm)) ≫ G.composition := by
              rw [← hk_eq, Category.assoc]
          _ = pullback.lift a.left (a.left ≫ G.target ≫ G.unit) (by simp [Category.assoc, G.unit_source]) ≫ G.composition :=
              congrArg (· ≫ G.composition) (swap_lift _ _ _)
          _ = a.left := G.right_unit a.left
      comp_identity_right := by
        intro X a k hk1 hk2
        apply CategoryTheory.Over.OverMorphism.ext
        have hk1' : k.left ≫ pullback.fst G.source G.target = a.left :=
          congrArg Over.Hom.left hk1
        have hk2' : k.left ≫ pullback.snd G.source G.target =
            a.left ≫ G.source ≫ G.unit := congrArg Over.Hom.left hk2
        have hk_eq : k.left = pullback.lift a.left (a.left ≫ G.source ≫ G.unit) (by simp only [Category.assoc, G.unit_target, Category.comp_id]) :=
          pullback.hom_ext (hk1'.trans (pullback.lift_fst _ _ _).symm) (hk2'.trans (pullback.lift_snd _ _ _).symm)
        show k.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) = a.left
        calc k.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition)
            = (pullback.lift a.left (a.left ≫ G.source ≫ G.unit) (by simp only [Category.assoc, G.unit_target, Category.comp_id]) ≫ (pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm)) ≫ G.composition := by
              rw [← hk_eq, Category.assoc]
          _ = pullback.lift (a.left ≫ G.source ≫ G.unit) a.left (by simp [Category.assoc, G.unit_target]) ≫ G.composition :=
              congrArg (· ≫ G.composition) (swap_lift _ _ _)
          _ = a.left := G.left_unit a.left
      comp_inverse_left := by
        intro X a k hk1 hk2
        apply CategoryTheory.Over.OverMorphism.ext
        have hk1' : k.left ≫ pullback.fst G.source G.target = a.left ≫ G.inverse :=
          congrArg Over.Hom.left hk1
        have hk2' : k.left ≫ pullback.snd G.source G.target = a.left :=
          congrArg Over.Hom.left hk2
        have hk_eq : k.left = pullback.lift (a.left ≫ G.inverse) a.left (by rw [Category.assoc, G.inverse_source]) :=
          pullback.hom_ext (hk1'.trans (pullback.lift_fst _ _ _).symm) (hk2'.trans (pullback.lift_snd _ _ _).symm)
        show k.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) = a.left ≫ G.source ≫ G.unit
        calc k.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition)
            = (pullback.lift (a.left ≫ G.inverse) a.left (by rw [Category.assoc, G.inverse_source]) ≫ (pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm)) ≫ G.composition := by
              rw [← hk_eq, Category.assoc]
          _ = pullback.lift a.left (a.left ≫ G.inverse) (by simp [Category.assoc, G.inverse_source]) ≫ G.composition :=
              congrArg (· ≫ G.composition) (swap_lift _ _ _)
          _ = a.left ≫ G.source ≫ G.unit := G.left_inverse a.left
      comp_inverse_right := by
        intro X a k hk1 hk2
        apply CategoryTheory.Over.OverMorphism.ext
        have hk1' : k.left ≫ pullback.fst G.source G.target = a.left :=
          congrArg Over.Hom.left hk1
        have hk2' : k.left ≫ pullback.snd G.source G.target = a.left ≫ G.inverse :=
          congrArg Over.Hom.left hk2
        have hk_eq : k.left = pullback.lift a.left (a.left ≫ G.inverse) (by rw [Category.assoc, G.inverse_target]) :=
          pullback.hom_ext (hk1'.trans (pullback.lift_fst _ _ _).symm) (hk2'.trans (pullback.lift_snd _ _ _).symm)
        show k.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) = a.left ≫ G.target ≫ G.unit
        calc k.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition)
            = (pullback.lift a.left (a.left ≫ G.inverse) (by rw [Category.assoc, G.inverse_target]) ≫ (pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm)) ≫ G.composition := by
              rw [← hk_eq, Category.assoc]
          _ = pullback.lift (a.left ≫ G.inverse) a.left (by simp [Category.assoc, G.inverse_target]) ≫ G.composition :=
              congrArg (· ≫ G.composition) (swap_lift _ _ _)
          _ = a.left ≫ G.target ≫ G.unit := G.right_inverse a.left
      comp_assoc := by
        intro X k l m n hkl hm1 hm2 hn1 hn2
        apply CategoryTheory.Over.OverMorphism.ext
        have hkl' : k.left ≫ pullback.snd G.source G.target =
            l.left ≫ pullback.fst G.source G.target := congrArg Over.Hom.left hkl
        have hm1' : m.left ≫ pullback.fst G.source G.target =
            k.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) :=
          congrArg Over.Hom.left hm1
        have hm2' : m.left ≫ pullback.snd G.source G.target =
            l.left ≫ pullback.snd G.source G.target := congrArg Over.Hom.left hm2
        have hn1' : n.left ≫ pullback.fst G.source G.target =
            k.left ≫ pullback.fst G.source G.target := congrArg Over.Hom.left hn1
        have hn2' : n.left ≫ pullback.snd G.source G.target =
            l.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) :=
          congrArg Over.Hom.left hn2
        show m.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition) =
          n.left ≫ ((pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target) pullback.condition.symm) ≫ G.composition)
        have hm_lift : pullback.lift (m.left ≫ pullback.snd G.source G.target)
              (m.left ≫ pullback.fst G.source G.target)
              (by rw [Category.assoc, Category.assoc]; exact (congrArg (fun φ => m.left ≫ φ) pullback.condition).symm) =
            pullback.lift (l.left ≫ pullback.snd G.source G.target)
              (pullback.lift (k.left ≫ pullback.snd G.source G.target)
                (k.left ≫ pullback.fst G.source G.target)
                (by rw [Category.assoc, Category.assoc]; exact (congrArg (fun φ => k.left ≫ φ) pullback.condition).symm) ≫
                G.composition)
              (by
                calc (l.left ≫ pullback.snd G.source G.target) ≫ G.target
                    = (m.left ≫ pullback.snd G.source G.target) ≫ G.target := by rw [hm2']
                  _ = (m.left ≫ pullback.fst G.source G.target) ≫ G.source := by
                      rw [Category.assoc, Category.assoc]
                      exact (congrArg (fun φ => m.left ≫ φ) pullback.condition).symm
                  _ = (pullback.lift (k.left ≫ pullback.snd G.source G.target)
                        (k.left ≫ pullback.fst G.source G.target)
                        (by rw [Category.assoc, Category.assoc]; exact (congrArg (fun φ => k.left ≫ φ) pullback.condition).symm) ≫
                        G.composition) ≫ G.source := by rw [hm1', comp_eq]) := by
          apply pullback.hom_ext
          · exact (pullback.lift_fst _ _ _).trans (hm2'.trans (pullback.lift_fst _ _ _).symm)
          · exact (pullback.lift_snd _ _ _).trans ((hm1'.trans (comp_eq k.left)).trans (pullback.lift_snd _ _ _).symm)
        have hn_lift : pullback.lift (n.left ≫ pullback.snd G.source G.target)
              (n.left ≫ pullback.fst G.source G.target)
              (by rw [Category.assoc, Category.assoc]; exact (congrArg (fun φ => n.left ≫ φ) pullback.condition).symm) =
            pullback.lift (pullback.lift (l.left ≫ pullback.snd G.source G.target)
                (l.left ≫ pullback.fst G.source G.target)
                (by rw [Category.assoc, Category.assoc]; exact (congrArg (fun φ => l.left ≫ φ) pullback.condition).symm) ≫
                G.composition)
              (k.left ≫ pullback.fst G.source G.target)
              (by
                calc (pullback.lift (l.left ≫ pullback.snd G.source G.target)
                        (l.left ≫ pullback.fst G.source G.target)
                        (by rw [Category.assoc, Category.assoc]; exact (congrArg (fun φ => l.left ≫ φ) pullback.condition).symm) ≫
                        G.composition) ≫ G.target
                    = (n.left ≫ pullback.snd G.source G.target) ≫ G.target := by
                      rw [hn2', comp_eq]
                  _ = (n.left ≫ pullback.fst G.source G.target) ≫ G.source := by
                      rw [Category.assoc, Category.assoc]
                      exact (congrArg (fun φ => n.left ≫ φ) pullback.condition).symm
                  _ = (k.left ≫ pullback.fst G.source G.target) ≫ G.source := by rw [hn1']) := by
          apply pullback.hom_ext
          · exact (pullback.lift_fst _ _ _).trans ((hn2'.trans (comp_eq l.left)).trans (pullback.lift_fst _ _ _).symm)
          · exact (pullback.lift_snd _ _ _).trans (hn1'.trans (pullback.lift_snd _ _ _).symm)
        have eq_lift : pullback.lift (l.left ≫ pullback.fst G.source G.target)
              (k.left ≫ pullback.fst G.source G.target)
              (by rw [← hkl', Category.assoc, Category.assoc]; exact (congrArg (fun φ => k.left ≫ φ) pullback.condition).symm) =
            pullback.lift (k.left ≫ pullback.snd G.source G.target)
              (k.left ≫ pullback.fst G.source G.target)
              (by rw [Category.assoc, Category.assoc]; exact (congrArg (fun φ => k.left ≫ φ) pullback.condition).symm) := by
          apply pullback.hom_ext
          · exact (pullback.lift_fst _ _ _).trans (hkl'.symm.trans (pullback.lift_fst _ _ _).symm)
          · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
        have h1 : (l.left ≫ pullback.snd G.source G.target) ≫ G.target =
            (l.left ≫ pullback.fst G.source G.target) ≫ G.source := by
          rw [Category.assoc, Category.assoc]
          exact (congrArg (fun φ => l.left ≫ φ) pullback.condition).symm
        have h2 : (l.left ≫ pullback.fst G.source G.target) ≫ G.target =
            (k.left ≫ pullback.fst G.source G.target) ≫ G.source := by
          rw [← hkl', Category.assoc, Category.assoc]
          exact (congrArg (fun φ => k.left ≫ φ) pullback.condition).symm
        have key := (G.associativity (l.left ≫ pullback.snd G.source G.target)
          (l.left ≫ pullback.fst G.source G.target) (k.left ≫ pullback.fst G.source G.target)
          h1 h2).symm
        have houter : pullback.lift (l.left ≫ pullback.snd G.source G.target)
              (pullback.lift (k.left ≫ pullback.snd G.source G.target)
                (k.left ≫ pullback.fst G.source G.target)
                (by simp [Category.assoc, pullback.condition, ← hkl']) ≫ G.composition)
              (by
                calc (l.left ≫ pullback.snd G.source G.target) ≫ G.target
                    = (m.left ≫ pullback.snd G.source G.target) ≫ G.target := by rw [hm2']
                  _ = (m.left ≫ pullback.fst G.source G.target) ≫ G.source := by
                      rw [Category.assoc, Category.assoc]
                      exact (congrArg (fun φ => m.left ≫ φ) pullback.condition).symm
                  _ = (pullback.lift (k.left ≫ pullback.snd G.source G.target)
                        (k.left ≫ pullback.fst G.source G.target)
                        (by simp [Category.assoc, pullback.condition, ← hkl']) ≫
                        G.composition) ≫ G.source := by rw [hm1', comp_eq]) =
            pullback.lift (l.left ≫ pullback.snd G.source G.target)
              (pullback.lift (l.left ≫ pullback.fst G.source G.target)
                (k.left ≫ pullback.fst G.source G.target)
                (by simp [Category.assoc, pullback.condition, ← hkl']) ≫ G.composition)
              (by
                calc (l.left ≫ pullback.snd G.source G.target) ≫ G.target
                    = (l.left ≫ pullback.fst G.source G.target) ≫ G.source := h1
                  _ = (pullback.lift (l.left ≫ pullback.fst G.source G.target)
                        (k.left ≫ pullback.fst G.source G.target)
                        (by simp [Category.assoc, pullback.condition, ← hkl']) ≫
                        G.composition) ≫ G.source := by
                      conv_rhs => rw [Category.assoc, G.composition_source, ← Category.assoc,
                        pullback.lift_fst]) := by
          apply pullback.hom_ext
          · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
          · exact (pullback.lift_snd _ _ _).trans
              ((congrArg (· ≫ G.composition) eq_lift.symm).trans (pullback.lift_snd _ _ _).symm)
        rw [comp_eq m.left, comp_eq n.left, hm_lift, hn_lift]
        exact (congrArg (· ≫ G.composition) houter).trans key }
    -- Convert to a groupoid scheme and apply Tag 03BL.
    let GS := Stacks.Groupoids.GroupoidScheme.ofGroupoidObject H
    haveI : IsAffine GS.objects.left := hV
    haveI : IsAffine GS.arrows.left := hR
    haveI : Stacks.Morphisms.IsFiniteLocallyFree GS.source.left :=
      (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
        ⟨hsFin, hsFlat, hsLfp⟩
    haveI : Stacks.Morphisms.IsFiniteLocallyFree GS.target.left :=
      (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
        ⟨htFin, htFlat, htLfp⟩
    have hGSq : Stacks.AlgebraicGeometry.GroupoidScheme.objectsToInvariantSpectrum GS = q0 := by
      rw [Stacks.AlgebraicGeometry.GroupoidScheme.objectsToInvariantSpectrum_eq_isoSpec_comp]
      rfl
    have hptGS : ub ≫ Stacks.AlgebraicGeometry.GroupoidScheme.objectsToInvariantSpectrum GS = ua ≫ Stacks.AlgebraicGeometry.GroupoidScheme.objectsToInvariantSpectrum GS := by
      rw [hGSq]; exact hptq0.symm
    obtain ⟨r, hr1, hr2⟩ :=
      (Stacks.AlgebraicGeometry.GroupoidScheme.comp_objectsToInvariantSpectrum_eq_iff GS K ub ua).mp hptGS
    exact ⟨r, hr2, hr1⟩
  -- An arrow of the presenting groupoid is an isomorphism in `W`.
  let xR : Rrep.space.obj (op (Spec (.of K))) := ε.hom.app (op (Spec (.of K))) r
  let y := (Rrep.equiv (op (Spec (.of K)))).obj (ULift.up (Discrete.mk xR))
  have hptfst : pt (yoneda.obj V) y.fst = pt (yoneda.obj V) a := by
    calc pt (yoneda.obj V) y.fst =
          (ε.hom ≫ Rrep.toSource).app (op (Spec (.of K))) r := rfl
      _ = r ≫ G.source := by simp [hs_id]
      _ = pt (yoneda.obj V) a := hr_source
  have hptsnd : pt (yoneda.obj V) y.snd = pt (yoneda.obj V) b := by
    calc pt (yoneda.obj V) y.snd =
          (ε.hom ≫ Rrep.toBase).app (op (Spec (.of K))) r := rfl
      _ = r ≫ G.target := by simp [ht_id]
      _ = pt (yoneda.obj V) b := hr_target
  have hfst : y.fst = a :=
    (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V)
      (op (Spec (.of K)))).injective hptfst
  have hsnd : y.snd = b :=
    (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V)
      (op (Spec (.of K)))).injective hptsnd
  rw [← hfst, ← hsnd]
  exact ⟨y.iso⟩

end HodgeAtoms.Stack
