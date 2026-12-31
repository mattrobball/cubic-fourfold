module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product_public.chartFibreFst
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}}
  {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
  (U₁ U₂ : AlgebraicSpaceEtaleObject X P)
  (T : Scheme.{u}) (t : yoneda.obj T ⟶ U₁.V.obj)
  (R : SpaceRep U₂.v
    (HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v))

/-- An object of a categorical pullback that is equal to a triple has that triple's
structural isomorphism, up to heterogeneous equality. -/
private theorem categoricalPullback_heq_of_eq {A C B : Type*} [Category A] [Category C]
    [Category B] {F : A ⥤ B} {G : C ⥤ B}
    {w : CategoricalPullback F G} {a : A} {b : C} {i : F.obj a ≅ G.obj b}
    (h : w = ⟨a, b, i⟩) : HEq w.iso i := by
  subst h
  exact HEq.refl _

/-- An object of a categorical pullback that is equal to a triple has the triple's inverted
structural isomorphism, up to heterogeneous equality. -/
private theorem categoricalPullback_heq_symm_of_eq {A C B : Type*} [Category A] [Category C]
    [Category B] {F : A ⥤ B} {G : C ⥤ B}
    {w : CategoricalPullback F G} {a : A} {b : C} {i : F.obj a ≅ G.obj b}
    (h : w = ⟨a, b, i⟩) : HEq w.iso.symm i.symm := by
  subst h
  exact HEq.refl _

/-- Two objects of a categorical pullback with equal components and heterogeneously equal
structural isomorphisms are equal. -/
private theorem categoricalPullback_eq_of_heq {A C B : Type*} [Category A] [Category C]
    [Category B] {F : A ⥤ B} {G : C ⥤ B}
    {x y : CategoricalPullback F G} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd)
    (h₃ : HEq x.iso y.iso) : x = y := by
  have hex : ∃ (p : A) (q : C) (r : F.obj p ≅ G.obj q),
      x = (⟨p, q, r⟩ : CategoricalPullback F G) := ⟨x.fst, x.snd, x.iso, rfl⟩
  obtain ⟨xf, xs, xi, hxe⟩ := hex
  subst hxe
  have hey : ∃ (p : A) (q : C) (r : F.obj p ≅ G.obj q),
      y = (⟨p, q, r⟩ : CategoricalPullback F G) := ⟨y.fst, y.snd, y.iso, rfl⟩
  obtain ⟨yf, ys, yi, hye⟩ := hey
  subst hye
  obtain rfl : xf = yf := h₁
  obtain rfl : xs = ys := h₂
  obtain rfl : xi = yi := eq_of_heq h₃
  rfl

/-- Two objects of a categorical pullback with equal components and heterogeneously equal
inverted structural isomorphisms are equal. -/
private theorem categoricalPullback_eq_of_heq_symm {A C B : Type*} [Category A] [Category C]
    [Category B] {F : A ⥤ B} {G : C ⥤ B}
    {x y : CategoricalPullback F G} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd)
    (h₃ : HEq x.iso.symm y.iso.symm) : x = y := by
  have hex : ∃ (p : A) (q : C) (r : F.obj p ≅ G.obj q),
      x = (⟨p, q, r⟩ : CategoricalPullback F G) := ⟨x.fst, x.snd, x.iso, rfl⟩
  obtain ⟨xf, xs, xi, hxe⟩ := hex
  subst hxe
  have hey : ∃ (p : A) (q : C) (r : F.obj p ≅ G.obj q),
      y = (⟨p, q, r⟩ : CategoricalPullback F G) := ⟨y.fst, y.snd, y.iso, rfl⟩
  obtain ⟨yf, ys, yi, hye⟩ := hey
  subst hye
  obtain rfl : xf = yf := h₁
  obtain rfl : xs = ys := h₂
  obtain rfl : xi = yi := congrArg Iso.symm (eq_of_heq h₃)
  rfl

/-- The square from the second-chart base change to the chart fibre product and to `T`
is a pullback of the first chart projection along `t`. -/
@[blueprint "chart_fibre_fst_scheme_basechange_pb"]
theorem chartFibreFst_schemeBaseChangePb
    (F : R.space ⟶ chartFibrePresheaf U₁ U₂)
    (hF : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      F.app b x =
        (⟨Discrete.mk (t.app b (R.toBase.app b x)),
          Discrete.mk (pt (U₂.V.obj)
            ((R.equiv b).obj
              (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst),
          ((R.equiv b).obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.symm⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor))) :
    IsPullback F R.toBase (chartFibreFst U₁ U₂) t := by
  classical
  -- the square commutes: the first component of `F.app b x` is `t` applied to the base point
  have w : F ≫ chartFibreFst U₁ U₂ = R.toBase ≫ t := by
    ext b x
    change (chartFibreFst U₁ U₂).app b (F.app b x) = (t.app b) (R.toBase.app b x)
    rw [hF b x]
    rfl
  -- every object of the representation pullback over `b` comes from a point of `R.space`
  have hsurj : ∀ (b : Scheme.{u}ᵒᵖ) (z : CategoricalPullback (U₂.v.app ⟨b⟩).toFunctor
      ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b⟩).toFunctor),
      ∃ x : R.space.obj b, (R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩) = z := by
    intro b z
    obtain ⟨y, ⟨ι⟩⟩ := (R.isEquivalence b).essSurj.mem_essImage z
    refine ⟨y.down.as, ?_⟩
    rw [show (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨y.down.as⟩⟩) = y from rfl]
    exact categoricalPullbackULift_eq_of_hom ι.hom
  -- a compatible pair of points has a preimage under `F` and `R.toBase`
  have hexist : ∀ (b : Scheme.{u}ᵒᵖ)
      (p : CategoricalPullback
        (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor)
        (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor))
      (y : (yoneda.obj T).obj b), p.fst.as = (t.app b) y →
      ∃ x₀ : R.space.obj b, F.app b x₀ = p ∧ R.toBase.app b x₀ = y := by
    intro b p y hc
    obtain ⟨pf, ps, piso⟩ := p
    have hc' : pf.as = (t.app b) y := hc
    obtain rfl : pf = Discrete.mk ((t.app b) y) := by
      rw [show pf = Discrete.mk pf.as from rfl, hc']
    obtain ⟨x₀, hx₀⟩ := hsurj b ⟨ULift.up ps, ULift.up (Discrete.mk y), piso.symm⟩
    have hz : (R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x₀⟩⟩) =
      (⟨ULift.up ps, ULift.up (Discrete.mk y), piso.symm⟩ :
        CategoricalPullback (U₂.v.app ⟨b⟩).toFunctor
          ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b⟩).toFunctor) := hx₀
    have hR : R.toBase.app b x₀ = y := by
      change pt (yoneda.obj T) ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x₀⟩⟩)).snd = y
      rw [hz]
      rfl
    refine ⟨x₀, ?_, hR⟩
    refine categoricalPullback_eq_of_heq (x := F.app b x₀)
      (y := (⟨Discrete.mk ((t.app b) y), ps, piso⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor))) ?_ ?_ ?_
    · exact (congrArg (fun v => v.fst) (hF b x₀)).trans
        (congrArg (fun w => Discrete.mk ((t.app b) w)) hR)
    · exact (congrArg (fun v => v.snd) (hF b x₀)).trans
        (congrArg Discrete.mk
          (congrArg (fun v => pt (U₂.V.obj) v) (congrArg (fun v => v.fst) hz)))
    · exact (categoricalPullback_heq_of_eq (hF b x₀)).trans
        (categoricalPullback_heq_symm_of_eq hz)
  -- a point is determined by its image under the representing equivalence
  have hinj : ∀ (b : Scheme.{u}ᵒᵖ) (w₁ w₂ : ULift.{u + 1} (Discrete (R.space.obj b))),
      (R.equiv b).obj w₁ = (R.equiv b).obj w₂ → pt R.space w₁ = pt R.space w₂ := by
    intro b w₁ w₂ heq
    obtain ⟨k, -⟩ := (R.isEquivalence b).full.map_surjective
      (show (R.equiv b).obj w₁ ⟶ (R.equiv b).obj w₂ from by rw [heq]; exact 𝟙 _)
    have hk := Discrete.eq_of_hom (X := w₁.down) (Y := w₂.down) k
    calc pt R.space w₁ = w₁.down.as := rfl
      _ = w₂.down.as := hk
      _ = pt R.space w₂ := rfl
  -- the pullback square is checked pointwise
  refine IsPullback.of_forall_isPullback_app fun b => ?_
  rw [Types.isPullback_iff (F.app b) ((chartFibreFst U₁ U₂).app b)
    (R.toBase.app b) (t.app b)]
  refine ⟨congr_app w b, ?_, ?_⟩
  · -- injectivity of the pair `(F.app b, R.toBase.app b)`
    rintro x₁ y₁ ⟨hF₁, hB₁⟩
    have hF₁ : F.app b x₁ = F.app b y₁ := hF₁
    have hB₁ : R.toBase.app b x₁ = R.toBase.app b y₁ := hB₁
    have e₁ : Discrete.mk (pt (U₂.V.obj) ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x₁⟩⟩)).fst) =
      Discrete.mk (pt (U₂.V.obj) ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨y₁⟩⟩)).fst) := by
      have h := congrArg (fun v => v.snd) hF₁
      rw [hF b x₁, hF b y₁] at h
      exact h
    have hfst : ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x₁⟩⟩)).fst =
      ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨y₁⟩⟩)).fst := by
      have hpts : pt (U₂.V.obj) ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x₁⟩⟩)).fst =
        pt (U₂.V.obj) ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨y₁⟩⟩)).fst :=
        congrArg Discrete.as e₁
      exact congrArg ULift.up (congrArg Discrete.mk hpts)
    have hsnd : ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x₁⟩⟩)).snd =
      ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨y₁⟩⟩)).snd := by
      have t₁ : ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x₁⟩⟩)).snd.down.as =
        R.toBase.app b x₁ := rfl
      have t₂ : ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨y₁⟩⟩)).snd.down.as =
        R.toBase.app b y₁ := rfl
      exact congrArg ULift.up (congrArg Discrete.mk (t₁.symm.trans (hB₁.trans t₂.symm)))
    have hiso : HEq (((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x₁⟩⟩)).iso.symm)
      (((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨y₁⟩⟩)).iso.symm) := by
      have q₁ : HEq ((F.app b x₁).iso) (((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x₁⟩⟩)).iso.symm) :=
        categoricalPullback_heq_of_eq (hF b x₁)
      have q₂ : HEq ((F.app b x₁).iso) ((F.app b y₁).iso) :=
        categoricalPullback_heq_of_eq hF₁
      have q₃ : HEq ((F.app b y₁).iso) (((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨y₁⟩⟩)).iso.symm) :=
        categoricalPullback_heq_of_eq (hF b y₁)
      exact (q₁.symm.trans q₂).trans q₃
    exact hinj b _ _ (categoricalPullback_eq_of_heq_symm hfst hsnd hiso)
  · -- existence of a preimage
    intro p y hxy
    exact hexist b p y hxy

end HodgeAtoms.Stack
