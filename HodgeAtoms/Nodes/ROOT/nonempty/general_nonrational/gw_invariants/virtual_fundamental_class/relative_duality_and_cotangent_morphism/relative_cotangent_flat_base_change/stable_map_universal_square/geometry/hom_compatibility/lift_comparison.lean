module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.ladder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.two_fibre_comparison
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {n : ℕ} {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {Mabs Babs : SchPseudofunctor.{0}}
  (p₀ : M₀ ⟶ prestableCurveStack n S)
  (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Mabs)
  (iB : prestableCurveStack n S ⟶ (Over.forget S).op.toPseudofunctor.comp Babs)
  (p : Mabs ⟶ Babs) (bCurve : Babs ⟶ markedCurveStack n)
  (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅ 𝟙 (prestableCurveStack n S))
  (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)

/-- The comparison of the curve of the image of `u` in the extended stack with the curve of `u`. -/
def liftCurveComparison {s : LocallyDiscrete (Over S)ᵒᵖ} (u : M₀.obj s) :
    (bCurve.app ⟨op s.as.unop.left⟩).toFunctor.obj
        ((p.app ⟨op s.as.unop.left⟩).toFunctor.obj ((iM.app s).toFunctor.obj u)) ⟶
      (p₀.app s).toFunctor.obj u :=
  (bCurve.app ⟨op s.as.unop.left⟩).toFunctor.map ((ip.hom.as.app s).toNatTrans.app u) ≫
    (ib.hom.as.app s).toNatTrans.app ((p₀.app s).toFunctor.obj u)

theorem liftCurveComparison_def {s : LocallyDiscrete (Over S)ᵒᵖ} (u : M₀.obj s) :
    liftCurveComparison p₀ iM iB p bCurve ib ip u =
      (bCurve.app ⟨op s.as.unop.left⟩).toFunctor.map ((ip.hom.as.app s).toNatTrans.app u) ≫
        (ib.hom.as.app s).toNatTrans.app ((p₀.app s).toFunctor.obj u) := by
  unfold liftCurveComparison
  rfl

/-- The comparison is natural in `u`. -/
theorem liftCurveComparison_naturality {s : LocallyDiscrete (Over S)ᵒᵖ} {u u' : M₀.obj s}
    (α : u ⟶ u') :
    (bCurve.app ⟨op s.as.unop.left⟩).toFunctor.map ((p.app ⟨op s.as.unop.left⟩).toFunctor.map
        ((iM.app s).toFunctor.map α)) ≫ liftCurveComparison p₀ iM iB p bCurve ib ip u' =
      liftCurveComparison p₀ iM iB p bCurve ib ip u ≫ (p₀.app s).toFunctor.map α := by
  have h1 : (p.app ⟨op s.as.unop.left⟩).toFunctor.map ((iM.app s).toFunctor.map α) ≫
      (ip.hom.as.app s).toNatTrans.app u' = (ip.hom.as.app s).toNatTrans.app u ≫
        (iB.app s).toFunctor.map ((p₀.app s).toFunctor.map α) :=
    (ip.hom.as.app s).toNatTrans.naturality α
  have h2 : (bCurve.app ⟨op s.as.unop.left⟩).toFunctor.map
      ((iB.app s).toFunctor.map ((p₀.app s).toFunctor.map α)) ≫
      (ib.hom.as.app s).toNatTrans.app ((p₀.app s).toFunctor.obj u') =
      (ib.hom.as.app s).toNatTrans.app ((p₀.app s).toFunctor.obj u) ≫
        (p₀.app s).toFunctor.map α :=
    (ib.hom.as.app s).toNatTrans.naturality ((p₀.app s).toFunctor.map α)
  rw [liftCurveComparison_def, liftCurveComparison_def]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (((bCurve.app ⟨op s.as.unop.left⟩).toFunctor.map_comp _ _).symm.trans
      ((congrArg (bCurve.app ⟨op s.as.unop.left⟩).toFunctor.map h1).trans
        ((bCurve.app ⟨op s.as.unop.left⟩).toFunctor.map_comp _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)

/-- The comparison is compatible with restriction. -/
theorem liftCurveComparison_restrict {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (u : M₀.obj s) :
    liftCurveComparison p₀ iM iB p bCurve ib ip ((M₀.map f).toFunctor.obj u) ≫
        (p₀.naturality f).hom.toNatTrans.app u =
      (bCurve.app ⟨op s'.as.unop.left⟩).toFunctor.map ((p.app ⟨op s'.as.unop.left⟩).toFunctor.map
          ((iM.naturality f).hom.toNatTrans.app u)) ≫
        ((bCurve.app ⟨op s'.as.unop.left⟩).toFunctor.map
            ((p.naturality f.as.unop.left.op.toLoc).hom.toNatTrans.app
              ((iM.app s).toFunctor.obj u)) ≫
          (bCurve.naturality f.as.unop.left.op.toLoc).hom.toNatTrans.app
            ((p.app ⟨op s.as.unop.left⟩).toFunctor.obj ((iM.app s).toFunctor.obj u))) ≫
        ((markedCurveStack.{0} n).map f.as.unop.left.op.toLoc).toFunctor.map
          (liftCurveComparison p₀ iM iB p bCurve ib ip u) := by
  have h1 : (ip.hom.as.app s').toNatTrans.app ((M₀.map f).toFunctor.obj u) ≫
      ((p₀ ≫ iB).naturality f).hom.toNatTrans.app u =
      ((iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p).naturality f).hom.toNatTrans.app u ≫
        (Babs.map f.as.unop.left.op.toLoc).toFunctor.map ((ip.hom.as.app s).toNatTrans.app u) :=
    congrArg (fun m => m.toNatTrans.app u) (ip.hom.as.naturality f)
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h1
  have h2 : (ib.hom.as.app s').toNatTrans.app
        (((prestableCurveStack n S).map f).toFunctor.obj ((p₀.app s).toFunctor.obj u)) ≫
      ((𝟙 (prestableCurveStack n S) : _ ⟶ _).naturality f).hom.toNatTrans.app
        ((p₀.app s).toFunctor.obj u) =
      ((iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve).naturality
        f).hom.toNatTrans.app ((p₀.app s).toFunctor.obj u) ≫
        ((markedCurveStack.{0} n).map f.as.unop.left.op.toLoc).toFunctor.map
          ((ib.hom.as.app s).toNatTrans.app ((p₀.app s).toFunctor.obj u)) :=
    congrArg (fun m => m.toNatTrans.app ((p₀.app s).toFunctor.obj u)) (ib.hom.as.naturality f)
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.id_naturality_hom_app] at h2
  rw [liftCurveComparison_def, liftCurveComparison_def]
  exact two_step_comparison_restrict
    (fB := (Babs.map f.as.unop.left.op.toLoc).toFunctor)
    (fK := ((markedCurveStack.{0} n).map f.as.unop.left.op.toLoc).toFunctor)
    (b := (bCurve.app ⟨op s.as.unop.left⟩).toFunctor)
    (b' := (bCurve.app ⟨op s'.as.unop.left⟩).toFunctor)
    (p' := (p.app ⟨op s'.as.unop.left⟩).toFunctor) (i' := (iB.app s').toFunctor)
    (fun x => (bCurve.naturality f.as.unop.left.op.toLoc).hom.toNatTrans.app x)
    (fun g => (bCurve.naturality f.as.unop.left.op.toLoc).hom.toNatTrans.naturality g)
    (fun w => (ib.hom.as.app s').toNatTrans.app w)
    (fun g => (ib.hom.as.app s').toNatTrans.naturality g)
    _ _ _ ((iB.naturality f).hom.toNatTrans.app ((p₀.app s).toFunctor.obj u)) _ _ _ h1
    ((Category.comp_id _).symm.trans (h2.trans (Category.assoc _ _ _)))

/-- The naturality comparison of a composite transformation, written through its two factors, is
natural in the object. -/
theorem fibreComparison_naturality {K : SchPseudofunctor.{0}} (b : Babs ⟶ K)
    {W W' : LocallyDiscrete Scheme.{0}ᵒᵖ} (ψ : W ⟶ W') {x x' : Mabs.obj W} (g : x ⟶ x') :
    (b.app W').toFunctor.map ((p.app W').toFunctor.map ((Mabs.map ψ).toFunctor.map g)) ≫
        (b.app W').toFunctor.map ((p.naturality ψ).hom.toNatTrans.app x') ≫
          (b.naturality ψ).hom.toNatTrans.app ((p.app W).toFunctor.obj x') =
      ((b.app W').toFunctor.map ((p.naturality ψ).hom.toNatTrans.app x) ≫
          (b.naturality ψ).hom.toNatTrans.app ((p.app W).toFunctor.obj x)) ≫
        (K.map ψ).toFunctor.map
          ((b.app W).toFunctor.map ((p.app W).toFunctor.map g)) := by
  have h := ((p ≫ b).naturality ψ).hom.toNatTrans.naturality g
  have h1 := Pseudofunctor.StrongTrans.comp_naturality_hom_app p b ψ x
  have h2 := Pseudofunctor.StrongTrans.comp_naturality_hom_app p b ψ x'
  exact (congrArg (_ ≫ ·) h2.symm).trans (h.trans (congrArg (· ≫ _) h1))

/-- The comparison attached to a lift is compatible with restriction, for pseudofunctors on schemes
and an arbitrary target `K`. -/
theorem lift_comparison_restrict_scheme {K : SchPseudofunctor.{0}} (b : Babs ⟶ K)
    {W W' : LocallyDiscrete Scheme.{0}ᵒᵖ} (ψ : W ⟶ W')
    {iu : Mabs.obj W} {iu' : Mabs.obj W'} {k : K.obj W} {k' : K.obj W'}
    (iMn : iu' ≅ (Mabs.map ψ).toFunctor.obj iu) (p₀n : k' ⟶ (K.map ψ).toFunctor.obj k)
    (Θ : (b.app W).toFunctor.obj ((p.app W).toFunctor.obj iu) ⟶ k)
    (Θ' : (b.app W').toFunctor.obj ((p.app W').toFunctor.obj iu') ⟶ k')
    (hΘ : Θ' ≫ p₀n = (b.app W').toFunctor.map ((p.app W').toFunctor.map iMn.hom) ≫
      ((b.app W').toFunctor.map ((p.naturality ψ).hom.toNatTrans.app iu) ≫
        (b.naturality ψ).hom.toNatTrans.app ((p.app W).toFunctor.obj iu)) ≫
        (K.map ψ).toFunctor.map Θ)
    {X : K.obj W} {X' : K.obj W'} {y : Mabs.obj W} {y' : Mabs.obj W'}
    (q : X ⟶ (b.app W).toFunctor.obj ((p.app W).toFunctor.obj y))
    (q' : X' ⟶ (b.app W').toFunctor.obj ((p.app W').toFunctor.obj y'))
    (μ : y' ≅ (Mabs.map ψ).toFunctor.obj y) (m : X' ⟶ (K.map ψ).toFunctor.obj X)
    (hq : q' ≫ (b.app W').toFunctor.map ((p.app W').toFunctor.map μ.hom) ≫
      (b.app W').toFunctor.map ((p.naturality ψ).hom.toNatTrans.app y) ≫
        (b.naturality ψ).hom.toNatTrans.app ((p.app W).toFunctor.obj y) =
      m ≫ (K.map ψ).toFunctor.map q)
    (e : iu ≅ y) (e' : iu' ≅ y')
    (he : e'.hom ≫ μ.hom = iMn.hom ≫ (Mabs.map ψ).toFunctor.map e.hom) :
    (q' ≫ (b.app W').toFunctor.map ((p.app W').toFunctor.map e'.inv) ≫ Θ') ≫ p₀n =
      m ≫ (K.map ψ).toFunctor.map
        (q ≫ (b.app W).toFunctor.map ((p.app W).toFunctor.map e.inv) ≫ Θ) :=
  lift_comparison_restrict (fE := (Mabs.map ψ).toFunctor) (fK := (K.map ψ).toFunctor)
    (c := (p.app W).toFunctor ⋙ (b.app W).toFunctor)
    (c' := (p.app W').toFunctor ⋙ (b.app W').toFunctor)
    (fun x => (b.app W').toFunctor.map ((p.naturality ψ).hom.toNatTrans.app x) ≫
      (b.naturality ψ).hom.toNatTrans.app ((p.app W).toFunctor.obj x))
    (fun g => fibreComparison_naturality p b ψ g) iMn p₀n Θ Θ' hΘ q q' μ m hq e e' he

variable {T : Scheme.{0}} (t : (schemeStack T).toSchPseudofunctor ⟶ Babs)

/-- The comparison of the restriction along `a : W ⟶ T` of the family of `t` with the curve of an
object `(y, w)` of the 2-fibre product over `W`, where `w` is the point `a`. -/
def fibreCurveComparison {W : Scheme.{0}} (a : W ⟶ T)
    (x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd) :
    ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj
        (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀) ⟶
      (bCurve.app ⟨op W⟩).toFunctor.obj ((p.app ⟨op W⟩).toFunctor.obj z.fst) :=
  ((t ≫ bCurve).naturality a.op.toLoc).inv.toNatTrans.app x₀ ≫
    ((t ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom h) ≫
      (bCurve.app ⟨op W⟩).toFunctor.map z.iso.inv

theorem fibreCurveComparison_def {W : Scheme.{0}} (a : W ⟶ T)
    (x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd) :
    fibreCurveComparison p bCurve t a x₀ z h =
      ((t ≫ bCurve).naturality a.op.toLoc).inv.toNatTrans.app x₀ ≫
        ((t ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom h) ≫
          (bCurve.app ⟨op W⟩).toFunctor.map z.iso.inv := by
  unfold fibreCurveComparison
  rfl

/-- The comparison attached to an object of a 2-fibre product of pseudofunctors on schemes is
compatible with restriction, for an arbitrary target `K`. -/
theorem twoFibre_comparison_restrict_scheme {D K : SchPseudofunctor.{0}} (t : D ⟶ Babs)
    (b : Babs ⟶ K) (hsub : ∀ (W : Scheme.{0}) (x y : D.obj ⟨op W⟩), Subsingleton (x ⟶ y))
    {T W W' : Scheme.{0}} (ψ : W' ⟶ W) (a : W ⟶ T) (a' : W' ⟶ T)
    (e : a.op.toLoc ≫ ψ.op.toLoc = a'.op.toLoc) (x₀ : D.obj ⟨op T⟩)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : (D.map a.op.toLoc).toFunctor.obj x₀ ⟶ z.snd)
    (z' : CategoricalPullback (p.app ⟨op W'⟩).toFunctor (t.app ⟨op W'⟩).toFunctor)
    (h' : (D.map a'.op.toLoc).toFunctor.obj x₀ ⟶ z'.snd)
    (l : z' ≅ (TauCeti.Stack.twoFiberProduct.map p t ψ.op).obj z) :
    (((t ≫ b).naturality a'.op.toLoc).inv.toNatTrans.app x₀ ≫
        ((t ≫ b).app ⟨op W'⟩).toFunctor.map h' ≫
          (b.app ⟨op W'⟩).toFunctor.map z'.iso.inv) ≫
      (b.app ⟨op W'⟩).toFunctor.map ((p.app ⟨op W'⟩).toFunctor.map l.hom.fst) ≫
        (b.app ⟨op W'⟩).toFunctor.map ((p.naturality ψ.op.toLoc).hom.toNatTrans.app z.fst) ≫
          (b.naturality ψ.op.toLoc).hom.toNatTrans.app ((p.app ⟨op W⟩).toFunctor.obj z.fst) =
      (K.mapComp' a.op.toLoc ψ.op.toLoc a'.op.toLoc e).hom.toNatTrans.app
          (((t ≫ b).app ⟨op T⟩).toFunctor.obj x₀) ≫
        (K.map ψ.op.toLoc).toFunctor.map
          (((t ≫ b).naturality a.op.toLoc).inv.toNatTrans.app x₀ ≫
            ((t ≫ b).app ⟨op W⟩).toFunctor.map h ≫
              (b.app ⟨op W⟩).toFunctor.map z.iso.inv) :=
  twoFibre_comparison_restrict p t b hsub ψ a a' e x₀ z h z' h' l

/-- The comparison attached to an object of the 2-fibre product is compatible with restriction. -/
theorem fibreCurveComparison_restrict {W W' : Scheme.{0}} (ψ : W' ⟶ W) (a : W ⟶ T) (a' : W' ⟶ T)
    (e : a.op.toLoc ≫ ψ.op.toLoc = a'.op.toLoc)
    (x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (z' : CategoricalPullback (p.app ⟨op W'⟩).toFunctor (t.app ⟨op W'⟩).toFunctor)
    (h' : ((schemeStack T).toSchPseudofunctor.map a'.op.toLoc).toFunctor.obj x₀ = z'.snd)
    (l : z' ≅ (TauCeti.Stack.twoFiberProduct.map p t ψ.op).obj z) :
    fibreCurveComparison p bCurve t a' x₀ z' h' ≫
        (bCurve.app ⟨op W'⟩).toFunctor.map ((p.app ⟨op W'⟩).toFunctor.map l.hom.fst) ≫
          (bCurve.app ⟨op W'⟩).toFunctor.map
            ((p.naturality ψ.op.toLoc).hom.toNatTrans.app z.fst) ≫
          (bCurve.naturality ψ.op.toLoc).hom.toNatTrans.app
            ((p.app ⟨op W⟩).toFunctor.obj z.fst) =
      ((markedCurveStack.{0} n).mapComp' a.op.toLoc ψ.op.toLoc a'.op.toLoc
          e).hom.toNatTrans.app (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀) ≫
        ((markedCurveStack.{0} n).map ψ.op.toLoc).toFunctor.map
          (fibreCurveComparison p bCurve t a x₀ z h) := by
  rw [fibreCurveComparison_def, fibreCurveComparison_def]
  exact twoFibre_comparison_restrict_scheme p t bCurve
    (fun W x y => ⟨schemeStack_hom_subsingleton _ x y⟩) ψ a a' e x₀ z (eqToHom h) z' (eqToHom h') l

/-- The comparison of the restriction along `a` of the family of `t` with the curve of a lift `u` is
compatible with restriction. -/
theorem liftFibreComparison_restrict {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (a : s.as.unop.left ⟶ T) (a' : s'.as.unop.left ⟶ T)
    (e : a.op.toLoc ≫ f.as.unop.left.op.toLoc = a'.op.toLoc)
    (x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩)
    (z : CategoricalPullback (p.app ⟨op s.as.unop.left⟩).toFunctor
      (t.app ⟨op s.as.unop.left⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (z' : CategoricalPullback (p.app ⟨op s'.as.unop.left⟩).toFunctor
      (t.app ⟨op s'.as.unop.left⟩).toFunctor)
    (h' : ((schemeStack T).toSchPseudofunctor.map a'.op.toLoc).toFunctor.obj x₀ = z'.snd)
    (l : z' ≅ (TauCeti.Stack.twoFiberProduct.map p t f.as.unop.left.op).obj z)
    (u : M₀.obj s) (ε : (iM.app s).toFunctor.obj u ≅ z.fst)
    (ε' : (iM.app s').toFunctor.obj ((M₀.map f).toFunctor.obj u) ≅ z'.fst)
    (hε : ε'.hom ≫ l.hom.fst = (iM.naturality f).hom.toNatTrans.app u ≫
      (Mabs.map f.as.unop.left.op.toLoc).toFunctor.map ε.hom) :
    (fibreCurveComparison p bCurve t a' x₀ z' h' ≫
        (bCurve.app ⟨op s'.as.unop.left⟩).toFunctor.map
          ((p.app ⟨op s'.as.unop.left⟩).toFunctor.map ε'.inv) ≫
          liftCurveComparison p₀ iM iB p bCurve ib ip ((M₀.map f).toFunctor.obj u)) ≫
        (p₀.naturality f).hom.toNatTrans.app u =
      ((markedCurveStack.{0} n).mapComp' a.op.toLoc f.as.unop.left.op.toLoc a'.op.toLoc
          e).hom.toNatTrans.app (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀) ≫
        ((markedCurveStack.{0} n).map f.as.unop.left.op.toLoc).toFunctor.map
          (fibreCurveComparison p bCurve t a x₀ z h ≫
            (bCurve.app ⟨op s.as.unop.left⟩).toFunctor.map
              ((p.app ⟨op s.as.unop.left⟩).toFunctor.map ε.inv) ≫
              liftCurveComparison p₀ iM iB p bCurve ib ip u) :=
  lift_comparison_restrict_scheme p bCurve f.as.unop.left.op.toLoc
    ((Cat.Hom.toNatIso (iM.naturality f)).app u) ((p₀.naturality f).hom.toNatTrans.app u)
    (liftCurveComparison p₀ iM iB p bCurve ib ip u)
    (liftCurveComparison p₀ iM iB p bCurve ib ip ((M₀.map f).toFunctor.obj u))
    (liftCurveComparison_restrict p₀ iM iB p bCurve ib ip f u)
    (fibreCurveComparison p bCurve t a x₀ z h) (fibreCurveComparison p bCurve t a' x₀ z' h')
    ((CategoricalPullback.π₁ _ _).mapIso l) _
    (fibreCurveComparison_restrict p bCurve t f.as.unop.left a a' e x₀ z h z' h' l) ε ε' hε

end HodgeAtoms.Stack
