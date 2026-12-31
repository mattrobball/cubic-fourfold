module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_cartesian_sieve_covering
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fiber_descent
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

public section

open CategoryTheory Opposite Pseudofunctor
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u

/-- Fiber components descend uniquely after the base arrow has descended. -/
@[blueprint "total_stack_fiber_morphism_descent"]
theorem totalStack_fiberMorphismDescent {C : Type uc} [Category.{vc, uc} C]
    (K : GrothendieckTopology C)
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    (hP : P.IsPrestack ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K))
    {S : C} (R : Sieve S) (hR : R ∈ K S)
    (E E' : (totalStack P).obj ⟨op S⟩)
    (φ : ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E ⟶
      ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E')
    (a : E.base ⟶ E'.base)
    (ha : ∀ f : R.arrows.category,
      (X.map f.obj.hom.op.toLoc).toFunctor.map a = (φ.hom f).base) :
    ∃! m : E ⟶ E',
      m.base = a ∧
        ∀ f : R.arrows.category,
          ((totalStack P).map f.obj.hom.op.toLoc).toFunctor.map m = φ.hom f := by
  classical
  let Y : X.CoGrothendieck := ⟨S, E.base⟩
  let M : ↑(P.obj ⟨op Y⟩) := E.fiber
  let N : ↑(P.obj ⟨op Y⟩) :=
    (P.map ((ι X S).map a).op.toLoc).toFunctor.obj E'.fiber
  let Xcov : R.arrows.category → X.CoGrothendieck :=
    fun f => Pseudofunctor.CoGrothendieck.domainCartesianLift E.base f.obj.hom
  let fcov : ∀ f : R.arrows.category, Xcov f ⟶ Y :=
    fun f => cartesianLift (F := X) E.base f.obj.hom
  have hCover : Sieve.generate (Presieve.ofArrows Xcov fcov) ∈
      ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K) Y :=
    totalStack_cartesianSieveCovering K X R hR E.base
  let T : ∀ f : R.arrows.category,
      (P.map ((ι X f.obj.left).map (φ.hom f).base).op.toLoc).toFunctor.obj
          ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber)
        ⟶
        (P.map ((ι X f.obj.left).map
          ((X.map f.obj.hom.op.toLoc).toFunctor.map a)).op.toLoc).toFunctor.obj
          ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber) :=
    fun f => eqToHom (congrArg (fun u =>
      (P.map ((ι X f.obj.left).map u).op.toLoc).toFunctor.obj
        ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber)) (ha f).symm)
  let I : ∀ f : R.arrows.category,
      (P.map (fcov f).op.toLoc).toFunctor.obj N ≅
        (P.map ((ι X f.obj.left).map
          ((X.map f.obj.hom.op.toLoc).toFunctor.map a)).op.toLoc).toFunctor.obj
          ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber) :=
    fun f => (pbComp (fcov f) ((ι X S).map a) E'.fiber).symm.trans
      ((eqToIso (congrArg (fun w => (P.map w.op.toLoc).toFunctor.obj E'.fiber)
        (cartesianLift_comp_ι_map f.obj.hom a))).trans
        (pbComp ((ι X f.obj.left).map
          ((X.map f.obj.hom.op.toLoc).toFunctor.map a))
          (cartesianLift (F := X) E'.base f.obj.hom) E'.fiber))
  let s : ∀ f : R.arrows.category,
      (P.map (fcov f).op.toLoc).toFunctor.obj M ⟶
        (P.map (fcov f).op.toLoc).toFunctor.obj N :=
    fun f => (φ.hom f).fiber ≫ (T f ≫ (I f).inv)
  have hex : ∃! μ : M ⟶ N,
      ∀ f : R.arrows.category,
        (P.map (fcov f).op.toLoc).toFunctor.map μ = s f :=
    totalStack_fiberDescent K X P hP R hR E E' φ a ha hCover
  let μ : M ⟶ N := Classical.choose hex.exists
  have hμ : ∀ f : R.arrows.category,
      (P.map (fcov f).op.toLoc).toFunctor.map μ = s f := Classical.choose_spec hex.exists
  have hμuniq : ∀ μ' : M ⟶ N,
      (∀ f : R.arrows.category,
        (P.map (fcov f).op.toLoc).toFunctor.map μ' = s f) → μ' = μ := fun μ' h' =>
    hex.unique h' hμ
  let m : E ⟶ E' := ⟨a, μ⟩
  refine ⟨m, ?_, ?_⟩
  · constructor
    · rfl
    · intro f
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (ha f) ?_
      have hFiber : (((totalStack P).map f.obj.hom.op.toLoc).toFunctor.map m).fiber =
          (P.map (fcov f).op.toLoc).toFunctor.map μ ≫ (I f).hom := rfl
      rw [hFiber, hμ f]
      have hs : s f = (φ.hom f).fiber ≫ (T f ≫ (I f).inv) := rfl
      calc ((φ.hom f).fiber ≫ T f ≫ (I f).inv) ≫ (I f).hom
          = (φ.hom f).fiber ≫ ((T f ≫ (I f).inv) ≫ (I f).hom) :=
            Category.assoc _ _ _
        _ = (φ.hom f).fiber ≫ (T f ≫ ((I f).inv ≫ (I f).hom)) :=
            congrArg ((φ.hom f).fiber ≫ ·) (Category.assoc _ _ _)
        _ = (φ.hom f).fiber ≫ (T f ≫ 𝟙 _) :=
            congrArg (fun x => (φ.hom f).fiber ≫ (T f ≫ x)) (Iso.inv_hom_id (I f))
        _ = (φ.hom f).fiber ≫ T f :=
            congrArg ((φ.hom f).fiber ≫ ·) (Category.comp_id _)
  · intro m' hm'
    obtain ⟨hm'base, hm'restr⟩ := hm'
    obtain ⟨b', fib'⟩ := m'
    simp only at hm'base hm'restr
    cases hm'base
    have hfib : ∀ f : R.arrows.category,
        (P.map (fcov f).op.toLoc).toFunctor.map fib' = s f := by
      intro f
      have hfib' : (((totalStack P).map f.obj.hom.op.toLoc).toFunctor.map ⟨a, fib'⟩).fiber =
          (P.map (fcov f).op.toLoc).toFunctor.map fib' ≫ (I f).hom := rfl
      have hrestr := hm'restr f
      obtain ⟨hb, hfib2⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hrestr
      have h1 : (P.map (fcov f).op.toLoc).toFunctor.map fib' ≫ (I f).hom =
          (φ.hom f).fiber ≫ eqToHom (hb ▸ rfl) :=
        hfib'.symm.trans hfib2
      have hs' : s f = (φ.hom f).fiber ≫ (T f ≫ (I f).inv) := rfl
      have e2 : (φ.hom f).fiber ≫ (T f ≫ (I f).inv) =
          ((φ.hom f).fiber ≫ eqToHom (hb ▸ rfl)) ≫ (I f).inv :=
        (Category.assoc _ _ _).symm
      have e3 : ((φ.hom f).fiber ≫ eqToHom (hb ▸ rfl)) ≫ (I f).inv =
          ((P.map (fcov f).op.toLoc).toFunctor.map fib' ≫ (I f).hom) ≫ (I f).inv :=
        congrArg (fun x => x ≫ (I f).inv) h1.symm
      have e4 : ((P.map (fcov f).op.toLoc).toFunctor.map fib' ≫ (I f).hom) ≫ (I f).inv =
          (P.map (fcov f).op.toLoc).toFunctor.map fib' ≫ ((I f).hom ≫ (I f).inv) :=
        Category.assoc _ _ _
      have e5 : (P.map (fcov f).op.toLoc).toFunctor.map fib' ≫ ((I f).hom ≫ (I f).inv) =
          (P.map (fcov f).op.toLoc).toFunctor.map fib' ≫
            𝟙 ((P.map (fcov f).op.toLoc).toFunctor.obj N) :=
        congrArg (fun x => (P.map (fcov f).op.toLoc).toFunctor.map fib' ≫ x)
          (Iso.hom_inv_id (I f))
      have e6 : (P.map (fcov f).op.toLoc).toFunctor.map fib' ≫
            𝟙 ((P.map (fcov f).op.toLoc).toFunctor.obj N) =
          (P.map (fcov f).op.toLoc).toFunctor.map fib' :=
        Category.comp_id _
      exact (hs'.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))).symm
    have hfibEqμ : fib' = μ := hμuniq fib' hfib
    subst hfibEqμ
    rfl

end HodgeAtoms.Stack
