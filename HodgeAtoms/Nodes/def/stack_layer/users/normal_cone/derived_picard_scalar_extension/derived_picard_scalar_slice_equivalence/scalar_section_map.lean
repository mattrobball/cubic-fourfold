module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_generators
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.id
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.isomorphic_of_pure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidalOfTensor

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe i t u v w u' v'

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}

set_option quotPrecheck false in
local notation "pur" => (multiplicativeScalarRestrictionSection R).toFunctor
set_option quotPrecheck false in
local notation "scal[" b ", " s "]" =>
  (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
      (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
    (Grothendieck.ι (scalarMonoids R) b).map
      (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s))

variable {I : Cᵒᵖ → Type i} {push : ∀ {b c : Cᵒᵖ}, (b ⟶ c) → I c → I b}
  {P Q L : PicardStackDiagram.{_, _, u', v'} (Grothendieck (scalarMonoids R))}
  {hP : P.Transition} {hQ : Q.Transition} {hL : L.Transition}

set_option quotPrecheck false in
local notation "fib[" f ", " b "]" => ((f).toStrongTrans.app
  ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩).toFunctor

/-- The identity acts trivially on sections. -/
theorem ScalarGenerators.map_id (A : ScalarGenerators R I (@push) P hP) {b : Cᵒᵖ} {j : I b}
    {x : P.diagram.obj ⟨(pur).obj b⟩} (p : A.sec b j x) : A.map (𝟙 x) p = p := by
  have e : (scal[b, (1 : R.obj b)]) = 𝟙 _ := (Grothendieck.ι (scalarMonoids R) b).map_id _
  have h := A.gen_one b 1 rfl e x p
  rw [← h, ← A.map_comp, Category.comp_id]

/-- A map from the sections of a diagram to the sections of the images of its objects under a
morphism of diagrams, compatible with morphisms, restriction, tensor products and the generators
of the translates by scalars. -/
@[blueprint "scalar_section_map"]
structure ScalarSectionMap (A : ScalarGenerators R I (@push) P hP)
    (B : ScalarGenerators R I (@push) Q hQ) (a : P.Hom Q hP hQ) where
  /-- The image of a section. -/
  val {b : Cᵒᵖ} {j : I b} (x : P.diagram.obj ⟨(pur).obj b⟩) : A.sec b j x → B.sec b j ((fib[a, b]).obj x)
  map_val {b : Cᵒᵖ} {j : I b} {x y : P.diagram.obj ⟨(pur).obj b⟩} (f : x ⟶ y) (p : A.sec b j x) :
    B.map ((fib[a, b]).map f) (val x p) = val y (A.map f p)
  res_val {b c : Cᵒᵖ} (g : b ⟶ c) {j : I c} (x : P.diagram.obj ⟨(pur).obj b⟩)
    (p : A.sec b (push g j) x) :
    B.map ((a.toStrongTrans.naturality ((pur).map g).toLoc).hom.toNatTrans.app x)
      (val _ (A.res g x p)) = B.res g ((fib[a, b]).obj x) (val x p)
  ten_val {b : Cᵒᵖ} {j : I b} (x y : P.diagram.obj ⟨(pur).obj b⟩) (p : A.sec b j x)
    (p' : A.sec b j y) :
    letI := P.monoidal ⟨(pur).obj b⟩
    letI := Q.monoidal ⟨(pur).obj b⟩
    B.map (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (fib[a, b])
      (a.braided ⟨(pur).obj b⟩).toMonoidal.toLaxMonoidal x y) (B.ten (val x p) (val y p')) =
      val (x ⊗ y) (A.ten p p')
  gen_val (b : Cᵒᵖ) (s : R.obj b) {j : I b} (x : P.diagram.obj ⟨(pur).obj b⟩) (p : A.sec b j x) :
    B.map ((a.toStrongTrans.naturality (scal[b, s]).toLoc).hom.toNatTrans.app x)
      (val _ (A.gen b s x p)) = B.gen b s _ (val x p)

private theorem id_naturality_app {B : Type*} [Category* B]
    (P : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}) {X Y : LocallyDiscrete B} (f : X ⟶ Y)
    (x : P.obj X) :
    ((Pseudofunctor.StrongTrans.id P).naturality f).hom.toNatTrans.app x = 𝟙 _ := by
  have h : ((Pseudofunctor.StrongTrans.id P).naturality f).hom.toNatTrans.app x =
      𝟙 ((P.map f).toFunctor.obj x) ≫ 𝟙 ((P.map f).toFunctor.obj x) := rfl
  exact h.trans (Category.comp_id _)

/-- The identity morphism with the identity on sections. -/
def ScalarSectionMap.id (A : ScalarGenerators R I (@push) P hP) :
    ScalarSectionMap A A (PicardStackMorphism.id : P.Hom P hP hP) where
  val _ p := p
  map_val _ _ := rfl
  res_val {b c} g j x p :=
    (congrArg (fun f => A.map f (A.res g x p)) (id_naturality_app P.diagram _ x)).trans
      (A.map_id _)
  ten_val x y p p' := A.map_id _
  gen_val b s {j} x p :=
    (congrArg (fun f => A.map f (A.gen b s x p)) (id_naturality_app P.diagram _ x)).trans
      (A.map_id _)

variable {A : ScalarGenerators R I (@push) P hP}
  {B : ScalarGenerators R I (@push) Q hQ} {D : ScalarGenerators R I (@push) L hL}

/-- The composite of two morphisms with the composite of their maps on sections. -/
def ScalarSectionMap.comp {a : P.Hom Q hP hQ} {c : Q.Hom L hQ hL} (q : ScalarSectionMap A B a)
    (r : ScalarSectionMap B D c) : ScalarSectionMap A D (a.comp c) where
  val x p := r.val _ (q.val x p)
  map_val f p := (r.map_val _ _).trans (congrArg (r.val _) (q.map_val f p))
  res_val {b b'} g j x p := by
    refine (congrArg (fun f => D.map f _)
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app a.toStrongTrans c.toStrongTrans _ x)).trans ?_
    refine (D.map_comp _ _ _).trans ((congrArg (D.map _) ((r.map_val _ _).trans
      (congrArg (r.val _) (q.res_val g x p)))).trans (r.res_val g _ _))
  ten_val {b j} x y p p' := by
    letI := P.monoidal ⟨(pur).obj b⟩
    letI := Q.monoidal ⟨(pur).obj b⟩
    letI := L.monoidal ⟨(pur).obj b⟩
    letI := P.symmetric ⟨(pur).obj b⟩
    letI := Q.symmetric ⟨(pur).obj b⟩
    letI := L.symmetric ⟨(pur).obj b⟩
    letI := a.braided ⟨(pur).obj b⟩
    letI := c.braided ⟨(pur).obj b⟩
    refine (congrArg (fun f => D.map f (D.ten (r.val _ (q.val x p)) (r.val _ (q.val y p'))))
      (Functor.LaxMonoidal.comp_μ (fib[a, b]) (fib[c, b]) x y)).trans ?_
    exact (D.map_comp _ _ _).trans ((congrArg (D.map _) (r.ten_val _ _ _ _)).trans
      ((r.map_val _ _).trans (congrArg (r.val _) (q.ten_val x y p p'))))
  gen_val b s {j} x p := by
    refine (congrArg (fun f => D.map f _)
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app a.toStrongTrans c.toStrongTrans _ x)).trans ?_
    refine (D.map_comp _ _ _).trans ((congrArg (D.map _) ((r.map_val _ _).trans
      (congrArg (r.val _) (q.gen_val b s x p)))).trans (r.gen_val b s _ _))

@[simp] theorem ScalarSectionMap.id_val (A : ScalarGenerators R I (@push) P hP) {b : Cᵒᵖ}
    {j : I b} (x : P.diagram.obj ⟨(pur).obj b⟩) (p : A.sec b j x) :
    (ScalarSectionMap.id A).val x p = p := by rfl

theorem ScalarSectionMap.comp_val {a : P.Hom Q hP hQ} {c : Q.Hom L hQ hL}
    (q : ScalarSectionMap A B a) (r : ScalarSectionMap B D c) {b : Cᵒᵖ} {j : I b}
    (x : P.diagram.obj ⟨(pur).obj b⟩) (p : A.sec b j x) :
    (q.comp r).val x p = r.val _ (q.val x p) := by rfl

/-- Two morphisms with maps on sections are isomorphic when their values on objects are isomorphic
by isomorphisms carrying one map to the other, if morphisms out of the values are determined by
the images of sections. -/
@[blueprint "scalar_isomorphic_of_section_map"]
theorem isIsomorphic_of_sectionMap {a a' : P.Hom Q hP hQ} (q : ScalarSectionMap A B a)
    (q' : ScalarSectionMap A B a')
    (res_surj : ∀ {b c : Cᵒᵖ} (g : b ⟶ c) (j : I c) (x : P.diagram.obj ⟨(pur).obj b⟩),
      Function.Surjective (A.res g (j := j) x))
    (hom_ext : ∀ (b : Cᵒᵖ) (x : P.diagram.obj ⟨(pur).obj b⟩)
      {y : Q.diagram.obj ⟨(pur).obj b⟩} (f g : (fib[a, b]).obj x ⟶ y),
      (∀ (j : I b) (p : A.sec b j x), B.map f (q.val x p) = B.map g (q.val x p)) → f = g)
    (gen_ext : ∀ (b : Cᵒᵖ) (s : R.obj b) (x : P.diagram.obj ⟨(pur).obj b⟩)
      {y : Q.diagram.obj ⟨(pur).obj b⟩}
      (f g : (fib[a, b]).obj ((P.diagram.map (scal[b, s]).toLoc).toFunctor.obj x) ⟶ y),
      (∀ (j : I b) (p : A.sec b j x), B.map f (q.val _ (A.gen b s x p)) =
        B.map g (q.val _ (A.gen b s x p))) → f = g)
    (ten_ext : ∀ (b : Cᵒᵖ) (x y : P.diagram.obj ⟨(pur).obj b⟩) {z : Q.diagram.obj ⟨(pur).obj b⟩},
      letI := Q.monoidal ⟨(pur).obj b⟩
      ∀ (f g : (fib[a, b]).obj x ⊗ (fib[a, b]).obj y ⟶ z),
      (∀ (j : I b) (p : A.sec b j x) (p' : A.sec b j y),
        B.map f (B.ten (q.val x p) (q.val y p')) =
          B.map g (B.ten (q.val x p) (q.val y p'))) → f = g)
    (hE : ∀ (b : Cᵒᵖ) (x : P.diagram.obj ⟨(pur).obj b⟩), ∃ E : (fib[a, b]).obj x ≅ (fib[a', b]).obj x,
      ∀ (j : I b) (p : A.sec b j x), B.map E.hom (q.val x p) = q'.val x p) :
    a.IsIsomorphic a' := by
  choose E hE using hE
  let e₀ : ∀ b : Cᵒᵖ, fib[a, b] ≅ fib[a', b] := fun b => NatIso.ofComponents (E b) (fun {x y} f =>
    hom_ext b x _ _ fun j p => (B.map_comp _ _ _).trans
      ((congrArg (B.map _) (q.map_val f p)).trans ((hE b y j _).trans
        ((q'.map_val f p).symm.trans ((congrArg (B.map _) (hE b x j p)).symm.trans
          (B.map_comp _ _ _).symm)))))
  have he₀ : ∀ b x, (e₀ b).hom.app x = (E b x).hom := fun _ _ => rfl
  refine isIsomorphic_of_pure R a a'
    { app := fun X => (Cat.Hom.isoMk (e₀ X.as)).hom
      naturality := fun {X Y} g => ?_ } (fun X => ?_) (fun X => ?_) (fun b s x => ?_)
  · apply Cat.Hom₂.ext
    ext x
    have goal : (E Y.as ((P.diagram.map ((pur).map g.as).toLoc).toFunctor.obj x)).hom ≫
        (a'.toStrongTrans.naturality ((pur).map g.as).toLoc).hom.toNatTrans.app x =
        (a.toStrongTrans.naturality ((pur).map g.as).toLoc).hom.toNatTrans.app x ≫
          (Q.diagram.map ((pur).map g.as).toLoc).toFunctor.map (E X.as x).hom := by
      refine hom_ext Y.as _ _ _ fun j p' => ?_
      obtain ⟨p, rfl⟩ := res_surj g.as j x p'
      exact (B.map_comp _ _ _).trans ((congrArg (B.map _) (hE _ _ j _)).trans
        ((q'.res_val g.as x p).trans ((congrArg (B.res g.as _) (hE _ x _ p)).symm.trans
          ((B.map_res g.as _ _).symm.trans ((congrArg (B.map _) (q.res_val g.as x p)).symm.trans
            (B.map_comp _ _ _).symm)))))
    exact goal
  · exact (inferInstance : IsIso (Cat.Hom.isoMk (e₀ X.as)).hom)
  · letI := P.monoidal ⟨(pur).obj X.as⟩
    letI := Q.monoidal ⟨(pur).obj X.as⟩
    letI := P.symmetric ⟨(pur).obj X.as⟩
    letI := Q.symmetric ⟨(pur).obj X.as⟩
    letI := a.braided ⟨(pur).obj X.as⟩
    letI := a'.braided ⟨(pur).obj X.as⟩
    exact Stacks.CategoryTheory.NatTrans.isMonoidal_of_tensor (e₀ X.as).hom fun x y => ten_ext X.as x y _ _ fun j p p' =>
      (B.map_comp _ _ _).trans ((congrArg (B.map _) (q.ten_val x y p p')).trans
        ((hE _ _ j _).trans ((q'.ten_val x y p p').symm.trans ((congrArg (B.map _)
          ((B.map_ten _ _ _ _).trans (congrArg₂ B.ten (hE _ x j p) (hE _ y j p')))).symm.trans
            (B.map_comp _ _ _).symm))))
  · exact gen_ext b s x _ _ fun j p => (B.map_comp _ _ _).trans
      ((congrArg (B.map _) (hE _ _ j _)).trans ((q'.gen_val b s x p).trans
        ((congrArg (B.gen b s _) (hE b x j p)).symm.trans ((B.map_gen b s _ _).symm.trans
          ((congrArg (B.map _) (q.gen_val b s x p)).symm.trans (B.map_comp _ _ _).symm)))))

end HodgeAtoms.Stack
