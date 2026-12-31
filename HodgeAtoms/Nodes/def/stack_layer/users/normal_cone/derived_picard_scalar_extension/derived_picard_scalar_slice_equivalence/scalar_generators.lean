module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_lift
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidalOfTensor

public section

set_option linter.style.haveILetI false

universe u v w u' v' i t

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

open scoped MonoidalCategory

variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{w})

set_option quotPrecheck false in
local notation "pur" => (multiplicativeScalarRestrictionSection R).toFunctor
set_option quotPrecheck false in
local notation "scal[" b ", " s "]" =>
  (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
      (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
    (Grothendieck.ι (scalarMonoids R) b).map
      (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s))

/-- Sections of the objects of a diagram over the scalar category, with semilinear generator
maps for the scalars. -/
@[blueprint "scalar_generators"]
structure ScalarGenerators (I : Cᵒᵖ → Type i) (push : ∀ {b c : Cᵒᵖ}, (b ⟶ c) → I c → I b)
    (P : PicardStackDiagram.{_, _, u', v'} (Grothendieck (scalarMonoids R)))
    (hP : P.Transition) where
  /-- The sections of an object of the fibre over `b`, at an index. -/
  sec (b : Cᵒᵖ) (j : I b) : P.diagram.obj ⟨(pur).obj b⟩ → Type t
  /-- The action of a morphism on sections. -/
  map {b : Cᵒᵖ} {j : I b} {x y : P.diagram.obj ⟨(pur).obj b⟩} (f : x ⟶ y) :
    sec b j x → sec b j y
  map_comp {b : Cᵒᵖ} {j : I b} {x y z : P.diagram.obj ⟨(pur).obj b⟩} (f : x ⟶ y) (g : y ⟶ z)
    (p : sec b j x) : map (f ≫ g) p = map g (map f p)
  /-- The generator of the translate by a scalar attached to a section. -/
  gen (b : Cᵒᵖ) (s : R.obj b) {j : I b} (x : P.diagram.obj ⟨(pur).obj b⟩) :
    sec b j x → sec b j ((P.diagram.map (scal[b, s]).toLoc).toFunctor.obj x)
  map_gen (b : Cᵒᵖ) (s : R.obj b) {j : I b} {x y : P.diagram.obj ⟨(pur).obj b⟩} (f : x ⟶ y)
    (p : sec b j x) :
    map ((P.diagram.map (scal[b, s]).toLoc).toFunctor.map f) (gen b s x p) =
      gen b s y (map f p)
  gen_one (b : Cᵒᵖ) (s : R.obj b) (hs : s = 1) (e : (scal[b, s]) = 𝟙 _) {j : I b}
    (x : P.diagram.obj ⟨(pur).obj b⟩) (p : sec b j x) :
    map (eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj b =>
          (P.diagram.map k.toLoc).toFunctor.obj x) e) ≫
        (P.diagram.mapId ⟨(pur).obj b⟩).hom.toNatTrans.app x) (gen b s x p) = p
  gen_mul (b : Cᵒᵖ) (s t u : R.obj b) (hu : u = s * t)
    (e : (scal[b, u]) = (scal[b, t]) ≫ (scal[b, s])) {j : I b}
    (x : P.diagram.obj ⟨(pur).obj b⟩) (p : sec b j x) :
    map (eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj b =>
          (P.diagram.map k.toLoc).toFunctor.obj x) e) ≫
        (P.diagram.mapComp (scal[b, t]).toLoc (scal[b, s]).toLoc).hom.toNatTrans.app x)
      (gen b u x p) = gen b s _ (gen b t x p)
  /-- Restriction of sections along a pure restriction arrow. -/
  res {b c : Cᵒᵖ} (g : b ⟶ c) {j : I c} (x : P.diagram.obj ⟨(pur).obj b⟩) :
    sec b (push g j) x → sec c j ((P.diagram.map ((pur).map g).toLoc).toFunctor.obj x)
  map_res {b c : Cᵒᵖ} (g : b ⟶ c) {j : I c} {x y : P.diagram.obj ⟨(pur).obj b⟩} (f : x ⟶ y)
    (p : sec b (push g j) x) :
    map ((P.diagram.map ((pur).map g).toLoc).toFunctor.map f) (res g x p) = res g y (map f p)
  gen_res {b c : Cᵒᵖ} (g : b ⟶ c) (s : R.obj b) (t : R.obj c) (ht : t = R.map g s)
    (e : (scal[b, s]) ≫ (pur).map g = (pur).map g ≫ (scal[c, t])) {j : I c}
    (x : P.diagram.obj ⟨(pur).obj b⟩) (p : sec b (push g j) x) :
    map ((P.diagram.mapComp (scal[b, s]).toLoc ((pur).map g).toLoc).inv.toNatTrans.app x ≫
        eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj c =>
          (P.diagram.map k.toLoc).toFunctor.obj x) e) ≫
        (P.diagram.mapComp ((pur).map g).toLoc (scal[c, t]).toLoc).hom.toNatTrans.app x)
      (res g _ (gen b s x p)) = gen c t _ (res g x p)
  /-- The section of a tensor product attached to two sections. -/
  ten {b : Cᵒᵖ} {j : I b} {x y : P.diagram.obj ⟨(pur).obj b⟩} :
    letI := P.monoidal ⟨(pur).obj b⟩
    sec b j x → sec b j y → sec b j (x ⊗ y)
  map_ten {b : Cᵒᵖ} {j : I b} {x x' y y' : P.diagram.obj ⟨(pur).obj b⟩} (f : x ⟶ x')
    (g : y ⟶ y') (p : sec b j x) (q : sec b j y) :
    letI := P.monoidal ⟨(pur).obj b⟩
    map (f ⊗ₘ g) (ten p q) = ten (map f p) (map g q)
  gen_ten (b : Cᵒᵖ) (s : R.obj b) {j : I b} (x y : P.diagram.obj ⟨(pur).obj b⟩)
    (p : sec b j x) (q : sec b j y) :
    letI := P.monoidal ⟨(pur).obj b⟩
    letI := hP (scal[b, s]).toLoc
    map (Functor.LaxMonoidal.μ (P.diagram.map (scal[b, s]).toLoc).toFunctor x y)
      (ten (gen b s x p) (gen b s y q)) = gen b s (x ⊗ y) (ten p q)

section Compatibility

variable {R} {I : Cᵒᵖ → Type i} {push : ∀ {b c : Cᵒᵖ}, (b ⟶ c) → I c → I b}
  {P Q : PicardStackDiagram.{_, _, u', v'} (Grothendieck (scalarMonoids R))}
  {hP : P.Transition} {hQ : Q.Transition}
  (A : ScalarGenerators R I (@push) P hP) (B : ScalarGenerators R I (@push) Q hQ)
  (θ : (P.reindex (multiplicativeScalarRestrictionSection R).toFunctor).Hom
    (Q.reindex (multiplicativeScalarRestrictionSection R).toFunctor)
    (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection R).toFunctor hP)
    (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection R).toFunctor hQ))

set_option quotPrecheck false in
local notation "θ[" b "]" => scalarPureApp R P Q hP hQ θ b

/-- Isomorphisms carrying generators to generators are scalar compatibility isomorphisms: the
laws hold because a morphism out of a translate is determined by its values on generators. -/
@[blueprint "scalar_compatibility_of_generators"]
theorem exists_scalarCompatibility_of_generators
    (q : ∀ {b : Cᵒᵖ} {j : I b} (x : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩),
      A.sec b j x → B.sec b j ((θ[b]).obj x))
    (q_map : ∀ {b : Cᵒᵖ} {j : I b} {x y : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩}
      (f : x ⟶ y) (p : A.sec b j x), B.map ((θ[b]).map f) (q x p) = q y (A.map f p))
    (q_res : ∀ {b c : Cᵒᵖ} (g : b ⟶ c) {j : I c} (x : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩)
      (p : A.sec b (push g j) x),
      B.map ((θ.toStrongTrans.naturality g.toLoc).hom.toNatTrans.app x) (q _ (A.res g x p)) =
        B.res g ((θ[b]).obj x) (q x p))
    (q_ten : ∀ {b : Cᵒᵖ} {j : I b} (x y : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩)
      (p : A.sec b j x) (p' : A.sec b j y),
      letI := P.monoidal ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
      letI := Q.monoidal ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
      B.map (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (θ[b])
        (θ.braided ⟨b⟩).toMonoidal.toLaxMonoidal x y) (B.ten (q x p) (q y p')) =
        q (x ⊗ y) (A.ten p p'))
    (res_surj : ∀ {b c : Cᵒᵖ} (g : b ⟶ c) (j : I c) (x : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩),
      Function.Surjective (A.res g (j := j) x))
    (hom_ext : ∀ (b : Cᵒᵖ) (s : R.obj b) (x : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩)
      {y : Q.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩} (f g : (θ[b]).obj ((P.diagram.map (scal[b, s]).toLoc).toFunctor.obj x) ⟶ y),
      (∀ (j : I b) (p : A.sec b j x), B.map f (q _ (A.gen b s x p)) =
        B.map g (q _ (A.gen b s x p))) → f = g)
    (ten_ext : ∀ (b : Cᵒᵖ) (s : R.obj b) (x y : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩)
      {z : Q.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩},
      letI := Q.monoidal ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
      ∀ (f g : (θ[b]).obj ((P.diagram.map (scal[b, s]).toLoc).toFunctor.obj x) ⊗
          (θ[b]).obj ((P.diagram.map (scal[b, s]).toLoc).toFunctor.obj y) ⟶ z),
      (∀ (j : I b) (p : A.sec b j x) (p' : A.sec b j y),
        B.map f (B.ten (q _ (A.gen b s x p)) (q _ (A.gen b s y p'))) =
          B.map g (B.ten (q _ (A.gen b s x p)) (q _ (A.gen b s y p')))) → f = g)
    (σ : ∀ (b : Cᵒᵖ) (s : R.obj b),
      (P.diagram.map (scal[b, s]).toLoc).toFunctor ⋙ θ[b] ≅
        θ[b] ⋙ (Q.diagram.map (scal[b, s]).toLoc).toFunctor)
    (hσ : ∀ (b : Cᵒᵖ) (s : R.obj b) {j : I b} (x : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩)
      (p : A.sec b j x),
      B.map ((σ b s).hom.app x) (q _ (A.gen b s x p)) = B.gen b s _ (q x p)) :
    ∃ τ : ScalarCompatibility R P Q hP hQ θ, ∀ b s, τ.iso b s = σ b s := by
  refine ⟨{ iso := σ, monoidal := fun b s => ?_, one := fun b s hs eP x => ?_,
            mul := fun b s t u hu e x => ?_, res := fun {b c} g s t ht e x => ?_ }, fun _ _ => rfl⟩
  · letI := P.monoidal ⟨(pur).obj b⟩
    letI := Q.monoidal ⟨(pur).obj b⟩
    letI := P.symmetric ⟨(pur).obj b⟩
    letI := Q.symmetric ⟨(pur).obj b⟩
    letI : (θ[b]).Braided := θ.braided ⟨b⟩
    letI : (P.diagram.map (scal[b, s]).toLoc).toFunctor.Monoidal := hP (scal[b, s]).toLoc
    letI : (Q.diagram.map (scal[b, s]).toLoc).toFunctor.Monoidal := hQ (scal[b, s]).toLoc
    refine Stacks.CategoryTheory.NatTrans.isMonoidal_of_tensor (σ b s).hom fun x y => ten_ext b s x y _ _ fun j p p' => ?_
    have h₁ : B.map (Functor.LaxMonoidal.μ ((P.diagram.map (scal[b, s]).toLoc).toFunctor ⋙ θ[b]) x y)
        (B.ten (q _ (A.gen b s x p)) (q _ (A.gen b s y p'))) =
        q _ (A.gen b s (x ⊗ y) (A.ten p p')) := by
      rw [Functor.LaxMonoidal.comp_μ, B.map_comp]
      refine (congrArg _ (q_ten _ _ _ _)).trans ?_
      rw [q_map]
      exact congrArg _ (A.gen_ten b s x y p p')
    have h₂ : B.map (Functor.LaxMonoidal.μ (θ[b] ⋙ (Q.diagram.map (scal[b, s]).toLoc).toFunctor) x y)
        (B.ten (B.gen b s _ (q x p)) (B.gen b s _ (q y p'))) =
        B.gen b s _ (q _ (A.ten p p')) := by
      rw [Functor.LaxMonoidal.comp_μ, B.map_comp]
      refine (congrArg _ (B.gen_ten b s _ _ _ _)).trans ?_
      rw [B.map_gen]
      exact congrArg _ (q_ten x y p p')
    rw [B.map_comp, h₁, hσ, B.map_comp, B.map_ten, hσ, hσ]
    exact h₂.symm
  · refine hom_ext b s x _ _ fun j p => ?_
    exact ((B.map_comp _ _ _).trans ((congrArg _ (hσ b s x p)).trans
      (B.gen_one b s hs eP _ (q x p)))).trans
      ((q_map _ _).trans (congrArg _ (A.gen_one b s hs eP x p))).symm
  · refine hom_ext b u x _ _ fun j p => ?_
    refine ((B.map_comp _ _ _).trans ((congrArg _ (hσ b u x p)).trans
      (B.gen_mul b s t u hu e _ (q x p)))).trans (Eq.symm ?_)
    refine (B.map_comp _ _ _).trans ((congrArg _ ((q_map _ _).trans
      (congrArg _ (A.gen_mul b s t u hu e x p)))).trans ?_)
    exact (B.map_comp _ _ _).trans ((congrArg _ (hσ b s _ (A.gen b t x p))).trans
      ((B.map_gen b s _ _).trans (congrArg _ (hσ b t x p))))
  · let K := ((Cat.Hom.toNatIso (P.diagram.mapComp (scal[b, s]).toLoc ((pur).map g).toLoc)).app
        x).symm ≪≫ eqToIso (congrArg (fun k : (pur).obj b ⟶ (pur).obj c =>
          (P.diagram.map k.toLoc).toFunctor.obj x) e) ≪≫
        (Cat.Hom.toNatIso (P.diagram.mapComp ((pur).map g).toLoc (scal[c, t]).toLoc)).app x
    refine (cancel_epi ((θ[c]).map K.inv)).1 (hom_ext c t _ _ _ fun j p' => ?_)
    obtain ⟨p, rfl⟩ := res_surj g j x p'
    have hA : A.map K.hom (A.res g _ (A.gen b s x p)) = A.gen c t _ (A.res g x p) :=
      A.gen_res g s t ht e x p
    have key : ∀ {z : Q.diagram.obj ⟨(pur).obj c⟩}
        (f : (θ[c]).obj ((P.diagram.map ((pur).map g).toLoc).toFunctor.obj
          ((P.diagram.map (scal[b, s]).toLoc).toFunctor.obj x)) ⟶ z),
        B.map ((θ[c]).map K.inv ≫ f) (q _ (A.gen c t _ (A.res g x p))) =
          B.map f (q _ (A.res g _ (A.gen b s x p))) := by
      intro z f
      refine (congrArg (fun r => B.map ((θ[c]).map K.inv ≫ f) (q _ r)) hA.symm).trans
        ((congrArg _ (q_map K.hom _).symm).trans ((B.map_comp _ _ _).symm.trans ?_))
      exact congrArg (fun k => B.map k (q _ (A.res g _ (A.gen b s x p))))
        (((θ[c]).mapIso K).hom_inv_id_assoc f)
    refine (key _).trans (Eq.trans ?_ (key _).symm)
    refine Eq.trans ((B.map_comp _ _ _).trans ((congrArg _ ((q_map K.hom _).trans
      (congrArg _ hA))).trans ((B.map_comp _ _ _).trans ((congrArg _ (hσ c t _ (A.res g x p))).trans
        ((B.map_gen c t _ _).trans (congrArg _ (q_res g x p))))))) (Eq.symm ?_)
    exact (B.map_comp _ _ _).trans ((congrArg _ (q_res g _ (A.gen b s x p))).trans
      ((B.map_comp _ _ _).trans ((congrArg _ (B.map_res g _ _)).trans
        ((congrArg (fun r => B.map _ (B.res g _ r)) (hσ b s x p)).trans
          (B.gen_res g s t ht e _ (q x p))))))

end Compatibility

end HodgeAtoms.Stack
