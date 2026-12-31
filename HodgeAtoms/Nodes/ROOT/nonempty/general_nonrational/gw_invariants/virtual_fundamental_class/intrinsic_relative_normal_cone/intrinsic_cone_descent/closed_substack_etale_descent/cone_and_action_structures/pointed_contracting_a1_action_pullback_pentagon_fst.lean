module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩

set_option backward.isDefEq.respectTransparency false in
/-- Left pasting for the first-projection pentagon, over abstract morphisms:
postcomposing with the common suffix transforms the left-hand composite into
the projection comparison of the original action followed by its pentagon. -/
private theorem pullbackPentagonFstLeftAbstract {D : Type*} [CategoryTheory.Category D]
    {O₀ O₁ O₂ O₃ O₄ O₅ R₁ R₃ P₁ P₃ P₄ : D}
    {a : O₀ ⟶ O₁} {rb : O₁ ⟶ O₂} {pr : O₂ ⟶ O₃} {s1 : O₃ ⟶ O₄}
    {s2 : O₄ ⟶ O₅} {prs' : O₁ ⟶ R₁} {m2 : R₁ ⟶ O₃} {pst' : R₁ ⟶ R₃}
    {aa2 : R₃ ⟶ O₅} {pa : O₀ ⟶ P₁} {aa1 : P₁ ⟶ R₃} {ea : P₁ ⟶ P₃}
    {aa3 : P₃ ⟶ P₄} {aa4 : P₄ ⟶ O₅}
    (hN1 : rb ≫ pr = prs' ≫ m2)
    (hM : m2 ≫ s1 ≫ s2 = pst' ≫ aa2)
    (hC1 : a ≫ prs' ≫ pst' = pa ≫ aa1)
    (hP : aa1 ≫ aa2 = ea ≫ aa3 ≫ aa4) :
    (a ≫ rb) ≫ (pr ≫ s1 ≫ s2) = pa ≫ ea ≫ aa3 ≫ aa4 := by
  calc (a ≫ rb) ≫ (pr ≫ s1 ≫ s2)
      = a ≫ prs' ≫ m2 ≫ s1 ≫ s2 := by
        simpa only [CategoryTheory.Category.assoc] using
          congrArg (fun f => a ≫ f ≫ s1 ≫ s2) hN1
    _ = a ≫ prs' ≫ pst' ≫ aa2 := by
        simpa only [CategoryTheory.Category.assoc] using
          congrArg (fun f => a ≫ prs' ≫ f) hM
    _ = pa ≫ aa1 ≫ aa2 := by
        simpa only [CategoryTheory.Category.assoc] using
          congrArg (· ≫ aa2) hC1
    _ = pa ≫ ea ≫ aa3 ≫ aa4 := by
        simpa only [CategoryTheory.Category.assoc] using
          congrArg (pa ≫ ·) hP

set_option backward.isDefEq.respectTransparency false in
/-- Right pasting for the first-projection pentagon, over abstract morphisms:
postcomposing with the common suffix transforms the right-hand composite into
the projection comparison of the original action followed by its pentagon. -/
private theorem pullbackPentagonFstRightAbstract {D : Type*} [CategoryTheory.Category D]
    {O₀ O₂ O₃ O₄ O₅ Q₁ Q₂ Q₃ P₁ P₃ P₄ : D}
    {e1 : O₀ ⟶ Q₁} {c3 : Q₁ ⟶ Q₂} {c4 : Q₂ ⟶ O₂} {prs : Q₂ ⟶ Q₃}
    {arsBt : Q₃ ⟶ O₄} {t1 : Q₃ ⟶ P₄} {pb : Q₁ ⟶ P₃}
    {pr : O₂ ⟶ O₃} {s1 : O₃ ⟶ O₄} {s2 : O₄ ⟶ O₅}
    {pa : O₀ ⟶ P₁} {ea : P₁ ⟶ P₃} {aa3 : P₃ ⟶ P₄} {aa4 : P₄ ⟶ O₅}
    (hN2 : arsBt ≫ s2 = t1 ≫ aa4)
    (hC4 : c4 ≫ pr ≫ s1 = prs ≫ arsBt)
    (hC3 : c3 ≫ prs ≫ t1 = pb ≫ aa3)
    (hE : e1 ≫ pb = pa ≫ ea) :
    (e1 ≫ c3 ≫ c4) ≫ (pr ≫ s1 ≫ s2) = pa ≫ ea ≫ aa3 ≫ aa4 := by
  calc (e1 ≫ c3 ≫ c4) ≫ (pr ≫ s1 ≫ s2)
      = e1 ≫ c3 ≫ prs ≫ arsBt ≫ s2 := by
        simpa only [CategoryTheory.Category.assoc] using
          congrArg (fun f => e1 ≫ c3 ≫ f ≫ s2) hC4
    _ = e1 ≫ c3 ≫ prs ≫ t1 ≫ aa4 := by
        simpa only [CategoryTheory.Category.assoc] using
          congrArg (fun f => e1 ≫ c3 ≫ prs ≫ f) hN2
    _ = e1 ≫ pb ≫ aa3 ≫ aa4 := by
        simpa only [CategoryTheory.Category.assoc] using
          congrArg (fun f => e1 ≫ f ≫ aa4) hC3
    _ = pa ≫ ea ≫ aa3 ≫ aa4 := by
        simpa only [CategoryTheory.Category.assoc] using
          congrArg (· ≫ aa3 ≫ aa4) hE

set_option backward.isDefEq.respectTransparency false in
/-- Generic first-projection pentagon over abstract categories: a projection functor,
scalings on the source and target, their comparison isomorphisms, the target
associativity comparisons, a pointwise multiplication comparison on the source, its
first-projection compatibility, and the target pentagon imply that the projection of
the left multiplication composite equals the projection of the right one. -/
private theorem pullbackPentagonFstLeft
    {C D I : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D] [Semigroup I]
    (P : C ⥤ D) (N : I → C ⥤ C) (M : I → D ⥤ D)
    (θ : ∀ i : I, N i ⋙ P ≅ P ⋙ M i)
    (α : ∀ i j : I, M (i * j) ≅ M j ⋙ M i)
    (b : ∀ (i j : I) (w : C), (N (i * j)).obj w ≅ (N j ⋙ N i).obj w)
    (hC : ∀ (i j : I) (w : C),
      P.map ((b i j w).hom) ≫ (θ i).hom.app ((N j).obj w) ≫ (M i).map ((θ j).hom.app w) =
        (θ (i * j)).hom.app w ≫ (α i j).hom.app (P.obj w))
    (hPent : ∀ (r s t : I) (x : D),
      (α r (s * t)).hom.app x ≫ (M r).map ((α s t).hom.app x) =
        eqToHom (congrArg (fun c => (M c).obj x) (mul_assoc r s t).symm) ≫
          (α (r * s) t).hom.app x ≫ (α r s).hom.app ((M t).obj x)) :
    ∀ (r s t : I) (z : C),
      P.map ((b r (s * t) z).hom ≫ (N r).map ((b s t z).hom)) =
        P.map (eqToHom (congrArg (fun c => (N c).obj z) (mul_assoc r s t).symm) ≫
          (b (r * s) t z).hom ≫ (b r s ((N t).obj z)).hom) := by
  intro r s t z
  have hE : ∀ {i j : I} (e : i = j) (w : C),
      P.map (eqToHom (congrArg (fun c => (N c).obj w) e)) ≫ (θ j).hom.app w =
        (θ i).hom.app w ≫ eqToHom (congrArg (fun c => (M c).obj (P.obj w)) e) := by
    intro i j e w
    subst e
    simp
  have hM : (P ⋙ M r).map ((b s t z).hom) ≫ (M r).map ((θ s).hom.app ((N t).obj z)) ≫
        (M r).map ((M s).map ((θ t).hom.app z)) =
      (M r).map ((θ (s * t)).hom.app z) ≫ (M r).map ((α s t).hom.app (P.obj z)) := by
    have hm := congrArg (M r).map (hC s t z)
    simp only [CategoryTheory.Functor.map_comp] at hm
    exact hm
  have hL := pullbackPentagonFstLeftAbstract ((θ r).hom.naturality ((b s t z).hom)) hM
    (hC r (s * t) z) (hPent r s t (P.obj z))
  have hR := pullbackPentagonFstRightAbstract
    ((α r s).hom.naturality ((θ t).hom.app z)).symm (hC r s ((N t).obj z))
    (hC (r * s) t z) (hE (mul_assoc r s t).symm z)
  haveI : CategoryTheory.IsIso ((θ r).hom.app ((N s).obj ((N t).obj z)) ≫
      (M r).map ((θ s).hom.app ((N t).obj z)) ≫
      (M r).map ((M s).map ((θ t).hom.app z))) := by infer_instance
  have heq := (cancel_mono ((θ r).hom.app ((N s).obj ((N t).obj z)) ≫
    (M r).map ((θ s).hom.app ((N t).obj z)) ≫
    (M r).map ((M s).map ((θ t).hom.app z)))).mp (hL.trans hR.symm)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  exact heq

set_option backward.isDefEq.respectTransparency false in
/-- Adapter applying the generic first-projection pentagon to scalar sections
`Γ(T, ⊤)` with their usual multiplication: the semigroup structure used is the
one with that multiplication, and both categories stay abstract. -/
private theorem pullbackPentagonFstSections
    {C D : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D]
    (T : Scheme.{u})
    (P : C ⥤ D)
    (N : Γ(T, ⊤) → C ⥤ C)
    (M : Γ(T, ⊤) → D ⥤ D)
    (θ : ∀ i : Γ(T, ⊤), N i ⋙ P ≅ P ⋙ M i)
    (α : ∀ i j : Γ(T, ⊤), M (i * j) ≅ M j ⋙ M i)
    (b : ∀ (i j : Γ(T, ⊤)) (w : C), (N (i * j)).obj w ≅ (N j ⋙ N i).obj w)
    (hPent : ∀ (r s t : Γ(T, ⊤)) (x : D),
      (α r (s * t)).hom.app x ≫ (M r).map ((α s t).hom.app x) =
        eqToHom (congrArg (fun c => (M c).obj x) (mul_assoc r s t).symm) ≫
          (α (r * s) t).hom.app x ≫ (α r s).hom.app ((M t).obj x))
    (hCompat : ∀ (i j : Γ(T, ⊤)) (w : C),
      P.map ((b i j w).hom) ≫ (θ i).hom.app ((N j).obj w) ≫
          (M i).map ((θ j).hom.app w) =
        (θ (i * j)).hom.app w ≫ (α i j).hom.app (P.obj w)) :
    ∀ (r s t : Γ(T, ⊤)) (z : C),
      P.map ((b r (s * t) z).hom ≫ (N r).map ((b s t z).hom)) =
        P.map (eqToHom (congrArg (fun c => (N c).obj z) (mul_assoc r s t).symm) ≫
          (b (r * s) t z).hom ≫ (b r s ((N t).obj z)).hom) := by
  letI : Semigroup (Γ(T, ⊤)) :=
    { mul := fun a b => a * b
      mul_assoc := fun a b c => mul_assoc a b c }
  exact pullbackPentagonFstLeft P N M θ α b hCompat hPent

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, for the pulled-back multiplication
comparison component. -/
@[blueprint "pointed_contracting_a1_action_pullback_pentagon_fst"]
theorem pullbackPentagonFst
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor) :
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)) ⋙ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ≅ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ⋙ A.m T s)
      (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
          ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T))).obj w ≅ (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))) ⋙ ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)))).obj w)
      (hCompFirst : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
        atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((component T s t w).hom) ≫
          (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj w) ≫
          (A.m T s).map ((mProj T t).hom.app w) =
          (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst),
    ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          ((component T r (s * t) z).hom ≫
            (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T r ⋙
              atTest(aY, T))).map ((component T s t z).hom))) =
        atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c =>
              ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙
                atTest(aY, T))).obj z) (mul_assoc r s t).symm) ≫
            (component T (r * s) t z).hom ≫
              (component T r s
                (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
                  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙
                  atTest(aY, T))).obj z)).hom) := by
  intro mProj component hCompFirst T
  -- Keep each section functor separate from the action functor until specialization.
  -- This matches the composites in the comparison isomorphisms on the two fibres.
  have project (C D B E : Cat.{u, u + 1}) (P : C ⥤ D)
      (n : Γ(T, ⊤) → C ⥤ B) (a : B ⥤ C)
      (m : Γ(T, ⊤) → D ⥤ E) (d : E ⥤ D)
      (θ : ∀ i : Γ(T, ⊤), (n i ⋙ a) ⋙ P ≅ P ⋙ (m i ⋙ d))
      (α : ∀ i j : Γ(T, ⊤), (m (i * j) ⋙ d) ≅ (m j ⋙ d) ⋙ (m i ⋙ d))
      (b : ∀ (i j : Γ(T, ⊤)) (w : C), (n (i * j) ⋙ a).obj w ≅ ((n j ⋙ a) ⋙ (n i ⋙ a)).obj w)
      (hPent : actionFunctorPentagon (fun i => m i ⋙ d) α)
      (hCompat : ∀ (i j : Γ(T, ⊤)) (w : C),
        P.map ((b i j w).hom) ≫ (θ i).hom.app ((n j ⋙ a).obj w) ≫
            (m i ⋙ d).map ((θ j).hom.app w) =
          (θ (i * j)).hom.app w ≫ (α i j).hom.app (P.obj w)) :
      ∀ (r s t : Γ(T, ⊤)) (z : C),
        P.map ((b r (s * t) z).hom ≫ (n r ⋙ a).map ((b s t z).hom)) =
          P.map (eqToHom (congrArg (fun c => (n c ⋙ a).obj z) (mul_assoc r s t).symm) ≫
            (b (r * s) t z).hom ≫ (b r s ((n t ⋙ a).obj z)).hom) := by
    exact pullbackPentagonFstSections T P (fun i => n i ⋙ a) (fun i => m i ⋙ d)
      θ α b (actionFunctorPentagon_at hPent) hCompat
  exact project fibre((twoFibreProductStack q g), T) fibre(Z, T)
    ((actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY).obj ⟨op T⟩)
    ((actionDomain X Z q p).obj ⟨op T⟩)
    atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T)
    (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T) atTest(aY, T)
    (scalarSectionOnTest q p T) atTest(A.action, T)
    (mProj T) (A.assocIso T) (component T) (A.coherence.2.2.2.2.2.1 T) (hCompFirst T)

end HodgeAtoms.Cones
