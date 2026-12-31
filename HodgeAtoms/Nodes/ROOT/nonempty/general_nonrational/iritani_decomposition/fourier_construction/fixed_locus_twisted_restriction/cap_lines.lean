module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_cover
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open HodgeAtoms.Stack

open CategoryTheory.Limits HodgeAtoms.Stack.MarkedCurveSections
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans


/-- Compare the two quotient lines by representing their split families
and identifying the inclusions on every arrow, including labels. -/
theorem bigJFixed_cap_lines {X U : StackInGroupoids.{0}} {n m : ℕ}
    (i : Fin n) (j : Fin m)
    (a : X.toSchPseudofunctor ⟶ markedCurveStack n)
    (b : X.toSchPseudofunctor ⟶ markedCurveStack m)
    {L₁ L₂ : StackFiniteLocallyFreeModule X}
    (h₁ : IsMarkedCotangentRepresentationAlong i a L₁)
    (h₂ : IsMarkedCotangentRepresentationAlong j b L₂) :
  let obj {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
      X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
  let F {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :=
    familyOf ((a.app ⟨op (Spec R)⟩).toFunctor.obj x)
  let G {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :=
    familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj x)

  ∀ t : StackInGroupoids.Hom U X,
  (∀ x : X.toSchPseudofunctor.CoGrothendieck,
    ∃ (y : U.toSchPseudofunctor.CoGrothendieck) (f : (Pseudofunctor.CoGrothendieck.map t).obj y ⟶ x),
      Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base) →
  let Y := fun R : CommRingCat.{0} => U.toSchPseudofunctor.obj ⟨op (Spec R)⟩
  let q := fun {R : CommRingCat.{0}} (x : Y R) => (t.app ⟨op (Spec R)⟩).toFunctor.obj x
  ∀ (A B : ∀ {R}, Y R → Scheme.{0})
    (e : ∀ {R} (x : Y R), (F (q x)).space.left.obj ≅ yoneda.obj (A x))
    (d : ∀ {R} (x : Y R), (G (q x)).space.left.obj ≅ yoneda.obj (B x))
    (h : ∀ {R} (x : Y R), A x ⟶ B x)
    (s : ∀ {R} (x : Y R), Spec R ⟶ A x),
    (∀ {R} (x : Y R), Mono (h x)) →
    (∀ {R} (x : Y R), (e x).hom.app _ (((F (q x)).marking i).hom.app (op (Spec R)) (𝟙 _)) = s x) →
    (∀ {R} (x : Y R) (T : Scheme.{0}) (z : Spec R ⟶ T) [Surjective z] (v : T ⟶ B x),
      z ≫ v = s x ≫ h x → ∃ w : T ⟶ A x, w ≫ h x = v) →
    let c := fun {R} (x : Y R) => (e x).hom ≫ yoneda.map (h x) ≫ (d x).inv
    (∀ {R} (x : Y R), c x ≫ (G (q x)).space.hom.hom = (F (q x)).space.hom.hom) →
    (∀ {R} (x : Y R), ((F (q x)).marking i).hom ≫ c x = ((G (q x)).marking j).hom) →
    (∀ {R S} (x : Y S) (y : Y R) (u : obj (q x) ⟶ obj (q y)),
      let r := (familyHom ((Pseudofunctor.CoGrothendieck.map a).map u).fiber).left.hom ≫
        pullback.fst (F (q y)).space.hom.hom (AlgSpace.ofScheme.map u.base).hom
      let w := (familyHom ((Pseudofunctor.CoGrothendieck.map b).map u).fiber).left.hom ≫
        pullback.fst (G (q y)).space.hom.hom (AlgSpace.ofScheme.map u.base).hom
      ∃ (l : A x ⟶ A y) (k : B x ⟶ B y), h x ≫ k = l ≫ h y ∧
        r ≫ (e y).hom = (e x).hom ≫ yoneda.map l ∧
        w ≫ (d y).hom = (d x).hom ≫ yoneda.map k) →
    Nonempty (L₂.carrier ≅ L₁.carrier) := by
  intro obj F G t cover Y q A B e d h s mono hs lift c over mark arrow
  let I := fun (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) =>
    {y : Y R // q y = x}
  let C : ∀ {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (_ : I R x),
      (F x).space.left.obj ⟶ (G x).space.left.obj := by
    rintro R _ ⟨y,rfl⟩
    exact c y
  refine bigJFixed_cap_lifts i j a b h₁ h₂ I (bigJFixed_cap_cover t cover) C ?_ ?_
  · rintro R S _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ u r w
    obtain ⟨l,k,sq,hl,hk⟩ := arrow x y u
    change c x ≫ w = r ≫ c y
    apply (cancel_mono (d y).hom).mp
    dsimp only [c]
    erw [Category.assoc, hk, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc r, Category.assoc (e y).hom, Category.assoc (yoneda.map (h y)), Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc r, hl, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, sq]
    rfl
  · rintro R _ ⟨x,rfl⟩ N
    have := mono x
    exact bigJFixed_cap_chart _ _ i j (c x) (over x) (mark x) (h x) (e x) (d x)
      (by simp only [c, Category.assoc, Iso.inv_hom_id, Category.comp_id]) (s x) (hs x) (lift x) N

end HodgeAtoms
