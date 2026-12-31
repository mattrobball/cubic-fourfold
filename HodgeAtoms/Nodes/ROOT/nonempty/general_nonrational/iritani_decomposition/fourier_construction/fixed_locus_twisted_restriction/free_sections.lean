module
public import HodgeAtoms.Nodes.Concepts.presheaf_polynomial_tower_resolution

public section
open CategoryTheory
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false

/-- Evaluation of the free two-stage polynomial algebra at an object of
the site is free on the two sets of sections of its variables. The
generators are the components of the unit of the tower adjunction. -/
theorem bigJFixed_free_sections {C : Type w} [SmallCategory C]
    (A : Cᵒᵖ ⥤ CommRingCat.{w}) :
    let V := Cᵒᵖ ⥤ Type w
    let U := (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
    ∃ (L : V × V ⥤ Arrow (Under A)) (adj : L ⊣ U),
      towerResolution A = adj.toComonad.augmentedSimplicialResolution ∧
      ∀ (E : V × V) (i : Cᵒᵖ) (T : Arrow (Under (A.obj i)))
        (x : E.1.obj i → T.left.right) (y : E.2.obj i → T.right.right),
        let F := (Under.post (X := A) ((evaluation _ _).obj i)).mapArrow
        ∃! f : F.obj (L.obj E) ⟶ T,
          (∀ a, f.left.right ((adj.unit.app E).1.app i a) = x a) ∧
          (∀ b, f.right.right ((adj.unit.app E).2.app i b) = y b) := by
  intro V U
  unfold towerResolution
  refine ⟨_,_,rfl,?_⟩
  intro E i T x y F
  let P := freeObj A E.1
  let Q := freeObj P.right E.2
  let l : P.right.obj i ⟶ T.left.right :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom T.left.hom.hom x)
  let r : Q.right.obj i ⟶ T.right.right :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom (l ≫ T.hom.right).hom y)
  have hl : P.hom.app i ≫ l = T.left.hom := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (MvPolynomial.eval₂Hom_C T.left.hom.hom x)
  have hr : Q.hom.app i ≫ r = l ≫ T.hom.right := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (MvPolynomial.eval₂Hom_C (l ≫ T.hom.right).hom y)
  have h : (P.hom.app i ≫ Q.hom.app i) ≫ r = T.right.hom := by
    rw [Category.assoc, hr, ← Category.assoc, hl, Under.w]
  let W := F.obj (Arrow.mk (Under.homMk (U := P) (V := Under.mk (P.hom ≫ Q.hom)) Q.hom rfl))
  let f : W ⟶ T := Arrow.homMk (Under.homMk l hl) (Under.homMk r h) (by
    ext1
    exact hr.symm)
  refine ⟨f, ⟨fun a => MvPolynomial.eval₂Hom_X' T.left.hom.hom x a,
    fun b => MvPolynomial.eval₂Hom_X' (l ≫ T.hom.right).hom y b⟩, ?_⟩
  intro g hg
  change W ⟶ T at g
  have e : g.left.right = l := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      exact congrArg (fun k : A.obj i ⟶ T.left.right => k a) ((Under.w g.left).trans hl.symm)
    · intro a
      exact (hg.1 a).trans (MvPolynomial.eval₂Hom_X' T.left.hom.hom x a).symm
  apply Arrow.hom_ext
  · ext1
    exact e
  · ext1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro b
      have t : Q.hom.app i ≫ g.right.right = g.left.right ≫ T.hom.right :=
        congrArg (fun k : W.left ⟶ T.right => k.right) g.w.symm
      rw [e, ← hr] at t
      exact congrArg (fun k : P.right.obj i ⟶ T.right.right => k b) t
    · intro b
      exact (hg.2 b).trans (MvPolynomial.eval₂Hom_X' (l ≫ T.hom.right).hom y b).symm

end HodgeAtoms.Stack
