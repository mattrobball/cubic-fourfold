module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.right_label.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.component_squares
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [-instance] Pseudofunctor.CoGrothendieck.categoryStruct Pseudofunctor.Grothendieck.categoryStruct in
/-- An arrow between marked units whose chart square lies over the group
label acts by right translation on the underlying trivial torsors. -/
theorem markedTranslationOfChartSquare {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y)
    (N : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hN : N ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G) :
    let U := actionSectionFunctor A X.property.1
    let s := trivialTorsorPointedFamily G
    ∀ (c : U.rightOp ⋙ Φ ≅ N)
      (_ : ∀ w : X.val.CoGrothendieck,
        ∃ l : SchemeActionLabels G ((torsorTotalSpace G).obj (N.obj w).base),
          l = unitLabel (s.sec w.base ≫ ((torsorTotalSpace G).map (eqToHom (Functor.congr_obj hN w).symm)).hom) ∧
        ∃ i : (N.obj w).fiber.val.obj l ≅ U.obj (op w),
          (∃ h, i.hom.base = eqToHom h) ∧
          CommSq (Φ.map i.hom.op) (c.hom.app w) (b (N.obj w) l) (𝟙 (N.obj w)))
      (_ : ∀ {x y : StackActionQuotientTotal G A}
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base))
        (k' : SchemeActionLabels G ((torsorTotalSpace G).obj x.base))
        (h : y.fiber.val.obj k ⟶ x.fiber.val.obj k') (f : x ⟶ y),
        CommSq (Φ.map h.op) (b x k') (b y k) f →
        ∃ m : k ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map f.base)).obj k',
          ∃ (p : k.base = (y.fiber.val.obj k).base) (q : k'.base = (x.fiber.val.obj k').base),
            m.base = eqToHom p ≫ h.base ≫ eqToHom q.symm)
      (x y : X.val.CoGrothendieck) (a : U.obj (op x) ⟶ U.obj (op y))
      (f : N.obj y ⟶ N.obj x) (g : x.base ⟶ G.X),
      CommSq (c.hom.app y) (Φ.map a.op) f (c.hom.app x) →
      let t := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base)
      (∃ h h', a.base = eqToHom h ≫ (⟨𝟙 (op x.base),g⟩ : t ⟶ t) ≫ eqToHom h') →
      ∃ h : y.base = x.base, f.base ≫ eqToHom (Functor.congr_obj hN x) =
        eqToHom (Functor.congr_obj hN y) ≫
          (trivialTorsorFunctor G).map (eqToHom h) ≫ trivialTorsorRightTranslation G g := by
  intro U s c hc lift x y a f g hf t ha
  obtain ⟨k,rfl,i,hi,hl⟩ := hc x
  obtain ⟨k',rfl,j,hj,hr⟩ := hc y
  let l := unitLabel (s.sec x.base ≫ ((torsorTotalSpace G).map (eqToHom (Functor.congr_obj hN x).symm)).hom)
  let r := unitLabel (s.sec y.base ≫ ((torsorTotalSpace G).map (eqToHom (Functor.congr_obj hN y).symm)).hom)
  have hw := markedChartSquareWitness Φ (Pseudofunctor.Grothendieck.forget A.action)
    i j a (⟨𝟙 (op x.base),g⟩ : t ⟶ t) (b (N.obj x) l) (b (N.obj y) r)
    (c.app x) (c.app y) f hl hr hf hi hj ha (s := l.base) (t := r.base)
    (M := l ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map f.base)).obj r)
    (fun m => m.base) (fun h => lift l r h f)
  exact hw.elim fun m hm => hm.elim fun p hp => hp.elim fun q h =>
    rightTranslationOfLabel G (Functor.congr_obj hN y) (Functor.congr_obj hN x) f.base g m p q h

end HodgeAtoms
