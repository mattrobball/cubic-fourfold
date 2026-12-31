module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.torsor
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.torsor_square
import HodgeAtoms.Nodes.Concepts.torsor_diagram_section_lift

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The classifying map of a good pair takes the identity of the base to the torsor of the pair. -/
theorem EdidinGrahamStablePair.classifies_torsorPoint {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) :
    Nonempty ((a.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj
        ⟨⟨𝟙 a.pair.quotient.left⟩⟩ ≅
      torsorPoint (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) a.pair.quotient
        a.pair.torsorObject) := by
  rw [torsorPoint_eq]
  exact a.classifies

attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison stackActionQuotientForget

/-- The principal cover of the mixed quotient of a stack by a split torus carries a classifying
arrow, a section of the pulled back torsor and a map to the stack. The square of this map over the
total space of the torsor of the good pair is 2-Cartesian, and the value at the section is the
image of each point. -/
theorem goodPairMarkedChart {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (X : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) X.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let M := StackOver.ofSlice X.val X.property.1 X.property.2
    let I : M.X.toSchPseudofunctor.CoGrothendieck ⥤ X.val.CoGrothendieck :=
      sliceExtensionTotalComparison X.val
    let c := map (a.toQuotient q).left
    let z := map (a.principalProjection q).left
    let W : _ ⥤ StackActionQuotientTotal G A :=
      c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking G X A).val
    let U := a.pair.torsorObject.E
    let w : (a.principalCover q).X.toSchPseudofunctor ⟶ (schemeStack U.left).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left)
    ∃ ρ : R ⟶ (Functor.const _).obj t,
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) ∧
      ∃ s : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E,
        s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ ∧
        (∀ x, (s.app x ≫ E.map (ρ.app (z.obj x))).left = χ.hom.app x ≫ x.fiber.snd.down.as) ∧
        ∃ (p : (a.principalCover q).X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
          (e : p ≫ M.toBase ≅ w ≫ schemeStackMap U.hom),
          IsTwoCartesianWithCell (F := M.X) (X := schemeStack S) (F' := (a.principalCover q).X)
            (X' := schemeStack U.left) M.toBase (schemeStackMap U.hom) p w e ∧
          ∀ x,
            let w₁ := W.obj (z.obj x)
            ∃ e : (⟨w₁.base.base, coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w₁.base)
                w₁.base.base (s.app x) w₁.fiber⟩ : X.val.CoGrothendieck) ≅ I.obj ((map p).obj x),
              ∃ h, e.hom.base.left = eqToHom h := by
  intro S G P H q M I c z W R t E χ U w
  obtain ⟨ρ, p, e, hρ, he, hval⟩ := exists_torsorMarkedChart G X A a.pair.quotient
    a.pair.torsorObject a.classifying.left a.classifies_torsorPoint
  have hlift (x) : (totalProj H).IsHomLift
      (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x) := by
    obtain ⟨h, hh⟩ := hρ x
    exact IsHomLift.of_fac' (totalProj H) _ _ h rfl
      (hh.trans (congrArg (eqToHom h ≫ ·) (Category.comp_id _).symm))
  have hχ (x) : ∃ h, χ.hom.app x = eqToHom h :=
    ⟨_, (actionQuotientUnderlyingTestMarking G X A).property ((z ⋙ c).obj x)⟩
  let m : z ⋙ R ⟶ (Functor.const _).obj t := Functor.whiskerLeft z ρ
  let test := Pseudofunctor.CoGrothendieck.forget (a.principalCover q).X.toSchPseudofunctor
  let u : test ⟶ (Functor.const _).obj U.left :=
    { app := fun x => x.fiber.snd.down.as
      naturality := fun x y f =>
        (Discrete.eq_of_hom f.fiber.snd).symm.trans (Category.comp_id _).symm }
  let b : (z ⋙ R) ⋙ totalProj H ⟶ (Functor.const _).obj U.left := χ.hom ≫ u
  have hb (x) : b.app x ≫ a.pair.torsorObject.π.left = (m.app x).base.left := by
    have hc : ((z.obj x).fiber.snd.down.as : x.base ⟶ a.pair.quotient.left) =
      u.app x ≫ a.pair.torsorObject.π.left := Discrete.eq_of_hom x.fiber.iso.hom
    obtain ⟨h, hh⟩ := hρ (z.obj x)
    refine (Category.assoc (χ.hom.app x) (u.app x) _).trans ?_
    rw [← hc]
    exact (comp_congr_of_eqToHom (hχ x) ⟨h, rfl⟩ _).trans hh.symm
  obtain ⟨s, hs, hu⟩ := torsorDiagramSectionLift G a.pair.torsorObject m b hb
  refine ⟨ρ, hlift, s, hs, hu, p, e, he, fun x => ?_⟩
  obtain ⟨h, hh⟩ := hχ x
  exact hval x (s.app x) (NatTrans.congr_app hs x)
    ⟨h, (hu x).trans (congrArg (· ≫ (x.fiber.snd.down.as : x.base ⟶ U.left)) hh)⟩

end HodgeAtoms.Stack
