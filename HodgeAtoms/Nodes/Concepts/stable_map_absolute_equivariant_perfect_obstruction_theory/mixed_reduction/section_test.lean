module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.cone_comparison
import HodgeAtoms.Nodes.Concepts.torsor_diagram_section_lift
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

attribute [local irreducible] stackActionQuotientForget actionQuotientUnderlyingTestMarking
/-- A chart with a classified arrow over the tautological point satisfies
every section test on the principal cover. -/
theorem mixedUnitChartFromCone {r : ℕ}
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj GTor(r)) X.val) 
    (R₀ : ((a.principalCover (stackActionQuotientForget GTor(r) X A)).X.toSchPseudofunctor ⟶
      sliceExtension X.val) → Prop) (ht : goodPairSectionTest a X A R₀) :
    let q := stackActionQuotientForget GTor(r) X A
    let P := stackActionQuotientSlicePresentation GTor(r) X A
    let H := quotientSlice (GTor(r)).X (Over.mk (𝟙 S))
    let c := map (a.toQuotient q).left
    let z := map (a.principalProjection q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let _E := torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X
    let _χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking GTor(r) X A).val
    let G := GTor(r)
    ∀ (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
      (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
        Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G),
    (let Y := Φ
    let T := actionSectionFunctor A X.property.1
    let σ := trivialTorsorPointedFamily G
    ∃ (s : ∀ x, (Y.obj x).base.base ⟶ ((torsorTotalSpace G).obj (Y.obj x).base).X)
      (i : ∀ x, (Y.obj x).fiber.val.obj (unitLabel (s x)) ≅ T.obj (op x)),
      (∀ x, ∃ h, (i x).hom.base = eqToHom h) ∧
      (∀ x, (eqToHom (Functor.congr_obj hΦ x).symm).base ≫ s x = σ.sec x.base ≫ ((torsorTotalSpace G).map
        (eqToHom (Functor.congr_obj hΦ x).symm)).hom) ∧
      ∀ {x y : X.val.CoGrothendieck} (f : x ⟶ y),
        ∃ h : (Y.map f).base.base ≫ s y = s x ≫ ((torsorTotalSpace G).map (Y.map f).base).hom,
          (pointedQuotientEvaluationRestriction G A X.property.1 (Y.map f) (Y.map f).base.base
            (s x) (s y) h).val = (i y).hom ≫ T.map f.op ≫ (i x).inv) →
    ∀ (p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val)
      (ε : (trivialTorsorFunctor G).obj a.pair.torsorObject.E ⟶ t)
      (_ : (trivialTorsorPointedFamily G).sec a.pair.torsorObject.E ≫ ((torsorTotalSpace G).map ε).hom =
        (eqToHom (trivialTorsorFunctor_forget G)).app a.pair.torsorObject.E)
      (ρ : R ⟶ (Functor.const _).obj t)
      (_ : ∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)),
    let T := map p ⋙ sliceExtensionTotalComparison X.val
    ∀ (α : T ⋙ Φ ≅ z ⋙ W)
      (_ : ∀ x, let ν := eqToHom (Functor.congr_obj hΦ (T.obj x)).symm ≫ (α.hom.app x).base
        ∃ g : (T.obj x).base ⟶ a.pair.torsorObject.E, (∃ h, g.left = eqToHom h ≫ x.fiber.snd.down.as) ∧
          ν ≫ ρ.app (z.obj x) = (trivialTorsorFunctor G).map g ≫ ε),
      R₀ p := by
  intro q P H c z W R t E χ G Φ hΦ pres p ε hε ρ hρ T α hparam
  let m : z ⋙ R ⟶ (Functor.const _).obj t := Functor.whiskerLeft z ρ
  let test := Pseudofunctor.CoGrothendieck.forget (a.principalCover q).X.toSchPseudofunctor
  let v : test ⟶ (Functor.const _).obj a.pair.torsorObject.E.left :=
    { app := fun x => x.fiber.snd.down.as
      naturality := fun x y f =>
        (Discrete.eq_of_hom f.fiber.snd).symm.trans (Category.comp_id _).symm }
  let w : (z ⋙ R) ⋙ totalProj H ⟶ (Functor.const _).obj a.pair.torsorObject.E.left := χ.hom ≫ v
  have hw (x) : w.app x ≫ a.pair.torsorObject.π.left = (m.app x).base.left := by
    let b : x.base ⟶ a.pair.quotient.left := (z.obj x).fiber.snd.down.as
    have hm : (totalProj H).IsHomLift b (m.app x) := hρ (z.obj x)
    have hχ : χ.hom.app x = eqToHom (IsHomLift.domain_eq (totalProj H) b (m.app x)) :=
      (actionQuotientUnderlyingTestMarking G X A).property ((z ⋙ c).obj x)
    have hb : b = v.app x ≫ a.pair.torsorObject.π.left := Discrete.eq_of_hom x.fiber.iso.hom
    change (χ.hom.app x ≫ v.app x) ≫ _ = (totalProj H).map (m.app x)
    rw [Category.assoc, ← hb, hχ, IsHomLift.fac' (totalProj H) b (m.app x)]
    simp
  let j := torsorDiagramSectionLift G a.pair.torsorObject m w hw

  have hχ : ∀ x, ∃ h, χ.hom.app x = eqToHom h :=
    fun x => ⟨_,(actionQuotientUnderlyingTestMarking G X A).property ((z ⋙ c).obj x)⟩
  refine (mixedUnitSectionTestAbstract G X A z W χ hχ t
    (fun x => x.fiber.snd.down.as) Φ hΦ pres p ε hε ρ j.val j.property.1 j.property.2 α hparam).elim fun i hi => ?_
  exact goodPairSectionTest_apply a X A R₀ ht ρ j.val hρ j.property.1 j.property.2 p i hi

end HodgeAtoms
