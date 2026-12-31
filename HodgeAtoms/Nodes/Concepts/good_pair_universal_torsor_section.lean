module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.good_pair_torsor_classification_cone
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
import HodgeAtoms.Nodes.Concepts.torsor_diagram_section_lift
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation

/-- On the principal cover of the mixed stage, the torsor in the action
quotient has a natural section. Under its classification that section
is the very point of the good-pair torsor carried by the cover test. -/
@[blueprint "good_pair_universal_torsor_section"]
theorem goodPairUniversalTorsorSection {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (X : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) X.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let c := map (a.toQuotient q).left
    let z := map (a.principalProjection q).left
    let R := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking G X A).val
    ∃ ρ : R ⟶ (Functor.const _).obj t,
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) ∧
      ∃ s : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E,
        s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ ∧
        ∀ x, (s.app x ≫ E.map (ρ.app (z.obj x))).left = χ.hom.app x ≫ x.fiber.snd.down.as := by
  intro S G P H q c z R t E χ
  obtain ⟨ρ, hρ⟩ := goodPairTorsorClassificationCone a X A
  refine ⟨ρ, hρ, ?_⟩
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
  exact ⟨j.val, j.property.1, j.property.2⟩

end HodgeAtoms.Stack
