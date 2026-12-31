module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.section_fwd_of_pullback
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Each point of the second base and identification of the pulled-back torsors yields a unique section of W over q by composing the resulting pair of maps on the first torsor with the quotient map. -/
theorem overlap_section_exists {t : ℕ} {v d : ℤ} (a c : EdidinGrahamStablePair (K := K) t v d)
    (W : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ c.pair.torsorObject.E ⟶ (Over.map a.pair.quotient.hom).obj W)
    (w : (Over.map a.pair.quotient.hom).obj W ⟶ c.pair.quotient)
    (hW : letI := a.pair.torsorObject.act
      letI := c.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := T t) (X := a.pair.torsorObject.E))
        (ModObj.smul (M := T t) (X := c.pair.torsorObject.E)) a.pair.torsorObject.π W cover)
    (hw : IsPullback cover (snd a.pair.torsorObject.E c.pair.torsorObject.E) w c.pair.torsorObject.π)
    {U : Scheme.{u}} (q : U ⟶ a.pair.quotient.left) :
    let A := a.pair.torsorObject
    let C := c.pair.torsorObject
    let b : Over.mk (q ≫ a.pair.quotient.hom) ⟶ a.pair.quotient := Over.homMk q rfl
    let I := Σ t' : Over.mk (q ≫ a.pair.quotient.hom) ⟶ c.pair.quotient,
      QuotientStackHom (QuotientStack.pullbackObj b A) (QuotientStack.pullbackObj t' C)
    let R := fun (z : I) (σ : Over.mk q ⟶ W) =>
      let φ := (z.2.u ≫ pullback.fst C.π z.1) ≫ 𝟙 C.E
      pullback.lift (pullback.fst A.π b).left φ.left
        ((pullback.fst A.π b).w.trans φ.w.symm) ≫ cover.left =
        (pullback.snd A.π b).left ≫ σ.left
    ∀ z : I, ∃! σ, R z σ := by
  exact overlap_section_exists_of_pullback a c W cover w hW hw q

end HodgeAtoms.Stack
