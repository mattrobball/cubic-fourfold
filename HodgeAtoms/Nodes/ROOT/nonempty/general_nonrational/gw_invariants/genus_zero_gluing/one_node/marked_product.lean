module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.representable_morphism_faithful
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.faithful_representable
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q

/-- A section of the pulled-back curve detects equality of arrows over the
new base using representability on the universal curve. -/
theorem pulledProjection_faithful {M B C D P : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (u : StackInGroupoids.Hom P D) (x : StackInGroupoids.Hom P M)
    (a : StackInGroupoids.Hom D B) (e : Cell(P,B; x.vcomp p, u.vcomp a))
    (s : StackInGroupoids.Hom D (twoFibreProductStack a q))
    (hs : Cell(D,D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, s.vcomp (pulledCurves a q)))
    (hρ : IsRepresentableWith (fun _ _ _ => True) (snd(p,q)))
    (V : Scheme.{0}ᵒᵖ) {z z' : P.toSchPseudofunctor.obj ⟨V⟩} (μ ν : z ⟶ z')
    (h : (u.app ⟨V⟩).toFunctor.map μ = (u.app ⟨V⟩).toFunctor.map ν) :
    (x.app ⟨V⟩).toFunctor.map μ = (x.app ⟨V⟩).toFunctor.map ν := by
  let t : StackInGroupoids.Hom D C := s.vcomp (snd(a,q))
  let α : Cell(D,B; a, t.vcomp q) :=
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) a).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hs a ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) s _ a ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s (twoFibreProductComm a q) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) s _ q).symm
  let L : StackInGroupoids.Hom P (twoFibreProductStack p q) :=
    twoFibreProductLift.{0,1} p q x (u.vcomp t) (e ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u α ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) u t q).symm)
  have he : (L.app ⟨V⟩).toFunctor.map μ = (L.app ⟨V⟩).toFunctor.map ν :=
    faithful_of_representable (X := twoFibreProductStack p q) (Y := C)
      (j := snd(p,q)) hρ _ _ (congrArg (t.app ⟨V⟩).toFunctor.map h)
  exact congrArg ((fst(p,q)).app ⟨V⟩).toFunctor.map he

/-- The product map to the two curve bases is representable when each
pulled-back curve has a section and the universal projections are representable. -/
theorem prestableProduct_representable {M N D P S : StackInGroupoids.{0}}
    (x : StackInGroupoids.Hom P M) (y : StackInGroupoids.Hom P N)
    {r : StackInGroupoids.Hom M S} {s : StackInGroupoids.Hom N S}
    (xy : IsTwoCartesian x y r s)
    (u : StackInGroupoids.Hom P D) (hP : IsDeligneMumford P) (hD : IsAlgebraicStack D)
    (hx : ∀ (V : Scheme.{0}ᵒᵖ) {z z' : P.toSchPseudofunctor.obj ⟨V⟩} (μ ν : z ⟶ z'),
      (u.app ⟨V⟩).toFunctor.map μ = (u.app ⟨V⟩).toFunctor.map ν →
      (x.app ⟨V⟩).toFunctor.map μ = (x.app ⟨V⟩).toFunctor.map ν)
    (hy : ∀ (V : Scheme.{0}ᵒᵖ) {z z' : P.toSchPseudofunctor.obj ⟨V⟩} (μ ν : z ⟶ z'),
      (u.app ⟨V⟩).toFunctor.map μ = (u.app ⟨V⟩).toFunctor.map ν →
      (y.app ⟨V⟩).toFunctor.map μ = (y.app ⟨V⟩).toFunctor.map ν) :
    IsRepresentableWith (fun _ _ _ => True) u := by
  obtain ⟨Q,h,h₁,h₂⟩ := xy
  apply isRepresentableWith_of_faithful u hP hD
  intro V
  let L := (twoFibreProductLift.{0,1} r s x y
    (TwoCartesianSquareAt.mk Q h h₁ h₂).comm).app ⟨V⟩
  have : L.toFunctor.IsEquivalence := twoCartesianSquareAt_lift_app_isEquivalence Q x y h h₁ h₂ ⟨V⟩
  constructor
  intro z z' μ ν he
  apply L.toFunctor.map_injective
  exact CategoricalPullback.hom_ext (hx V μ ν he) (hy V μ ν he)

end HodgeAtoms.Stack
