module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.surviving_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.descent_raised

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)

/-- Values in different models of the glued curve and its piece agree
along a restriction square when the sections compose. -/
theorem bigJFixed_surviving_transport {Q U P : StackInGroupoids.{0}} {X : Scheme.{0}}
    (hY : IsDeligneMumford (schemeStack X))
    (hQ : IsDeligneMumford Q) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (π : StackInGroupoids.Hom U Q) (F : StackInGroupoids.Hom U (schemeStack X))
    (l : StackInGroupoids.Hom P U) (s : StackInGroupoids.Hom Q P)
    {ϖ : StackInGroupoids.Hom P Q} (c : Cell(P, Q; ϖ, l.vcomp π))
    {G : StackInGroupoids.Hom P (schemeStack X)} (ε : Cell(P, schemeStack X; l.vcomp F, G))
    (cs : Cell(Q, Q; Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor, s.vcomp ϖ))
    {u : StackInGroupoids.Hom Q (schemeStack X)}
    (Z : DerivedCategory Mod[schemeStack X])
    {A B : DerivedCategory Mod[Q]} {a : A ⟶ B}
    {i : A ⟶ (R*(π,hQ,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)}
    {j : B ⟶ (R*(ϖ,hQ,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z)}
    (ha : a ≫ j = i ≫ mapRestriction hQ hU hP hY π F l c ε Z)
    {w : A ⟶ (dmStackDerivedPullback u hY hQ).obj Z}
    {b : B ⟶ (dmStackDerivedPullback u hY hQ).obj Z}
    (hb : ∃ η : Cell(Q,schemeStack X; s.vcomp G,u), b = j ≫ mapValue hQ hP hY ϖ G s cs η Z)
    (hw : ∃ η : Cell(Q,schemeStack X; (s.vcomp l).vcomp F,u),
      w = i ≫ mapValue hQ hU hY π F (s.vcomp l)
        (cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s c ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm) η Z) :
    w = a ≫ b := by
  obtain ⟨η,hb⟩ := hb
  obtain ⟨η',hw⟩ := hw
  rw [hw,hb,← Category.assoc,ha,Category.assoc,bigJFixed_restrictedValue,
    schemeStack_cell_eq η' (Bicategory.associator (B := SchPseudofunctor.{0}) s l F ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s ε ≪≫ η)]

end HodgeAtoms.Stack
