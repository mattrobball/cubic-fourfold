module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_survivors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change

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

/-- The value at a composite section is the restriction to the piece followed by the value at the
section of the piece. -/
theorem bigJFixed_restrictedValue {Q U P : StackInGroupoids.{0}} {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (hQ : IsDeligneMumford Q) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (π : StackInGroupoids.Hom U Q) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) (s : StackInGroupoids.Hom Q P)
    {ϖ : StackInGroupoids.Hom P Q} (c : Cell(P, Q; ϖ, l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G))
    (cs : Cell(Q, Q; Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor, s.vcomp ϖ))
    {u : StackInGroupoids.Hom Q Y} (η : Cell(Q, Y; s.vcomp G, u))
    (Z : DerivedCategory Mod[Y]) :
    mapRestriction hQ hU hP hY π F l c ε Z ≫ mapValue hQ hP hY ϖ G s cs η Z =
      mapValue hQ hU hY π F (s.vcomp l)
        (cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm)
        (Bicategory.associator (B := SchPseudofunctor.{0}) s l F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s ε ≪≫ η) Z := by
  have hn1 := (dmDerivedPullbackIdentityIso Q hQ).inv.naturality
    (mapRestriction hQ hU hP hY π F l c ε Z)
  simp only [Functor.id_map] at hn1
  have hn2 := ((dmEtaleDerivedTwoMorphism hQ hQ cs) ≪≫
    dmDerivedPullbackCompIso ϖ s hQ hP hQ).hom.naturality
    (mapRestriction hQ hU hP hY π F l c ε Z)
  simp only [Functor.comp_obj, Functor.comp_map] at hn2
  have hφ := derivedAdj_map_homEquiv_comp_counit
    (DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism ϖ hQ hP)))
    (mapEvaluation hQ hU hP hY π F l c ε Z)
  rw [← mapRestriction_eq] at hφ
  have hcomp := mapEvaluation_comp hQ hU hP hQ hY π F l s c cs ε η Z
  rw [mapValue_eq, mapValue_eq, hcomp, mapEvaluation_eq]
  simp only [← Category.assoc]
  rw [hn1, Category.assoc _ _ (((dmEtaleDerivedTwoMorphism hQ hQ cs) ≪≫
      dmDerivedPullbackCompIso ϖ s hQ hP hQ).hom.app _), hn2,
    Category.assoc _ _ ((dmStackDerivedPullback s hP hQ).map _),
    Category.assoc _ ((dmStackDerivedPullback s hP hQ).map _)
      ((dmStackDerivedPullback s hP hQ).map _),
    ← Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun x => (dmDerivedPullbackIdentityIso Q hQ).inv.app _ ≫
    ((dmEtaleDerivedTwoMorphism hQ hQ cs) ≪≫ dmDerivedPullbackCompIso ϖ s hQ hP hQ).hom.app _ ≫
    (dmStackDerivedPullback s hP hQ).map x ≫
    ((dmDerivedPullbackCompIso G s hY hP hQ).inv.app Z ≫
      (dmEtaleDerivedTwoMorphism hY hQ η).hom.app Z)) hφ

/-- The two evaluation identities for a marking on a piece descend to
the composite section on the glued curve, for any compatible retracts. -/
theorem bigJFixed_survivingValue {Q U P : StackInGroupoids.{0}} {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (hQ : IsDeligneMumford Q) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (π : StackInGroupoids.Hom U Q) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) (s : StackInGroupoids.Hom Q P)
    {ϖ : StackInGroupoids.Hom P Q} (c : Cell(P, Q; ϖ, l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G))
    (cs : Cell(Q, Q; Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor, s.vcomp ϖ))
    {u : StackInGroupoids.Hom Q Y} (η : Cell(Q, Y; s.vcomp G, u))
    (Z : DerivedCategory Mod[Y]) {A B K D : DerivedCategory Mod[Q]}
    (P₀ : Retract A ((R*(π,hQ,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
    (P₁ : Retract B ((R*(ϖ,hQ,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z))) :
    let q := mapRestriction hQ hU hP hY π F l c ε Z
    let z := mapValue hQ hP hY ϖ G s cs η Z
    let v := mapValue hQ hU hY π F (s.vcomp l)
        (cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm)
        (Bicategory.associator (B := SchPseudofunctor.{0}) s l F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s ε ≪≫ η) Z
    ∀ (d : (R*(ϖ,hQ,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z) ⟶ (R*(ϖ,hQ,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z)) (change : (dmStackDerivedPullback u hY hQ).obj Z ⟶ K)
      (inj : D ⟶ K) (out : (dmStackDerivedPullback u hY hQ).obj Z ⟶ D) (w : B ⟶ D),
      q ≫ P₁.r ≫ P₁.i = P₀.r ≫ P₀.i ≫ q →
      d ≫ P₁.r = 0 → Epi (d + P₁.r ≫ P₁.i) →
      P₁.i ≫ z ≫ change = w ≫ inj → d ≫ z ≫ out = 0 →
      P₀.i ≫ v ≫ change = (P₀.i ≫ q ≫ P₁.r ≫ w) ≫ inj ∧
      ∀ b : (R*(π,hQ,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z) ⟶ (R*(π,hQ,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z), b ≫ P₀.r = 0 → b ≫ v ≫ out = 0 := by
  intro q z v d change inj out w hq hd hs hi he
  have hv : q ≫ z = v := bigJFixed_restrictedValue hY hQ hU hP π F l s c ε cs η Z
  simp only [← hv, Category.assoc q]
  exact bigJFixed_surviving_evaluation P₀ P₁ q hq d hd hs z change inj out w hi he

end HodgeAtoms.Stack
