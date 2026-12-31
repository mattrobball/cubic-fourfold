module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_restriction_coherence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.inverse_intertwiner

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

variable {S : Scheme.{0}} {X Z₁ Z₂ : StackInGroupoids.{0}}
  {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
  {A : Cones.PointedContractingA1Action X Z₁ πZ₁ πX}
  {B : Cones.PointedContractingA1Action X Z₂ πZ₂ πX}
  (φ : Cones.EquivariantMorphism A B)
  [hφ : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ, ((φ.φ.app a).toFunctor).IsEquivalence]

local notation "Fib(" T ")" => Cat.Hom.toFunctor (φ.φ.app (LocallyDiscrete.mk (op T)))
local notation "Inv(" T ")" =>
  Functor.inv (Cat.Hom.toFunctor (φ.φ.app (LocallyDiscrete.mk (op T))))
local notation "Cou(" T ")" => Equivalence.counitIso (Functor.asEquivalence
  (Cat.Hom.toFunctor (φ.φ.app (LocallyDiscrete.mk (op T)))))
local notation "Uni(" T ")" => Equivalence.unitIso (Functor.asEquivalence
  (Cat.Hom.toFunctor (φ.φ.app (LocallyDiscrete.mk (op T)))))

/-- The equivariant inverse of an equivariant morphism that is an equivalence on every fibre. -/
private def equivariantInvOfEquivariantMorphism : Cones.EquivariantMorphism B A := by
  let eqv := φ.φ.equivalenceOfIsEquivalence
  let ψ := eqv.inv
  let oψ : ψ ≫ πZ₁ ≅ πZ₂ := Bicategory.whiskerLeftIso ψ φ.overX.symm ≪≫
    (Bicategory.associator ψ φ.φ πZ₂).symm ≪≫
    Bicategory.whiskerRightIso eqv.counit πZ₂ ≪≫ Bicategory.leftUnitor πZ₂
  let zψ : B.zeroSection ≫ ψ ≅ A.zeroSection :=
    Bicategory.whiskerRightIso φ.zeroMod.symm ψ ≪≫
      Bicategory.associator A.zeroSection φ.φ ψ ≪≫
      Bicategory.whiskerLeftIso A.zeroSection eqv.unit.symm ≪≫
      Bicategory.rightUnitor A.zeroSection
  refine
    { φ := ψ,
      overX := oψ,
      zeroMod := zψ,
      actMod := fun T s => inverseIntertwiner (Fib(T)) (φ.actMod T s),
      actMod_natural := ?natural,
      respectUnit := ?unit,
      respectZero := ?zero,
      respectAssoc := ?assoc }
  case natural =>
    intro T T' f s w
    haveI : IsGroupoid (Z₂.toSchPseudofunctor.obj ⟨op T'⟩) := Z₂.isGroupoid T'
    exact inverseIntertwiner_restrict (Fib(T)) (Fib(T'))
      (Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor
      (Z₂.toSchPseudofunctor.map f.op.toLoc).toFunctor
      (Cat.Hom.toNatIso (φ.φ.naturality f.op.toLoc))
      (ψ.naturality f.op.toLoc).hom.toNatTrans
      (φ.actMod T s) (φ.actMod T' (f.appTop s))
      (fun y => Cones.scalarActionPullbackAt πZ₁ πX A.action f s (A.restrictSection f s) y)
      (fun y => Cones.scalarActionPullbackAt πZ₂ πX B.action f s (B.restrictSection f s) y)
      (fun m => Cones.scalarActionPullbackAt_naturality B f s m)
      (fun y => φ.actMod_natural f s y)
      (fun y => Pseudofunctor.StrongTrans.map_equivalenceOfIsEquivalence_inv_naturality_hom_app_comp
        φ.φ f.op.toLoc y)
      w
  case unit =>
    intro T w
    haveI : IsGroupoid (Z₂.toSchPseudofunctor.obj ⟨op T⟩) := Z₂.isGroupoid T
    exact inverseIntertwiner_unit (Fib(T)) (φ.actMod T 1) (A.unitIso T) (B.unitIso T)
      (fun y => φ.respectUnit T y) w
  case zero =>
    intro T w
    haveI : IsGroupoid (Z₂.toSchPseudofunctor.obj ⟨op T⟩) := Z₂.isGroupoid T
    exact inverseIntertwiner_zero (Fib(T)) (φ.actMod T 0)
      (πZ₁.app ⟨op T⟩).toFunctor (πZ₂.app ⟨op T⟩).toFunctor
      (A.zeroSection.app ⟨op T⟩).toFunctor (B.zeroSection.app ⟨op T⟩).toFunctor
      (A.zeroIso T) (B.zeroIso T)
      ({ hom := (φ.zeroMod.hom.as.app ⟨op T⟩).toNatTrans
         inv := (φ.zeroMod.inv.as.app ⟨op T⟩).toNatTrans
         hom_inv_id := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans) φ.zeroMod.hom_inv_id
         inv_hom_id := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans) φ.zeroMod.inv_hom_id } :
        (A.zeroSection.app ⟨op T⟩).toFunctor ⋙ Fib(T) ≅ (B.zeroSection.app ⟨op T⟩).toFunctor)
      (φ.overX.hom.as.app ⟨op T⟩).toNatTrans
      (fun y => (φ.overX.inv.as.app ⟨op T⟩).toNatTrans.app y)
      (fun y => congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app y) φ.overX.hom_inv_id)
      (fun y => φ.respectZero T y)
      (fun w => (oψ.hom.as.app ⟨op T⟩).toNatTrans.app w)
      (fun w => congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))
      (fun x => (zψ.hom.as.app ⟨op T⟩).toNatTrans.app x)
      (fun x => congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))
      w
  case assoc =>
    intro T s t w
    haveI : IsGroupoid (Z₂.toSchPseudofunctor.obj ⟨op T⟩) := Z₂.isGroupoid T
    exact inverseIntertwiner_assoc (Fib(T)) (φ.actMod T s) (φ.actMod T t) (φ.actMod T (s * t))
      (A.assocIso T s t) (B.assocIso T s t) (fun y => φ.respectAssoc T s t y) w

omit hφ in
/-- An equivariant morphism of pointed contracting actions that is an equivalence on every fibre
has an equivariant inverse, compatibly with the structure maps to the base stack. -/
theorem Cones.EquivariantMorphism.exists_inverse
    [hφinst : ∀ T : Scheme.{0}, ((φ.φ.app ⟨op T⟩).toFunctor).IsEquivalence] :
    ∃ (ψ : Cones.EquivariantMorphism B A)
      (η : φ.φ ≫ ψ.φ ≅ 𝟙 Z₁.toSchPseudofunctor)
      (ε : ψ.φ ≫ φ.φ ≅ 𝟙 Z₂.toSchPseudofunctor),
      (Bicategory.whiskerLeftIso ψ.φ φ.overX.symm ≪≫
        (Bicategory.associator ψ.φ φ.φ πZ₂).symm ≪≫ Bicategory.whiskerRightIso ε πZ₂ ≪≫
        Bicategory.leftUnitor πZ₂) = ψ.overX ∧
      (Bicategory.whiskerLeftIso φ.φ ψ.overX.symm ≪≫
        (Bicategory.associator φ.φ ψ.φ πZ₁).symm ≪≫ Bicategory.whiskerRightIso η πZ₁ ≪≫
        Bicategory.leftUnitor πZ₁) = φ.overX := by
  haveI : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ, ((φ.φ.app a).toFunctor).IsEquivalence :=
    fun a => hφinst a.as.unop
  let eqv := φ.φ.equivalenceOfIsEquivalence
  refine ⟨equivariantInvOfEquivariantMorphism φ, eqv.unit.symm, eqv.counit, rfl, ?_⟩
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  obtain ⟨⟨T⟩⟩ := a
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext z
  let p₁ := (πZ₁.app ⟨op T⟩).toFunctor
  let p₂ := (πZ₂.app ⟨op T⟩).toFunctor
  let ov := (φ.overX.hom.as.app ⟨op T⟩).toNatTrans
  have hl : ((Bicategory.whiskerLeftIso φ.φ (equivariantInvOfEquivariantMorphism φ).overX.symm ≪≫
        (Bicategory.associator φ.φ (equivariantInvOfEquivariantMorphism φ).φ πZ₁).symm ≪≫
        Bicategory.whiskerRightIso eqv.unit.symm πZ₁ ≪≫
        Bicategory.leftUnitor πZ₁).hom.as.app ⟨op T⟩).toNatTrans.app z =
      (p₂.map ((Cou(T)).inv.app ((Fib(T)).obj z)) ≫
        ov.app ((Inv(T)).obj ((Fib(T)).obj z))) ≫ p₁.map ((Uni(T)).inv.app z) := by
    simp [equivariantInvOfEquivariantMorphism, eqv, p₁, p₂, ov,
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_unit_inv_as_app,
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_counit_inv_as_app]
    have key : ∀ {C : Type 1} [Category.{0} C] {x y v w : C} (a a' : x ⟶ y) (b : y ⟶ v)
        (c c' : v ⟶ w), a = a' → c = c' → a ≫ b ≫ c = a' ≫ b ≫ c' := by
      intro C _ x y v w a a' b c c' h₁ h₂
      rw [h₁, h₂]
    refine key _ _ _ _ _ ?_ ?_
    · exact Category.id_comp _
    · exact (Category.id_comp _).trans (Category.comp_id _)
  refine hl.trans ?_
  have n1 : p₂.map ((Fib(T)).map ((Uni(T)).inv.app z)) ≫ ov.app z =
      ov.app ((Inv(T)).obj ((Fib(T)).obj z)) ≫ p₁.map ((Uni(T)).inv.app z) :=
    ov.naturality ((Uni(T)).inv.app z)
  have h1 : (Fib(T)).map ((Uni(T)).inv.app z) = (Cou(T)).hom.app ((Fib(T)).obj z) :=
    ((Functor.asEquivalence Fib(T)).counit_app_functor z).symm
  have h2 : p₂.map ((Cou(T)).inv.app ((Fib(T)).obj z)) ≫
      p₂.map ((Cou(T)).hom.app ((Fib(T)).obj z)) = 𝟙 _ := by
    erw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact p₂.map_id _
  erw [Category.assoc, ← n1, h1, ← Category.assoc, h2]
  exact Category.id_comp _

end HodgeAtoms
