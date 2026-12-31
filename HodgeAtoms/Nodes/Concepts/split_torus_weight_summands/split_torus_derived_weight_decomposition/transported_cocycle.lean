module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# The cocycle equation of an action descent, read on a single face
-/

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {X₀ X₁ X₂ : StackInGroupoids.{u}} (h₀ : IsDeligneMumford X₀)
  (h₁ : IsDeligneMumford X₁) (h₂ : IsDeligneMumford X₂)
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₀)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₁)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X₂)]

private theorem equalityAppIso_hom_trans {Y Z : StackInGroupoids.{u}}
    {f g k : StackInGroupoids.Hom Y Z} (h : f = g) (h' : g = k) (hZ : IsDeligneMumford Z)
    (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)]
    (E : DerivedCategory (DifferentialStackModules Z)) :
    (dmStackDerivedPullbackEqualityAppIso f g h hZ hY E).hom ≫
        (dmStackDerivedPullbackEqualityAppIso g k h' hZ hY E).hom =
      (dmStackDerivedPullbackEqualityAppIso f k (h.trans h') hZ hY E).hom := by
  subst h h'
  simp only [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom, Category.comp_id]

private theorem equalityAppIso_hom_eq_twoMorphism {Y Z : StackInGroupoids.{u}}
    {f g : StackInGroupoids.Hom Y Z} (h : f = g) (hZ : IsDeligneMumford Z)
    (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)]
    (E : DerivedCategory (DifferentialStackModules Z)) :
    (dmStackDerivedPullbackEqualityAppIso f g h hZ hY E).hom =
      (dmEtaleDerivedTwoMorphism hZ hY (eqToIso h)).hom.app E := by
  subst h
  rw [dmStackDerivedPullbackEqualityAppIso_rfl]
  exact (dmEtaleDerivedTwoMorphism_refl_app hZ hY f E).symm

private theorem squareIso_hom {d d' : StackInGroupoids.Hom X₂ X₁}
    {g g' : StackInGroupoids.Hom X₁ X₀}
    (h : Pseudofunctor.StrongTrans.vcomp d g = Pseudofunctor.StrongTrans.vcomp d' g')
    (E : DerivedCategory (DifferentialStackModules X₀)) :
    (dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ h E).hom =
      (dmDerivedPullbackCompIso g d h₀ h₁ h₂).inv.app E ≫
        (dmStackDerivedPullbackEqualityAppIso _ _ h h₀ h₂ E).hom ≫
        (dmDerivedPullbackCompIso g' d' h₀ h₁ h₂).hom.app E := by
  rw [← dmDerivedPullbackSquareIso_hom h₀ h₁ h₁ h₂ h E, Iso.inv_hom_id_app_assoc]

private theorem squareIso_hom_trans {d d' d'' : StackInGroupoids.Hom X₂ X₁}
    {g g' g'' : StackInGroupoids.Hom X₁ X₀}
    (h : Pseudofunctor.StrongTrans.vcomp d g = Pseudofunctor.StrongTrans.vcomp d' g')
    (h' : Pseudofunctor.StrongTrans.vcomp d' g' = Pseudofunctor.StrongTrans.vcomp d'' g'')
    (E : DerivedCategory (DifferentialStackModules X₀)) :
    (dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ h E).hom ≫
        (dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ h' E).hom =
      (dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ (h.trans h') E).hom := by
  simp only [squareIso_hom, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% (equalityAppIso_hom_trans h h' h₀ h₂ E)]

private theorem squareIso_hom_self {d : StackInGroupoids.Hom X₂ X₁}
    {g : StackInGroupoids.Hom X₁ X₀}
    (h : Pseudofunctor.StrongTrans.vcomp d g = Pseudofunctor.StrongTrans.vcomp d g)
    (E : DerivedCategory (DifferentialStackModules X₀)) :
    (dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ h E).hom = 𝟙 _ := by
  rw [squareIso_hom]
  rw [dmStackDerivedPullbackEqualityAppIso_rfl]
  simp only [Iso.refl_hom, Category.id_comp, Iso.inv_hom_id_app]
  rfl

/-- The cocycle equation of an action descent, rewritten as an equation between pull-backs along
one face: the two comparisons between faces are isomorphisms of functors. -/
theorem dmDerivedCocycleIso_faces {p a : StackInGroupoids.Hom X₁ X₀}
    {d₀ d₁ d₂ : StackInGroupoids.Hom X₂ X₁}
    (H₀₁ : Pseudofunctor.StrongTrans.vcomp d₁ p = Pseudofunctor.StrongTrans.vcomp d₀ p)
    (H₀₂ : Pseudofunctor.StrongTrans.vcomp d₀ a = Pseudofunctor.StrongTrans.vcomp d₂ p)
    (H₂₁ : Pseudofunctor.StrongTrans.vcomp d₂ a = Pseudofunctor.StrongTrans.vcomp d₁ a)
    (hap : a = p)
    (E : DerivedCategory (DifferentialStackModules X₀))
    (θ : (dmStackDerivedPullback p h₀ h₁).obj E ≅ (dmStackDerivedPullback a h₀ h₁).obj E)
    (hθ : (dmStackDerivedPullback d₁ h₁ h₂).mapIso θ =
      dmDerivedCocycleIso h₀ h₁ h₂ inferInstance inferInstance inferInstance H₀₁ H₀₂ H₂₁ E θ) :
    ∃ (θm : dmStackDerivedPullback p h₀ h₁ ⋙ dmStackDerivedPullback d₀ h₁ h₂ ≅
        dmStackDerivedPullback p h₀ h₁ ⋙ dmStackDerivedPullback d₁ h₁ h₂)
      (θb : dmStackDerivedPullback p h₀ h₁ ⋙ dmStackDerivedPullback d₀ h₁ h₂ ≅
        dmStackDerivedPullback p h₀ h₁ ⋙ dmStackDerivedPullback d₂ h₁ h₂),
      θm.hom.app E ≫ (dmStackDerivedPullback d₁ h₁ h₂).map
          (θ.hom ≫ (dmStackDerivedPullbackEqualityAppIso a p hap h₀ h₁ E).hom) ≫
          θm.inv.app E =
        (dmStackDerivedPullback d₀ h₁ h₂).map
            (θ.hom ≫ (dmStackDerivedPullbackEqualityAppIso a p hap h₀ h₁ E).hom) ≫
          θb.hom.app E ≫
          (dmStackDerivedPullback d₂ h₁ h₂).map
            (θ.hom ≫ (dmStackDerivedPullbackEqualityAppIso a p hap h₀ h₁ E).hom) ≫
          θb.inv.app E := by
  subst a
  let T : ∀ {d d' : StackInGroupoids.Hom X₂ X₁},
      Pseudofunctor.StrongTrans.vcomp d p = Pseudofunctor.StrongTrans.vcomp d' p →
      (dmStackDerivedPullback p h₀ h₁ ⋙ dmStackDerivedPullback d h₁ h₂ ≅
        dmStackDerivedPullback p h₀ h₁ ⋙ dmStackDerivedPullback d' h₁ h₂) := fun h =>
    (dmDerivedPullbackCompIso p _ h₀ h₁ h₂).symm ≪≫
      dmEtaleDerivedTwoMorphism h₀ h₂ (eqToIso h) ≪≫ dmDerivedPullbackCompIso p _ h₀ h₁ h₂
  have hT : ∀ {d d' : StackInGroupoids.Hom X₂ X₁}
      (h : Pseudofunctor.StrongTrans.vcomp d p = Pseudofunctor.StrongTrans.vcomp d' p),
      (T h).hom.app E = (dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ h E).hom := by
    intro d d' h
    rw [squareIso_hom, equalityAppIso_hom_eq_twoMorphism]
    rfl
  have hTinv : ∀ {d d' : StackInGroupoids.Hom X₂ X₁}
      (h : Pseudofunctor.StrongTrans.vcomp d p = Pseudofunctor.StrongTrans.vcomp d' p),
      (T h).inv.app E = (dmDerivedPullbackSquareIso h₀ h₁ h₁ h₂ h.symm E).hom := by
    intro d d' h
    apply (cancel_epi ((T h).hom.app E)).mp
    rw [Iso.hom_inv_id_app, hT, squareIso_hom_trans, squareIso_hom_self]
    rfl
  refine ⟨T H₀₁.symm, T H₀₂, ?_⟩
  have hc := congrArg Iso.hom hθ
  rw [dmDerivedCocycleIso_eq] at hc
  simp only [Iso.trans_hom, Functor.mapIso_hom] at hc
  rw [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom, Category.comp_id, hT, hT, hTinv,
    hTinv, hc]
  simp only [Category.assoc]
  rw [reassoc_of% (squareIso_hom_trans h₀ h₁ h₂ H₀₁.symm H₀₁ E), squareIso_hom_self,
    Category.id_comp, squareIso_hom_trans]

end HodgeAtoms
