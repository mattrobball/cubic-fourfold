module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology

/-!
# Classes of cycles under exact functors

An exact functor takes the map to homology in degree one given by a cycle to the one given by the
image of the cycle.
-/

public section

set_option autoImplicit false

universe v u w v' u' w'

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

/-- The image under an additive functor of a map killed by a differential is killed by the
differential. -/
theorem map_cycle_d (G : A ⥤ B) [G.Additive] (K : CochainComplex A ℤ) {T : A} (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) :
    G.map x ≫ ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2 = 0 :=
  (G.map_comp x (K.d 1 2)).symm.trans ((congrArg G.map hx).trans (G.map_zero _ _))

/-- An exact functor takes the map to homology given by a cycle to the one given by its image. -/
theorem cycleClass_functor (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (K : CochainComplex A ℤ) {T : A} (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) :
    cycleClass ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (G.map x)
        (map_cycle_d G K x hx) ≫ ((K.sc 1).mapHomologyIso G).hom = G.map (cycleClass K x hx) := by
  have h₁ : ((K.sc 1).map G).homologyπ ≫ ((K.sc 1).mapHomologyIso G).hom =
      ((K.sc 1).mapCyclesIso G).hom ≫ G.map (K.sc 1).homologyπ :=
    Stacks.Homology.mapHomologyIso_homologyπ (K.sc 1) G
  have h₂ : ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).liftCycles (G.map x) 2 (by simp)
      (map_cycle_d G K x hx) ≫ ((K.sc 1).mapCyclesIso G).hom =
        G.map (K.liftCycles x 2 (by simp) hx) := by
    have : Mono (G.map (K.sc 1).iCycles) := inferInstance
    apply (cancel_mono (G.map (K.sc 1).iCycles)).1
    rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles, ← G.map_comp]
    exact (HomologicalComplex.liftCycles_i _ _ _ _ _).trans
      (congrArg G.map (K.liftCycles_i x 2 (by simp) hx)).symm
  rw [cycleClass_eq, cycleClass_eq, G.map_comp, ← h₂, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) h₁

variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]

/-- For an exact functor, the map to homology in the derived category given by the image of a cycle
is, up to the commutation of the functor with homology, the image of the map given by the cycle. -/
theorem derivedCycleClass_functor (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (K : CochainComplex A ℤ) {T : A} (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) :
    derivedCycleClass ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (G.map x)
        (map_cycle_d G K x hx) ≫
      (DerivedCategory.homologyFunctor B 1).map (G.mapDerivedCategoryFactors.inv.app K) ≫
        (G.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app (DerivedCategory.Q.obj K) =
      G.map (derivedCycleClass K x hx) := by
  rw [Functor.mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj, derivedCycleClass_eq,
    derivedCycleClass_eq, G.map_comp,
    ← cycleClass_functor G K x hx]
  simp only [Category.assoc]
  congr 1
  have h₁ : (DerivedCategory.homologyFunctor B 1).map (G.mapDerivedCategoryFactors.inv.app K) ≫
      (DerivedCategory.homologyFunctor B 1).map (G.mapDerivedCategoryFactors.hom.app K) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [reassoc_of% h₁]
  exact Iso.inv_hom_id_app_assoc (DerivedCategory.homologyFunctorFactors B 1) _ _

/-- The same for a complex representing an object of the derived category. -/
theorem derivedCycleClass_functor_rep (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (K : CochainComplex A ℤ) {X : DerivedCategory A}
    (e : DerivedCategory.Q.obj K ⟶ X) {T : A} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) :
    derivedCycleClass ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (G.map x)
        (map_cycle_d G K x hx) ≫
      (DerivedCategory.homologyFunctor B 1).map
        (G.mapDerivedCategoryFactors.inv.app K ≫ G.mapDerivedCategory.map e) ≫
        (G.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app X =
      G.map (derivedCycleClass K x hx ≫ (DerivedCategory.homologyFunctor A 1).map e) := by
  rw [G.map_comp, ← derivedCycleClass_functor G K x hx, Functor.map_comp, Category.assoc,
    Category.assoc, Category.assoc]
  exact congrArg (fun q => _ ≫ _ ≫ q) ((G.mapDerivedCategoryCompHomologyFunctorIso 1).hom.naturality e)

end HodgeAtoms
