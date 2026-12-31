module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_mono
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_atlas
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_cech
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
set_option backward.isDefEq.respectTransparency false

open Pretriangulated Limits

/-- Transport a distinguished triangle along a square over a functor isomorphic to the identity. -/
theorem verticalTriangleOfCube {C : Type*} [Category* C]
    [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {P : C ⥤ C} (U : P ≅ 𝟭 C) {X Y A B Z : C}
    (v : X ⟶ Y) (L : P.obj X ⟶ A) (t : A ⟶ B) (R : P.obj Y ⟶ B)
    {a : Z ⟶ A} {b : B ⟶ Z⟦(1 : ℤ)⟧}
    (hL : IsIso L) (hR : IsIso R) (ht : Triangle.mk a t b ∈ distTriang _)
    (hc : P.map v ≫ R = L ≫ t) :
    ∃ (k : Z ⟶ X) (w : Y ⟶ Z⟦(1 : ℤ)⟧), Triangle.mk k v w ∈ distTriang _ := by
  let l := asIso (U.inv.app X ≫ L)
  let r := asIso (U.inv.app Y ≫ R)
  refine ⟨a ≫ l.inv, r.hom ≫ b, isomorphic_distinguished _ ht _
    (Triangle.isoMk _ _ (Iso.refl _) l r ?_ ?_ ?_)⟩
  · simp
  · change v ≫ U.inv.app Y ≫ R = (U.inv.app X ≫ L) ≫ t
    rw [Category.assoc, ← hc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ R) (U.inv.naturality v)
  · simp

attribute [local irreducible] dmStackDerivedPullback Sheaf.ringedToposTotalLeftPullback
set_option cleanup.letToHave false

/-- On arbitrary presentations, smooth change of base has a cotangent fibre
with vanishing negative cohomology. -/
theorem verticalRelativeCotangentTriangle {M B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {p : St[M] ⟶ St[B]} {q : St[M] ⟶ St[C]} (i : St[C] ⟶ St[B])
    (e : 𝟙 St[M] ≫ p ≅ q ≫ i)
    (I : RelativeDmCotangentPresentation p) (J : RelativeDmCotangentPresentation q)
    (hi : IsRepresentableWith (HoldsViaSome @Smooth) i) :
    ∃ (Z : DerivedCategory (SheafOfModules.{1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing St[M]))))
      (_ : Z.IsGE 0) (a : Z ⟶ I.cotangentObject hM hB)
      (b : J.cotangentObject hM hC ⟶ Z⟦(1 : ℤ)⟧),
      Triangle.mk a ((dmDerivedPullbackIdentityIso M hM).inv.app (I.cotangentObject hM hB) ≫
        (RelativeDmCotangentDescent hM hM hB hC p q (𝟙 _) i e I J).val) b ∈ distTriang _ := by
  have hr : IsRepresentableWith (fun _ _ _ => True) i := by
    obtain ⟨a,b,c⟩ := (isRepresentableWith_iff _).mp hi
    exact (isRepresentableWith_iff _).mpr ⟨a,b,fun U u => ⟨(c U u).choose,trivial⟩⟩
  refine Exists.elim (verticalCotangentTransitivity hM hC hB q i hr I.base) fun G hG => ?_
  refine Exists.elim hG fun F hF => ?_
  refine Nonempty.elim hF fun T => ?_
  refine ⟨T.pullback, verticalCompositePullbackGE T hi, ?_⟩
  have ht : Triangle.mk T.first
      (relativeDmCotangentChangeBaseMap i _ T.chartComparison hM hC hB)
      T.transitivity ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    have hd := T.distinguished
    rw [T.middle_eq, T.boundary_eq] at hd
    exact hd
  rw [relativeDmCotangentChangeBaseMap_eq_descent] at ht
  let d := e ≪≫ (ρ_ (q ≫ i)).symm
  let w := λ_ q ≪≫ (ρ_ q).symm
  let U : dmStackDerivedPullback (𝟙 St[M]) hM hM ≅ 𝟭 _ := dmDerivedPullbackIdentityIso M hM
  let L := (RelativeDmCotangentDescent hM hM hB hB p (q ≫ i) (𝟙 _) (𝟙 _) d I F).val
  have hL := isIso_relativeDmCotangentDescent_of_equiv hM hM hB hB p (q ≫ i)
    (Pseudofunctor.StrongTrans.id St[M]) (StackInGroupoids.Hom.isFiberwiseEquiv_id M)
    (Pseudofunctor.StrongTrans.id St[B]) (StackInGroupoids.Hom.isFiberwiseEquiv_id B) d I F
  let v := U.inv.app (I.cotangentObject hM hB) ≫
    (RelativeDmCotangentDescent hM hM hB hC p q (𝟙 _) i e I J).val
  let t := U.inv.app (F.cotangentObject hM hB) ≫
    (RelativeDmCotangentDescent hM hM hB hC (q ≫ i) q (𝟙 _) i (λ_ (q ≫ i)) F G).val
  let R := (RelativeDmCotangentDescent hM hM hC hC q q (𝟙 _) (𝟙 _) w J G).val
  have hc : (dmStackDerivedPullback (𝟙 St[M]) hM hM).map v ≫ R = L ≫ t := by
    refine verticalCotangentCube hM hM hB hC hB hC (F := 𝟙 St[M]) (a := 𝟙 St[B]) (l := 𝟙 St[C]) (j := i) (b := i) (ρ := q ≫ i) (σ := q) e w d (λ_ (q ≫ i))
      (λ_ i ≪≫ (ρ_ i).symm) ?_ I J F G
    exact verticalIdentityCube (D := SchPseudofunctor.{0}) p q i e
  have hR := isIso_relativeDmCotangentDescent_of_equiv hM hM hC hC q q
    (Pseudofunctor.StrongTrans.id St[M]) (StackInGroupoids.Hom.isFiberwiseEquiv_id M)
    (Pseudofunctor.StrongTrans.id St[C]) (StackInGroupoids.Hom.isFiberwiseEquiv_id C) w J G
  exact verticalTriangleOfCube (P := dmStackDerivedPullback (𝟙 St[M]) hM hM)
    (X := I.cotangentObject hM hB) (Y := J.cotangentObject hM hC)
    (A := F.cotangentObject hM hB) (B := G.cotangentObject hM hC)
    U v L t R hL hR ht hc

end HodgeAtoms.Stack
