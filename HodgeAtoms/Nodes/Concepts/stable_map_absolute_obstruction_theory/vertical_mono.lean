module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_differential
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

/-- Coherence of the square with identity comparisons at the two ends. -/
theorem verticalIdentityCube {D : Type*} [Bicategory D] {M B C : D}
    (p : M ⟶ B) (q : M ⟶ C) (i : C ⟶ B) (e : 𝟙 M ≫ p ≅ q ≫ i) :
    let F := 𝟙 M
    let d := e ≪≫ (ρ_ (q ≫ i)).symm
    let w := λ_ q ≪≫ (ρ_ q).symm
    Bicategory.whiskerRightIso (ρ_ F ≪≫ (λ_ F).symm) p ≪≫
        ((α_ (𝟙 M) F p) ≪≫ Bicategory.whiskerLeftIso (𝟙 M) d ≪≫
          (α_ (𝟙 M) (q ≫ i) (𝟙 B)).symm ≪≫ Bicategory.whiskerRightIso (λ_ (q ≫ i)) (𝟙 B) ≪≫
          α_ q i (𝟙 B)) =
      ((α_ F (𝟙 M) p) ≪≫ Bicategory.whiskerLeftIso F e ≪≫
        (α_ F q i).symm ≪≫ Bicategory.whiskerRightIso w i ≪≫ α_ q (𝟙 C) i) ≪≫
        Bicategory.whiskerLeftIso q (λ_ i ≪≫ (ρ_ i).symm) := by
  dsimp only
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
  bicategory

/-- Transport injectivity by an identity pullback and an invertible left comparison. -/
theorem verticalMonoOfCube {C D : Type*} [Category C] [Category D]
    (H : C ⥤ D) {P : C ⥤ C} (U : P ≅ 𝟭 C) {X Y A B : C}
    (v : X ⟶ Y) (L : P.obj X ⟶ A) (t : A ⟶ B) (R : P.obj Y ⟶ B)
    (hL : IsIso L) (ht : Mono (H.map t)) (hc : P.map v ≫ R = L ≫ t) :
    Mono (H.map v) := by
  have hcomp : v ≫ U.inv.app Y ≫ R = U.inv.app X ≫ L ≫ t := by
    rw [← hc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ R) (U.inv.naturality v)
  have hm : Mono (H.map v ≫ H.map (U.inv.app Y ≫ R)) := by
    rw [← H.map_comp, hcomp, H.map_comp, H.map_comp]
    infer_instance
  refine ⟨fun {Z} f g he => (cancel_mono (H.map v ≫ H.map (U.inv.app Y ≫ R))).mp ?_⟩
  rw [← Category.assoc, he, Category.assoc]

attribute [local irreducible] dmStackDerivedPullback Sheaf.ringedToposTotalLeftPullback
set_option cleanup.letToHave false

/-- Changing the algebraic base by a representable smooth morphism preserves
degree minus one injectivity for the canonical comparison on arbitrary presentations. -/
theorem verticalRelativeCotangentMono {M B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {p : St[M] ⟶ St[B]} {q : St[M] ⟶ St[C]} (i : St[C] ⟶ St[B])
    (e : 𝟙 St[M] ≫ p ≅ q ≫ i)
    (I : RelativeDmCotangentPresentation p) (J : RelativeDmCotangentPresentation q)
    (hi : IsRepresentableWith (HoldsViaSome @Smooth) i) :
    Mono ((DerivedCategory.homologyFunctor _ (-1)).map
      ((dmDerivedPullbackIdentityIso M hM).inv.app (I.cotangentObject hM hB) ≫
        (RelativeDmCotangentDescent hM hM hB hC p q (𝟙 _) i e I J).val)) := by
  have hr : IsRepresentableWith (fun _ _ _ => True) i := by
    obtain ⟨a,b,c⟩ := (isRepresentableWith_iff _).mp hi
    exact (isRepresentableWith_iff _).mpr ⟨a,b,fun U u => ⟨(c U u).choose,trivial⟩⟩
  refine Exists.elim (verticalCotangentTransitivity hM hC hB q i hr I.base) fun G hG => ?_
  refine Exists.elim hG fun F hF => ?_
  refine Nonempty.elim hF fun T => ?_
  have ht := verticalCompositeCotangentMono T hi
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
  exact verticalMonoOfCube (P := dmStackDerivedPullback (𝟙 St[M]) hM hM)
    (X := I.cotangentObject hM hB) (Y := J.cotangentObject hM hC)
    (A := F.cotangentObject hM hB) (B := G.cotangentObject hM hC)
    (DerivedCategory.homologyFunctor _ (-1)) U v L t R hL ht hc

end HodgeAtoms.Stack
