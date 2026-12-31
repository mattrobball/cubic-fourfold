module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_lift
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)



local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The identity lift of the folded base preserves the original atlas cell. -/
theorem bigJFixed_fold_base {S T : StackInGroupoids.{u}}
    (A : SmoothAtlas (St S)) (B : SmoothAtlas (St T)) {h : St T ⟶ St S}
    (m : B.U ⟶ A.U) (z : SchemeMap m ≫ A.map ≅ B.map ≫ h)
    (i : B.U ⟶ B.U) (r p : B.U ⟶ A.U)
    (I : SchemeMap i ≫ B.map ≅ B.map ≫ 𝟙 (St T))
    (R : SchemeMap r ≫ A.map ≅ B.map ≫ h) (P : SchemeMap p ≫ A.map ≅ B.map ≫ h)
    (hi : i = 𝟙 B.U) (hr : r = m) (hp : p = m)
    (hR : HEq R z) (hP : HEq P z) :
    let u : (SchemeMap (𝟙 B.U) : St (schemeStack B.U) ⟶ St (schemeStack B.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id B.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj B.U)
    HEq I (whiskerRightIso u B.map ≪≫ (leftUnitor (B := SchPseudofunctor.{u}) B.map) ≪≫ (rightUnitor (B := SchPseudofunctor.{u}) B.map).symm) →
    i ≫ r = p ∧ ∃ (t : SchemeMap i ≫ B.map ≅ B.map)
        (d : SchemeMap i ≫ SchemeMap r ≅ SchemeMap p),
      t ≪≫ (rightUnitor (B := SchPseudofunctor.{u}) B.map).symm = I ∧
      (α_ (SchemeMap i) (SchemeMap r) A.map) ≪≫ whiskerLeftIso (SchemeMap i) R ≪≫
        (α_ (SchemeMap i) B.map h).symm ≪≫ whiskerRightIso t h =
          whiskerRightIso d A.map ≪≫ P := by
  subst i r p
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hP
  intro u hI
  refine ⟨Category.id_comp _, whiskerRightIso u B.map ≪≫ (leftUnitor (B := SchPseudofunctor.{u}) B.map),
    whiskerRightIso u (SchemeMap m) ≪≫ (leftUnitor (B := SchPseudofunctor.{u}) (SchemeMap m)), by erw [CategoryTheory.Iso.trans_assoc]; exact (eq_of_heq hI).symm, ?_⟩
  have aux {W X Y Z : SchPseudofunctor.{u}} {j : W ⟶ W}
      (a : W ⟶ X) (b : W ⟶ Z) (c : X ⟶ Y) (d : Z ⟶ Y) (e : j ≅ 𝟙 W)
      (k : a ≫ c ≅ b ≫ d) :
      (α_ j a c) ≪≫ whiskerLeftIso j k ≪≫ (α_ j b d).symm ≪≫
        whiskerRightIso (whiskerRightIso e b ≪≫ (λ_ b)) d =
        whiskerRightIso (whiskerRightIso e a ≪≫ (λ_ a)) c ≪≫ k := by
    apply CategoryTheory.Iso.ext
    simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    calc
      _ = (α_ j a c).hom ≫ (j ◁ k.hom ≫ e.hom ▷ (b ≫ d)) ≫ (λ_ (b ≫ d)).hom := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  exact aux (SchemeMap m) B.map A.map h u _
end HodgeAtoms.Stack
