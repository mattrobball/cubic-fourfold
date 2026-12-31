module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.degree_one
public section
set_option autoImplicit false
set_option synthInstance.maxSize 512
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- The signed inverse sends the top cycle to minus the dual of the
projection onto the conormal term. -/
theorem markedSignedComponent
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {v : Sheaf.RingedToposMorphism R S}
    [(Sheaf.modulePullback R S v).Additive]
    {M G : SheafOfModules.{w} (ringCatSheaf S)} {d : M ⟶ G} (Ξ : TwoTermDualData R S v d)
    :
    let X := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).obj (Arrow.mk d)
    let dual := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))
    let s : ((sheafCochainDual S).obj (op X)).X 1 ≅ dual.obj (op (X.X (-1))) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    doubleInclusion (Arrow.mk (dual.map d.op)) ≫ Ξ.dualIso.inv.f 1 ≫ s.hom =
      -dual.map (HomologicalComplex.doubleXIso₀ d
        (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom.op := by
  intro X dual s
  have h := Ξ.comp_dual_map_one (𝟙 X)
  simp only [op_id, (sheafCochainDual S).map_id (op X), HomologicalComplex.id_f, Category.id_comp] at h
  exact h

/-- Comparing the two signed top components cancels both signs and
determines the transported cycle by the underlying dual comparison. -/
theorem markedDualReindexCancel {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {M X Y Z : C} {N X' Y' Z' W : D}
    (x : M ⟶ X) (a : X ⟶ Y) (b : Y ⟶ Z) (j : M ⟶ Z)
    (z : N ⟶ X') (u : X' ⟶ Y') (v : Y' ⟶ Z') (c : Z' ⟶ W) (k : N ⟶ W)
    (w : F.obj X ⟶ X') (p : F.obj Y ⟶ Z') (l : F.obj Z ⟶ W) (m : F.obj M ⟶ N)
    [Mono u] [Mono v] [Mono c]
    (h₁ : x ≫ a ≫ b = -j) (h₂ : z ≫ u ≫ v ≫ c = -k)
    (hw : F.map a ≫ p = w ≫ u ≫ v) (hp : p ≫ c = F.map b ≫ l)
    (hm : m ≫ k = F.map j ≫ l) :
    F.map x ≫ w = m ≫ z := by
  apply (cancel_mono (u ≫ v ≫ c)).mp
  rw [Category.assoc, Category.assoc m, h₂, ← Category.assoc u v c, ← Category.assoc w, ← hw,
    Category.assoc, hp, ← Category.assoc (F.map a), ← F.map_comp, ← Category.assoc,
    ← F.map_comp, h₁, F.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, hm]

end HodgeAtoms.Stack
