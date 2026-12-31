module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_torsor
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.section_translation

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- The leg of the marked section square detects equality of fibre arrows. -/
theorem markedSectionConeInjective {S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hF : ∀ V, IsGroupoid (F.obj ⟨V⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (L : Over S ⥤ F.CoGrothendieck)
    (t : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
    (e : map t ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ L)
    (U B : Over S) (p : U ⟶ B) (y : F.obj ⟨op B⟩)
    (ε : L.obj U ⟶ (⟨B, y⟩ : F.CoGrothendieck))
    (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F)
    (H : MarkedSectionSquare F hF hStk L t e U B p y ε c)
    (V : Scheme.{0}) (x : (sliceExtension F).obj ⟨op V⟩)
    (z : (schemeStack B.left).toSchPseudofunctor.obj ⟨op V⟩) :
    Function.Injective (fun θ : x ⟶ (c.app ⟨op V⟩).toFunctor.obj z =>
      (sliceExtensionTotalComparison F).map
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map θ) ≫ H.cone.app ⟨V,z⟩) :=
  (classifyingConeTestEmbedding F hF hStk B y x _ z.down.as
    (H.cone.app ⟨V,z⟩) (H.base ⟨V,z⟩)).1

attribute [local irreducible] sliceExtension sliceExtensionTotalComparison

/-- On a test scheme a labelled translation identifies the two arrows of the marked
classifying square if its group element carries the first section to the second. -/
theorem mixedSectionOnTests {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    let F := quotientSlice G.X (Over.mk (𝟙 S))
    let J := sliceExtensionTotalComparison F
    let L := trivialTorsorFunctor G
    let R := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let d := eqToIso (trivialTorsorFunctor_forget G)
    ∀ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ J ≅ schemeStackTotalFunctor S ⋙ L)
      (B : Over S) (U : F.obj ⟨op B⟩)
      (ε : L.obj U.E ⟶ (⟨B,U⟩ : F.CoGrothendieck))
      (_ : (trivialTorsorPointedFamily G).sec U.E ≫ R.map ε = d.hom.app U.E)
      (hf : ∀ V, IsGroupoid (F.obj ⟨V⟩)) (hs : F.IsStack (Scheme.fppfTopology.over S))
      (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F)
      (H : MarkedSectionSquare F hf hs L n E U.E B U.π U ε c)
      (V : Scheme.{0}),
    let W := LocallyDiscrete.mk (op V)
    let i := Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V
    let s := ((schemeStackMap U.E.hom).app W).toFunctor
    let r := ((schemeStackMap U.π.left).app W).toFunctor
    let N := (n.app W).toFunctor
    let C := (c.app W).toFunctor
    let T := fun x : (schemeStack S).toSchPseudofunctor.obj W =>
      (schemeStackTotalFunctor S).obj ⟨V,x⟩
    letI := U.act
    ∀ (a b : (schemeStack S).toSchPseudofunctor.obj W)
      (x y : (schemeStack U.E.left).toSchPseudofunctor.obj W)
      (z : (schemeStack B.left).toSchPseudofunctor.obj W)
      (f : N.obj a ⟶ N.obj b) (l : b ⟶ s.obj x) (m : a ⟶ s.obj y)
      (j : r.obj x ⟶ z) (k : r.obj y ⟶ z)
      (p : (T a).left = V) (e : T a = T b) (g : T a ⟶ G.X),
      E.inv.app ⟨V,a⟩ ≫ J.map (i.map f) ≫ E.hom.app ⟨V,b⟩ =
        trivialTorsorRightTranslation G g ≫ L.map (eqToHom e) →
      (∀ (u v : T a ⟶ U.E), u.left = eqToHom p ≫ x.down.as →
        v.left = eqToHom p ≫ y.down.as → g • u = v) →
      f ≫ N.map l ≫ cellAt H.cell.hom W x ≫ C.map j =
        N.map m ≫ cellAt H.cell.hom W y ≫ C.map k := by
  intro F J L R d n E B U ε hε hf hs c H V W i s r N C T a b x y z f l m j k p e g label act
  let D := i ⋙ J
  let Z := fun t : (schemeStack B.left).toSchPseudofunctor.obj W => H.cone.app ⟨V,t⟩
  have leg (w : (schemeStack S).toSchPseudofunctor.obj W)
      (u : (schemeStack U.E.left).toSchPseudofunctor.obj W)
      (l' : w ⟶ s.obj u) (j' : r.obj u ⟶ z) :
      ∃ (t : T w ⟶ U.E) (h : (T w).left = V), t.left = eqToHom h ≫ u.down.as ∧
        D.map (N.map l' ≫ cellAt H.cell.hom W u ≫ C.map j') ≫ Z z =
          E.hom.app ⟨V,w⟩ ≫ L.map t ≫ ε := by
    have ew : w = s.obj u := ULift.ext (Discrete.ext (Discrete.eq_of_hom l'))
    have ez : z = r.obj u := ULift.ext (Discrete.ext (Discrete.eq_of_hom j')).symm
    subst w z
    obtain ⟨t, ⟨h,ht⟩, htest⟩ := H.test ⟨V,u⟩
    refine ⟨t,h,ht,?_⟩
    erw [show l' = 𝟙 _ from Discrete.hom_eq, show j' = 𝟙 _ from Discrete.hom_eq,
      N.map_id, C.map_id, Category.id_comp]
    erw [Category.comp_id]
    exact htest
  obtain ⟨u,hu,eu,lu⟩ := leg b x l j
  obtain ⟨v,hv,ev,lv⟩ := leg a y m k
  have et : g • (eqToHom e ≫ u) = v := by
    apply act _ _ _ ev
    have hd : (eqToHom e).left = eqToHom (congrArg Over.left e) :=
      eqToHom_map (Over.forget S) e
    rw [Over.comp_left, hd, eu, eqToHom_trans_assoc]
  apply markedSectionConeInjective F hf hs L n E U.E B U.π U ε c H V (N.obj a) z
  change D.map (f ≫ N.map l ≫ cellAt H.cell.hom W x ≫ C.map j) ≫ Z z = D.map (N.map m ≫ cellAt H.cell.hom W y ≫ C.map k) ≫ Z z
  rw [D.map_comp, Category.assoc, lu, lv]
  apply (cancel_epi (E.inv.app ⟨V,a⟩)).mp
  change E.inv.app ⟨V,a⟩ ≫ D.map f ≫ _ = _
  change E.inv.app ⟨V,a⟩ ≫ D.map f ≫ E.hom.app ⟨V,b⟩ = _ at label
  erw [← Category.assoc (D.map f), ← Category.assoc, label, Category.assoc,
    ← Category.assoc (L.map _), ← L.map_comp, mixedTorsorSectionTranslation G
      (⟨B,U⟩ : F.CoGrothendieck) ε hε, et, Iso.inv_hom_id_app_assoc]

end HodgeAtoms
