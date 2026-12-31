module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)

/-- Evaluating the inverse of the canonical embedding paste gives the
outer comparison, independently of the cell between maps to the ambient scheme. -/
theorem coneSpecialization_pullEmbeddingPaste
    {X U Y V S : SchPseudofunctor.{0}} {P : Scheme.{0}}
    {f : X ⟶ S} {u₀ : U ⟶ S} {y : Y ⟶ (schemeStack P).toSchPseudofunctor}
    {v : V ⟶ (schemeStack P).toSchPseudofunctor}
    {i : U ⟶ X} {j : V ⟶ Y} {k : (schemeStack P).toSchPseudofunctor ⟶ S}
    {g : Y ⟶ X} {h : V ⟶ U}
    {r : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor}
    (ei : i ≫ f ≅ u₀ ≫ 𝟙 S) (rx : h ≫ i ≅ j ≫ g)
    (og : y ≫ k ≅ g ≫ f) (oh : v ≫ k ≅ h ≫ u₀)
    (b : 𝟙 _ ≅ r) (gap : v ≫ r ≅ j ≫ y)
    (hov : whiskerRightIso (whiskerRightIso (Iso.refl v) k ≪≫ oh) (𝟙 S) ≪≫
        (α_ h u₀ (𝟙 S) ≪≫ whiskerLeftIso h ei.symm ≪≫ (α_ h i f).symm) =
      α_ v k (𝟙 S) ≪≫ whiskerLeftIso v
        (ρ_ k ≪≫ (λ_ k).symm ≪≫ whiskerRightIso b k) ≪≫
      (α_ v r k).symm ≪≫ whiskerRightIso gap k ≪≫
      α_ j y k ≪≫ whiskerLeftIso j (whiskerRightIso (Iso.refl y) k ≪≫ og) ≪≫ (α_ j g f).symm ≪≫ whiskerRightIso rx.symm f)
    (ej : j ≫ y ≅ v ≫ 𝟙 _) (W : Scheme.{0}ᵒᵖ) (t : V.obj ⟨W⟩) :
      (cell W ei).hom.app ((ev W h).obj t) ≫ (cell W oh.symm).hom.app t =
        (ev W f).map ((cell W rx).hom.app t) ≫
        (cell W og.symm).hom.app ((ev W j).obj t) ≫ (ev W k).map ((cell W ej).hom.app t) := by
  have h₁ : whiskerRightIso (Iso.refl v) k ≪≫ oh = oh := by apply Iso.ext; simp
  have h₂ : whiskerRightIso (Iso.refl y) k ≪≫ og = og := by apply Iso.ext; simp
  rw [h₁, h₂] at hov
  let a := (cell W ei).hom.app ((ev W h).obj t)
  let c := (ev W f).map ((cell W rx).hom.app t)
  let d := (cell W og.symm).hom.app ((ev W j).obj t)
  let m := (cell W oh.symm).hom.app t
  let l := (cell W gap.symm).hom.app t
  let n := (cell W b.symm).hom.app ((ev W v).obj t)
  have eq : ((𝟙 _ ≫ a) ≫ 𝟙 _) ≫ m =
      (((((((c ≫ 𝟙 _) ≫ d) ≫ 𝟙 _) ≫ (ev W k).map l) ≫ 𝟙 _) ≫
        (((ev W k).map n ≫ 𝟙 _) ≫ 𝟙 _)) ≫ 𝟙 _) := by
    have he := congrArg (fun z => (cell W z).inv.app t) hov
    simp only [a, c, d, m, l, n, Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, Pseudofunctor.StrongTrans.isoApp_hom] at he ⊢
    exact he
  have hl : l ≫ n = (cell W ej).hom.app t :=
    Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
  simp only [Category.id_comp, Category.comp_id] at eq
  erw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, hl] at eq
  exact eq

end HodgeAtoms.Stack
