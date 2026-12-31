module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison

public section
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor.CoGrothendieck (map mapCompIso)
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A comparison of chart maps after restriction gives a vertical comparison
on total categories after forgetting the slice. -/
theorem chartForwardSliceIso {C : Type 1} [SmallCategory C] {q q' : C} (k : q' ⟶ q)
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1,2})
    {Q : LocallyDiscrete (Over q)ᵒᵖ ⥤ᵖ Cat.{1,2}}
    {Q' : LocallyDiscrete (Over q')ᵒᵖ ⥤ᵖ Cat.{1,2}}
    (a : Q ⟶ (Over.forget q).op.toPseudofunctor.comp P)
    (b : Q' ⟶ (Over.forget q').op.toPseudofunctor.comp P)
    (t : Q' ⟶ (Over.map k).op.toPseudofunctor.comp Q)
    (s : (Over.map k).op.toPseudofunctor.comp ((Over.forget q).op.toPseudofunctor.comp P) ⟶
      (Over.forget q').op.toPseudofunctor.comp P)
    (hs : ∀ V : Over q', (s.app ⟨op V⟩).toFunctor = 𝟭 _)
    (hn : ∀ {V W : Over q'} (f : V ⟶ W) (x : P.obj ⟨op W.left⟩),
      HEq ((s.naturality f.op.toLoc).hom.toNatTrans.app x)
        (𝟙 ((P.map f.left.op.toLoc).toFunctor.obj x)))
    (i : t ≫ ((Over.map k).op.toPseudofunctor.whiskerLeft a ≫ s) ≅ b) :
    let S := sliceTotalComparison P q ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q
    let S' := sliceTotalComparison P q' ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q'
    ∃ e : map t ⋙ coGrothendieckPrecomp (Over.map k) Q ⋙ map a ⋙ S ≅ map b ⋙ S',
      ∀ x, (e.hom.app x).base = 𝟙 x.base.left := by
  intro S S'
  let r := (Over.map k).op.toPseudofunctor.whiskerLeft a
  let B := (Over.forget q).op.toPseudofunctor.comp P
  let W := coGrothendieckPrecomp (Over.map k) B ⋙ S
  have h : W = map s ⋙ S' := by
    refine Functor.hext ?_ ?_
    · intro x
      exact congrArg (fun z => Pseudofunctor.CoGrothendieck.mk x.base.left z :
        P.obj ⟨op x.base.left⟩ → P.CoGrothendieck) (Functor.congr_obj (hs x.base) x.fiber).symm
    · intro x y f
      have aux (A : P.obj ⟨op x.base.left⟩ ⥤ P.obj ⟨op x.base.left⟩)
          (D : P.obj ⟨op y.base.left⟩ ⥤ P.obj ⟨op y.base.left⟩)
          (hA : A = 𝟭 _) (hD : D = 𝟭 _)
          (u : A.obj ((P.map f.base.left.op.toLoc).toFunctor.obj y.fiber) ⟶
            (P.map f.base.left.op.toLoc).toFunctor.obj (D.obj y.fiber))
          (hu : HEq u (𝟙 ((P.map f.base.left.op.toLoc).toFunctor.obj y.fiber))) :
          HEq (W.map f) (show (⟨x.base.left, A.obj x.fiber⟩ : P.CoGrothendieck) ⟶
            ⟨y.base.left, D.obj y.fiber⟩ from ⟨f.base.left, A.map f.fiber ≫ u⟩) := by
        subst A D
        rw [eq_of_heq hu]
        erw [Category.comp_id]
        rfl
      exact aux _ _ (hs x.base) (hs y.base) _ (hn f.base y.fiber)
  have h' : coGrothendieckPrecomp (Over.map k) Q ⋙ map a ⋙ S = map (r ≫ s) ⋙ S' := by
    rw [Pseudofunctor.CoGrothendieck.map_comp_eq, Functor.assoc, ← h]
    rfl
  let j := eqToIso (congrArg (fun L => map t ⋙ L) h')
  refine ⟨j ≪≫ Functor.isoWhiskerRight ((mapCompIso t (r ≫ s)).symm ≪≫ coGrothendieckMapIso i) S', ?_⟩
  intro x
  have hj : (j.hom.app x).base = 𝟙 x.base.left := by
    change (Pseudofunctor.CoGrothendieck.forget P).map (j.hom.app x) = _
    simp only [j, eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_refl]
    rfl
  dsimp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom]
  rw [Functor.map_comp, coGrothendieckMapIso_hom_app]
  simp only [mapCompIso, NatIso.ofComponents_inv_app, eqToIso.inv, eqToHom_refl,
    Functor.map_id, Category.id_comp]
  change (j.hom.app x).base ≫ 𝟙 x.base.left = _
  erw [hj, Category.id_comp]

end HodgeAtoms.Stack.CotangentLocal
