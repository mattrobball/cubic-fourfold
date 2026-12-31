module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.child3
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- The composite from the stored scheme of an étale object to a scheme representing
the base of its site is étale. -/
@[blueprint "stack_relative_differential_chart_scheme_map_etale"]
theorem schemeChartToBase_etale {A : AlgSpace.{u}} {V : Scheme.{u}}
    (eV : A ≅ AlgSpace.ofScheme.obj V)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace A).toSchPseudofunctor => B.object)) :
    Etale (schemeChartToBase T
      (CategoryTheory.Pseudofunctor.ofPresheafMap eV.hom.hom)) := by
  let g := schemeChartToBase T
    (CategoryTheory.Pseudofunctor.ofPresheafMap eV.hom.hom)
  let φ : T.object.V ⟶ A := ObjectProperty.homMk (homOfStrongTrans T.object.v)
  let v' : (ofAlgSpace T.object.V).toSchPseudofunctor.StrongTrans
      (ofAlgSpace A).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom
  let η := mapNatTransHomOfStrongTransIso T.object.v
  let ηb (b : Scheme.{u}ᵒᵖ) : (v'.app ⟨b⟩).toFunctor ≅ (T.object.v.app ⟨b⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η (⟨b⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))
  have disc_eq : ∀ (b : Scheme.{u}ᵒᵖ) {x y : (ofAlgSpace A).toSchPseudofunctor.obj ⟨b⟩}
      (p q : x ⟶ y), p = q := fun b {x y} p q =>
    Subsingleton.elim (α := x.down ⟶ y.down) p q
  have hφ : IsEtaleSpaceHom φ := by
    rw [isEtaleSpaceHom_iff]
    refine ⟨T.object.isEtale.1, T.object.isEtale.2.1, fun S t => ?_⟩
    obtain ⟨R, hR⟩ := T.object.isEtale.2.2 S t
    let fwd (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (T.object.v.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (v'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun x => ⟨x.fst, x.snd, (ηb b).app x.fst ≪≫ x.iso⟩
        map := fun k => ⟨k.fst, k.snd, disc_eq b _ _⟩
        map_id := fun _ => CategoricalPullback.hom_ext rfl rfl
        map_comp := fun _ _ => CategoricalPullback.hom_ext rfl rfl }
    let bwd (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (v'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (T.object.v.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun x => ⟨x.fst, x.snd, ((ηb b).app x.fst).symm ≪≫ x.iso⟩
        map := fun k => ⟨k.fst, k.snd, disc_eq b _ _⟩
        map_id := fun _ => CategoricalPullback.hom_ext rfl rfl
        map_comp := fun _ _ => CategoricalPullback.hom_ext rfl rfl }
    have hEq (b : Scheme.{u}ᵒᵖ) : (fwd b).IsEquivalence :=
      Functor.IsEquivalence.mk' (bwd b)
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) (disc_eq b _ _))
          (fun _ => CategoricalPullback.hom_ext (by simp [fwd, bwd]) (by simp [fwd, bwd])))
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) (disc_eq b _ _))
          (fun _ => CategoricalPullback.hom_ext (by simp [fwd, bwd]) (by simp [fwd, bwd])))
    let R' : SpaceRep v' t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ fwd b
        isEquivalence := fun b =>
          @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) (hEq b)
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (fwd b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b)
            (show TauCeti.Stack.twoFiberProduct.map.{u + 1, u} T.object.v t u ⋙ fwd b' ≅
                fwd b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v' t u from
              NatIso.ofComponents
                (fun _ => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (disc_eq b' _ _))
                (fun _ => CategoricalPullback.hom_ext
                  ((Category.comp_id _).trans (Category.id_comp _).symm)
                  ((Category.comp_id _).trans (Category.id_comp _).symm))) ≪≫
          (Functor.associator _ _ _).symm }
    exact ⟨R', hR⟩
  have hIso {X Y : AlgSpace.{u}} (e : X ≅ Y) : IsEtaleSpaceHom e.hom := by
    apply isEtaleSpaceHom_of_isPullback
    intro S t
    refine ⟨yoneda.obj S, IsAlgebraicSpace.yoneda_obj _, t ≫ e.inv.hom,
      𝟙 _, ?_, ?_⟩
    · have sq : CommSq (𝟙 (yoneda.obj S)) (t ≫ e.inv.hom) t e.hom.hom := by
        constructor
        simp [Category.assoc]
      exact (IsPullback.of_horiz_isIso sq).flip
    · change HoldsViaSome @Etale (yoneda.map (𝟙 S))
      exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 S)).2 inferInstance
  have hmapNatTrans {X Y : AlgSpace.{u}} (f : X ⟶ Y) :
      homOfStrongTrans
          (CategoryTheory.Pseudofunctor.ofPresheafMap f.hom) = f.hom := by
    ext S x
    rfl
  have hschemeMap : AlgSpace.ofScheme.map g = T.chart.inv ≫ φ ≫ eV.hom := by
    apply AlgSpace.toPresheaf.map_injective
    change yoneda.map g = T.chart.inv.hom ≫ φ.hom ≫ eV.hom.hom
    dsimp [g, schemeChartToBase]
    rw [Functor.map_preimage]
    ext S x
    rfl
  have hchart : IsEtaleSpaceHom T.chart.inv := by
    simpa using hIso T.chart.symm
  have hfirst : IsEtaleSpaceHom (T.chart.inv ≫ φ) :=
    isEtaleSpaceHom_comp _ _ hchart hφ
  have hlast : IsEtaleSpaceHom (φ ≫ eV.hom) :=
    isEtaleSpaceHom_comp _ _ hφ (hIso eV)
  have hcomp : IsEtaleSpaceHom (T.chart.inv ≫ (φ ≫ eV.hom)) :=
    isEtaleSpaceHom_comp _ _ hchart hlast
  have hg : Etale g := by
    rw [← hschemeMap] at hcomp
    exact ((schemeYoneda_morphism_isEtale_iff V) T.U g).2 hcomp
  exact hg

end HodgeAtoms.Stack
