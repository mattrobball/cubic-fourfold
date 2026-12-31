module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.chart_action_of_lift.presents_chart.total_map_naturality

public section

open CategoryTheory Opposite AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The summand formula for slice extension intertwines the prescribed
inclusions strictly, including their restriction isomorphisms. -/
theorem sliceExtensionMap_comp_inclusion {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hF : IsSliceInclusion.{1, 0, 0, 1} F iF) (hG : IsSliceInclusion.{1, 0, 0, 1} G iG)
    (q : F ⟶ G) :
    iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (sliceExtensionMap q) = q ≫ iG := by
  have ext {K L : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {α β : K.StrongTrans L}
      (happ : ∀ V, α.app V = β.app V)
      (hnat : ∀ {a b} (u : a ⟶ b) (x : K.obj a),
        HEq ((α.naturality u).hom.toNatTrans.app x) ((β.naturality u).hom.toNatTrans.app x)) :
      α = β := by
    cases α with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
    cases β with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
    have happ' : app₁ = app₂ := funext happ
    subst happ'
    congr 1
    funext a b u
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    exact eq_of_heq (hnat u x)
  apply ext
  · rintro ⟨⟨U⟩⟩
    apply Cat.Hom.ext
    change (iF.app ⟨op U⟩).toFunctor ⋙ ((sliceExtensionMap q).app ⟨op U.left⟩).toFunctor =
      (q.app ⟨op U⟩).toFunctor ⋙ (iG.app ⟨op U⟩).toFunctor
    rw [hF.choose U, hG.choose U]
    exact sliceMap_inclFibre_eq q U.left U.hom
  intro a b u x
  rcases a with ⟨⟨U⟩⟩
  rcases b with ⟨⟨V⟩⟩
  rcases u with ⟨⟨m⟩⟩
  have hOver : ∀ X : Over S, ∃ (R : Scheme.{0}) (g : R ⟶ S), X = Over.mk g :=
    fun X => ⟨X.left, X.hom, rfl⟩
  obtain ⟨R, g, rfl⟩ := hOver U
  obtain ⟨R', g', rfl⟩ := hOver V
  obtain ⟨f, hf⟩ : ∃ f : R' ⟶ R, m.left = f := ⟨m.left, rfl⟩
  have hg' : g' = f ≫ g := by rw [← hf]; exact (Over.w m).symm
  subst hg'
  have hm : m = Over.homMk f rfl := Over.OverMorphism.ext hf
  subst hm
  let t := (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
  let u : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
  let Q := sliceExtensionMap q
  have h₁ := hF.choose_spec (c := g) (c' := f ≫ g) u x
  have h₂ := hG.choose_spec (c := g) (c' := f ≫ g) u ((q.app t).toFunctor.obj x)
  dsimp only at h₁ h₂
  rw [isoP_homMk_hom (F := F) f x] at h₁
  rw [isoP_homMk_hom (F := G) f _] at h₂
  let t' := (⟨op (Over.mk (f ≫ g))⟩ : LocallyDiscrete (Over S)ᵒᵖ)
  have eL : HEq ((Q.app ⟨op R'⟩).toFunctor.map ((iF.naturality u.op.toLoc).hom.toNatTrans.app x) ≫
      (Q.naturality f.op.toLoc).hom.toNatTrans.app ((iF.app t).toFunctor.obj x))
      ((Q.naturality f.op.toLoc).hom.toNatTrans.app ((iF.app t).toFunctor.obj x)) := by
    erw [h₁, Category.id_comp, eqToHom_map, eqToHom_trans, eqToHom_map]
    exact CategoryTheory.eqToHom_comp_heq _ _
  have eR : HEq ((iG.app t').toFunctor.map ((q.naturality u.op.toLoc).hom.toNatTrans.app x) ≫
      (iG.naturality u.op.toLoc).hom.toNatTrans.app ((q.app t).toFunctor.obj x))
      ((iG.app t').toFunctor.map ((q.naturality u.op.toLoc).hom.toNatTrans.app x)) := by
    erw [h₂, Category.id_comp, eqToHom_map, eqToHom_trans]
    exact CategoryTheory.comp_eqToHom_heq _ _
  have eM : HEq ((Q.naturality f.op.toLoc).hom.toNatTrans.app ((iF.app t).toFunctor.obj x))
      ((iG.app t').toFunctor.map ((q.naturality u.op.toLoc).hom.toNatTrans.app x)) := by
    have ei : (iF.app t).toFunctor = _ := hF.choose (Over.mk g)
    have ej : (iG.app t').toFunctor = _ := hG.choose (Over.mk (f ≫ g))
    rw [ei, ej]
    obtain ⟨h, h', e⟩ := sliceExtensionMap_naturality_inclFibre q u x
    exact (heq_of_eq e).trans ((CategoryTheory.eqToHom_comp_heq _ h).trans
      (CategoryTheory.comp_eqToHom_heq _ h'))
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app, Pseudofunctor.whiskerLeft_naturality]
  exact eL.trans (eM.trans eR.symm)

end HodgeAtoms.Stack
