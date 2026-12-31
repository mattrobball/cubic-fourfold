module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.chart_action_of_lift.presents_chart.total_map_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.projection_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_restriction.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}

/-- The comparison for the canonical total map has equality components. -/
theorem forgettingSliceMapRestriction
    (hF : IsSliceInclusion.{1, 0, 0, 1} F iF) (hG : IsSliceInclusion.{1, 0, 0, 1} G iG)
    (q : F ⟶ G) :
    ∃ e : iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (sliceExtensionMap q) ≅ q ≫ iG,
      ∀ (T : Over S) (x : F.obj ⟨op T⟩), ∃ h,
        (e.hom.as.app ⟨op T⟩).toNatTrans.app x = eqToHom h := by
  let E (T : Over S) :
      (iF.app ⟨op T⟩).toFunctor ⋙ ((sliceExtensionMap q).app ⟨op T.left⟩).toFunctor =
        (q.app ⟨op T⟩).toFunctor ⋙ (iG.app ⟨op T⟩).toFunctor := by
    rw [hF.choose T, hG.choose T]
    exact sliceMap_inclFibre_eq q T.left T.hom
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun t => Cat.Hom.isoMk (eqToIso (E t.as.unop))) ?_, fun T x =>
      ⟨Functor.congr_obj (E T) x, ?_⟩⟩
  case refine_2 =>
    change (eqToHom (E T)).app x = _
    exact eqToHom_app _ _
  intro a b u
  apply Cat.Hom₂.ext
  ext x
  let U := a.as.unop
  let V := b.as.unop
  let m : V ⟶ U := u.as.unop
  have nat {D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      {i : D ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension D)}
      (hi : IsSliceInclusion.{1, 0, 0, 1} D i) {A B : Over S} (f : B ⟶ A)
      (y : D.obj ⟨op A⟩) : ∃ h, (i.naturality f.op.toLoc).hom.toNatTrans.app y = eqToHom h := by
    obtain ⟨T, t, rfl⟩ := Over.mk_surjective A
    obtain ⟨W, w, rfl⟩ := Over.mk_surjective B
    obtain ⟨g, hg, rfl⟩ := Over.homMk_surjective f
    change W ⟶ T at g
    change g ≫ t = w at hg
    subst w
    rw [isSliceInclusion_naturality_eqToHom D i hi]
    rw [eqToHom_map, eqToHom_trans, eqToHom_trans]
    exact ⟨_, rfl⟩
  let P := sliceExtensionMap q
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.Hom.isoMk_hom, eqToIso.hom]
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  obtain ⟨h₁, e₁⟩ := nat hF m x
  obtain ⟨h₂, e₂⟩ := nat hG m ((q.app a).toFunctor.obj x)
  have e₃ := Functor.congr_hom (hG.choose V) ((q.naturality u).hom.toNatTrans.app x)
  obtain ⟨h₃, h₄, e₄⟩ := sliceExtensionMap_naturality_inclFibre q m x
  have conj {D : Type 1} [Category.{0} D] {a b c d : D} (f : a ⟶ b) (g : c ⟶ d)
      (p : a = c) (r : b = d) (h : f ≫ eqToHom r = eqToHom p ≫ g) :
      f = eqToHom p ≫ g ≫ eqToHom r.symm := by subst c d; simpa using h
  have e₅ := conj _ _ _ _ (eqToHom_naturality
    (fun z => (P.naturality m.left.op.toLoc).hom.toNatTrans.app z)
    (Functor.congr_obj (hF.choose U) x))
  erw [e₁, e₂, e₃]
  simp only [NatTrans.toCatHom₂, eqToHom_app, eqToHom_map, Category.assoc, eqToHom_trans]
  erw [e₅, e₄]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

/-- Choose the absolute isomorphism whose components agree with the given slice square. -/
theorem forgettingSliceMapComparison
    (hF : IsSliceInclusion.{1, 0, 0, 1} F iF) (hG : IsSliceInclusion.{1, 0, 0, 1} G iG)
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (iq : iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft Q ≅ q ≫ iG) :
    ∃ e : Q ≅ sliceExtensionMap q, ∀ (T : Over S) (x : F.obj ⟨op T⟩), ∃ h,
      (e.hom.as.app ⟨op T.left⟩).toNatTrans.app ((iF.app ⟨op T⟩).toFunctor.obj x) =
        (iq.hom.as.app ⟨op T⟩).toNatTrans.app x ≫ eqToHom h := by
  obtain ⟨v, hv⟩ := forgettingSliceMapRestriction hF hG q
  refine ⟨strongTransIsoOfSliceRestriction hF (iq ≪≫ v.symm), fun T x => ?_⟩
  obtain ⟨h, he⟩ := hv T x
  refine ⟨h.symm, ?_⟩
  erw [strongTransIsoOfSliceRestriction_hom_app hF (iq ≪≫ v.symm) T.left T.hom x]
  change _ ≫ (v.inv.as.app ⟨op T⟩).toNatTrans.app x = _
  congr 1
  have hh := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app x) v.inv_hom_id
  change (v.inv.as.app ⟨op T⟩).toNatTrans.app x ≫
    (v.hom.as.app ⟨op T⟩).toNatTrans.app x = 𝟙 _ at hh
  rw [he] at hh
  exact (cancel_mono (eqToHom h)).mp (hh.trans (by simp))

end HodgeAtoms.Stack
