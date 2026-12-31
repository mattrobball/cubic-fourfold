module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_cancel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Paste the two special-fibre charts, cancel the inclusion and then cancel
the equivalence with the base bundle using its specified retraction. -/
theorem specialFibreChart_paste {B : Type*} [Bicategory B]
    {C C₀ T T₀ F F₀ D D₀ V V₀ : B}
    (p : C ⟶ C₀) (s : C ⟶ T) (s₀ : C₀ ⟶ T₀) (m : T ⟶ T₀)
    (a : T ⟶ D) (a₀ : T₀ ⟶ D₀) (d : D ⟶ D₀)
    (c : C ⟶ F) (c₀ : C₀ ⟶ F₀) (j : F ⟶ D) (j₀ : F₀ ⟶ D₀)
    (e : F ⟶ V) (b : V ⟶ V₀) (n : C₀ ⟶ V₀) (f : V₀ ⟶ F₀) (l : F₀ ⟶ V₀)
    (cancel : ∀ x y : C ⟶ F₀, (x ≫ j₀ ≅ y ≫ j₀) → (x ≅ y))
    (hp : p ≫ s₀ ≅ s ≫ m) (hm : m ≫ a₀ ≅ a ≫ d)
    (hc : c ≫ j ≅ s ≫ a) (hc₀ : c₀ ≫ j₀ ≅ s₀ ≫ a₀)
    (he : (e ≫ b ≫ f) ≫ j₀ ≅ j ≫ d)
    (hn : n ≫ f ≅ c₀) (hl : f ≫ l ≅ 𝟙 V₀) :
    Nonempty (((c ≫ e) ≫ b) ≅ p ≫ n) := by
  let x := (c ≫ e) ≫ b
  let y := p ≫ n
  have hx : x ≫ f ≅ c ≫ e ≫ b ≫ f :=
    (α_ (c ≫ e) b f) ≪≫ (α_ c e (b ≫ f))
  have hy : y ≫ f ≅ p ≫ c₀ := (α_ p n f) ≪≫ Bicategory.whiskerLeftIso p hn
  have h : x ≫ f ≅ y ≫ f := cancel _ _
    (Bicategory.whiskerRightIso hx j₀ ≪≫ (α_ c (e ≫ b ≫ f) j₀) ≪≫
      Bicategory.whiskerLeftIso c he ≪≫ (α_ c j d).symm ≪≫
      Bicategory.whiskerRightIso hc d ≪≫ (α_ s a d) ≪≫
      Bicategory.whiskerLeftIso s hm.symm ≪≫ (α_ s m a₀).symm ≪≫
      Bicategory.whiskerRightIso hp.symm a₀ ≪≫ (α_ p s₀ a₀) ≪≫
      Bicategory.whiskerLeftIso p hc₀.symm ≪≫ (α_ p c₀ j₀).symm ≪≫
      Bicategory.whiskerRightIso hy.symm j₀)
  have retract (z : C ⟶ V₀) : (z ≫ f) ≫ l ≅ z :=
    (α_ z f l) ≪≫ Bicategory.whiskerLeftIso z hl ≪≫ (ρ_ z)
  exact ⟨(retract x).symm ≪≫ Bicategory.whiskerRightIso h l ≪≫ retract y⟩

/-- The comparison of deformation charts induces an arrow of the base bundle
over the map of special fibres. -/
theorem exists_specialFibreBundleChartArrow
    {B : Scheme.{u}} {D D₀ : StackOver B}
    (F : ClosedSubstack D.X) (F₀ : ClosedSubstack D₀.X)
    {C C₀ T T₀ : Scheme.{u}} {V V₀ : StackInGroupoids.{u}}
    (p : C ⟶ C₀) (s : C ⟶ T) (s₀ : C₀ ⟶ T₀) (m : T ⟶ T₀)
    (a : StackInGroupoids.Hom (schemeStack T) D.X)
    (a₀ : StackInGroupoids.Hom (schemeStack T₀) D₀.X)
    (d : StackInGroupoids.Hom D.X D₀.X)
    (c : StackInGroupoids.Hom (schemeStack C) F.toStack)
    (c₀ : StackInGroupoids.Hom (schemeStack C₀) F₀.toStack)
    (e : StackInGroupoids.Hom F.toStack V) (b : StackInGroupoids.Hom V V₀)
    (n : StackInGroupoids.Hom (schemeStack C₀) V₀)
    (f : StackInGroupoids.Hom V₀ F₀.toStack) (l : StackInGroupoids.Hom F₀.toStack V₀)
    (hp : p ≫ s₀ = s ≫ m)
    (hm : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap m).vcomp a₀) (a.vcomp d))
    (hc : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (c.vcomp (F.inclusionOver D).left) ((schemeStackMap s).vcomp a))
    (hc₀ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (c₀.vcomp (F₀.inclusionOver D₀).left) ((schemeStackMap s₀).vcomp a₀))
    (he : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((e.vcomp (b.vcomp f)).vcomp (F₀.inclusionOver D₀).left)
      ((F.inclusionOver D).left.vcomp d))
    (hn : @Iso _ Pseudofunctor.StrongTrans.homCategory (n.vcomp f) c₀)
    (hl : @Iso _ Pseudofunctor.StrongTrans.homCategory (f.vcomp l)
      (Pseudofunctor.StrongTrans.id V₀.toSchPseudofunctor)) :
    ∃ ξ : (Pseudofunctor.CoGrothendieck.map b).obj (schemePointObject (c.vcomp e)) ⟶
      schemePointObject n, ξ.base = p := by
  apply exists_schemePointObject_arrow (c.vcomp e) b p n
  have H := (schemeStackMap_comp_eq p s₀).symm.trans
    ((congrArg schemeStackMap hp).trans (schemeStackMap_comp_eq s m))
  exact specialFibreChart_paste (B := SchPseudofunctor.{u})
    (schemeStackMap p) (schemeStackMap s) (schemeStackMap s₀) (schemeStackMap m)
    a a₀ d c c₀ (F.inclusionOver D).left (F₀.inclusionOver D₀).left e b n f l
    (fun x y η => iso_of_vcomp_inclusion_iso (Y := D₀) (G := schemeStack C)
      F₀ (φ := x) (ψ := y) η) (eqToIso H) hm hc hc₀ he hn hl

end HodgeAtoms.Stack
