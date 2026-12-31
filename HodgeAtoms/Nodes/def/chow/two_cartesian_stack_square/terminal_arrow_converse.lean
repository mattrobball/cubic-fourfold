module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

/-!
# Terminal arrows of test points give 2-Cartesian squares

The converse of the description of 2-Cartesian squares over schemes by terminal arrows of test points,
for closed immersions of stacks.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Two morphisms from the stack of a scheme with isomorphic values on the identity are isomorphic. -/
theorem nonempty_iso_of_value_iso {L : Scheme.{u}} {X : StackInGroupoids.{u}}
    (η θ : (schemeStack L).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : Nonempty ((Pseudofunctor.yonedaEvaluation X.toSchPseudofunctor L).obj η ≅
      (Pseudofunctor.yonedaEvaluation X.toSchPseudofunctor L).obj θ)) : Nonempty (η ≅ θ) :=
  h.map fun e => Pseudofunctor.yonedaUnitIsoApp X.toSchPseudofunctor L η ≪≫
    (Pseudofunctor.yonedaPullback X.toSchPseudofunctor L).mapIso e ≪≫
      (Pseudofunctor.yonedaUnitIsoApp X.toSchPseudofunctor L θ).symm

/-- An arrow of test points between the objects of two morphisms from schemes identifies the first
morphism with the composite of the second with the base of the arrow. -/
theorem nonempty_iso_of_schemePointObject_arrow {P U : Scheme.{u}} {D : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom (schemeStack P) D) (j' : StackInGroupoids.Hom (schemeStack U) D)
    (f : schemePointObject j ⟶ schemePointObject j') (φ : P ⟶ U) (hφ : f.base = φ) :
    Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap φ).vcomp j') j) := by
  let A := Pseudofunctor.CoGrothendieck.map j'
  let pU : (schemeStack U).toSchPseudofunctor.CoGrothendieck :=
    ⟨U, show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩⟩
  let pφ : (schemeStack U).toSchPseudofunctor.CoGrothendieck :=
    ⟨P, show ULift.{u + 1} (Discrete (P ⟶ U)) from ⟨⟨𝟙 P ≫ φ⟩⟩⟩
  obtain ⟨k, hk⟩ := exists_schemeStack_arrow (𝟙 P ≫ φ) (𝟙 U) φ
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨e, he, -⟩ := StackBigFlatSite.factor_over D.toSchPseudofunctor D.isGroupoid
    (W := A.obj pφ) (Y := schemePointObject j) (A.map k) f (𝟙 P)
    ((Category.id_comp _).trans (hφ.trans hk.symm))
  obtain ⟨e', -⟩ := exists_ι_map_of_base_eq_id (y := (schemePointObject j).fiber) e he
  have := D.isGroupoid P
  exact nonempty_iso_of_value_iso ((schemeStackMap φ).vcomp j') j ⟨asIso e'⟩

/-- **Terminal arrows give 2-Cartesian squares.** Let `ν : D ⟶ Z` be a closed immersion of stacks,
`t : T ⟶ Z` and `j : P ⟶ D` morphisms from schemes, and let `c` be an arrow from the image of the object
of `j` to the object of `t`, terminal among the arrows from images of objects of `D`. Then `P` is the
fibre product of `D` and `T` over `Z`, with projection the base of `c`. -/
theorem isTwoCartesian_of_terminal_arrow {P T : Scheme.{u}} {D Z : StackInGroupoids.{u}}
    {ν : StackInGroupoids.Hom D Z} (hν : IsClosedImmersion ν)
    (t : StackInGroupoids.Hom (schemeStack T) Z) (j : StackInGroupoids.Hom (schemeStack P) D)
    (c : (Pseudofunctor.CoGrothendieck.map ν).obj (schemePointObject j) ⟶ schemePointObject t)
    (hc : Nonempty (IsTerminal (CostructuredArrow.mk c))) :
    IsTwoCartesian j (schemeStackMap (show P ⟶ T from c.base)) ν t := by
  obtain ⟨U, i, j', -, sq⟩ := exists_scheme_closed_chart ν hν t
  obtain ⟨c', hc'b, hc'⟩ := sq.exists_terminal_arrow
  let V := Pseudofunctor.CoGrothendieck.map ν
  obtain ⟨f, hf, -⟩ := (terminal_arrow_iff c').1 hc' _ c
  obtain ⟨g, hg, -⟩ := (terminal_arrow_iff c).1 hc _ c'
  have hfg : f ≫ g = 𝟙 _ := ((terminal_arrow_iff c).1 hc _ c).unique
    (((congrArg (· ≫ c) (V.map_comp f g)).trans (Category.assoc _ _ _)).trans
      ((congrArg (V.map f ≫ ·) hg).trans hf))
    ((congrArg (· ≫ c) (V.map_id _)).trans (Category.id_comp _))
  have hgf : g ≫ f = 𝟙 _ := ((terminal_arrow_iff c').1 hc' _ c').unique
    (((congrArg (· ≫ c') (V.map_comp g f)).trans (Category.assoc _ _ _)).trans
      ((congrArg (V.map g ≫ ·) hf).trans hg))
    ((congrArg (· ≫ c') (V.map_id _)).trans (Category.id_comp _))
  let φ : P ⟶ U := f.base
  let ψ : U ⟶ P := g.base
  have hφ : IsIso φ := ⟨ψ, congrArg (fun k => k.base) hfg, congrArg (fun k => k.base) hgf⟩
  have hq : φ ≫ i = (show P ⟶ T from c.base) :=
    (congrArg (φ ≫ ·) hc'b.symm).trans (congrArg (fun k => k.base) hf)
  have hs : IsTwoCartesian (schemeStackMap φ) (schemeStackMap (show P ⟶ T from c.base))
      (schemeStackMap i) (schemeStackMap (𝟙 T)) := by
    refine schemePullbackIsTwoCartesian ?_
    exact IsPullback.of_horiz_isIso ⟨hq.trans (Category.comp_id _).symm⟩
  have hp := isTwoCartesian_paste_left sq hs rfl rfl
  obtain ⟨e⟩ := nonempty_iso_of_schemePointObject_arrow j j' f φ rfl
  obtain ⟨e'⟩ := nonempty_iso_of_schemePointObject_arrow t t (𝟙 _) (𝟙 T) rfl
  exact isTwoCartesian_of_iso_top_bot e e' hp

end HodgeAtoms.Stack
