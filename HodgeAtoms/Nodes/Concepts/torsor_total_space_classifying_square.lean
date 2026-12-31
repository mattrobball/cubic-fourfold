module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.fibre_product_of_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
variable {S : Scheme.{u}}

/-- Transporting a torsor object along an equality of bases keeps its total
space and its maps to the base: the cast of `q` along `h : B = B'` is
isomorphic to `q` over the base change of `q.π` along the induced equality of
schemes. -/
theorem torsorObj_cast_total {G P B B' : Over S} [GrpObj G] [ModObj G P]
    (h : B = B') (q : QuotientStackObj G P B) :
    ∃ i : (h ▸ q : QuotientStackObj G P B').E.left ≅ q.E.left,
      i.hom ≫ q.E.hom = (h ▸ q : QuotientStackObj G P B').E.hom ∧
      i.hom ≫ q.π.left ≫ eqToHom (congrArg (fun X : Over S => X.left) h) =
        (h ▸ q : QuotientStackObj G P B').π.left := by
  cases h
  exact ⟨Iso.refl _, by simp, by simp⟩

/-- If a fibre object of the quotient slice over `B.left` is isomorphic to the
extension of a torsor object `P`, then its total space is isomorphic to the
total space of `P`, compatibly with the maps to `S` and over `B`. -/
theorem exists_totalSpace_iso_of_value_iso {G X B : Over S} [GrpObj G] [ModObj G X]
    (P : QuotientStackObj G X B) (a : (totalProj (quotientSlice G X)).Fiber B.left)
    (i : a ≅ SliceExtension.mk (F := quotientSlice G X) B.hom P) :
    ∃ j : a.1.fiber.E.left ≅ P.E.left,
      j.hom ≫ P.E.hom = a.1.fiber.E.hom ∧
      j.hom ≫ P.π.left = a.1.fiber.π.left ≫ eqToHom a.2 := by
  let m : a.1 ⟶ (⟨B, P⟩ : (quotientSlice G X).CoGrothendieck) := i.hom.1
  have hl : (totalProj (quotientSlice G X)).IsHomLift (𝟙 B.left) m := i.hom.2
  have hm : m.base.left = eqToHom a.2 := by
    have h := IsHomLift.fac' (totalProj (quotientSlice G X)) (𝟙 B.left) m
    rw [Category.id_comp, eqToHom_trans] at h
    exact h
  have h1 : IsIso ((Over.forget S).map m.base) := by
    change IsIso m.base.left
    rw [hm]
    infer_instance
  have h2 : IsIso m.base := isIso_of_reflects_iso m.base (Over.forget S)
  let ψ : QuotientStackHom a.1.fiber (QuotientStack.pullbackObj m.base P) := m.fiber
  have h3 : IsIso ψ.u := ψ.isIso
  let j : a.1.fiber.E ⟶ P.E := ψ.u ≫ pullback.fst P.π m.base
  have h4 : IsIso j := by
    have : IsIso (pullback.fst P.π m.base) := inferInstance
    exact IsIso.comp_isIso
  have hj : j ≫ P.π = a.1.fiber.π ≫ m.base := by
    refine (Category.assoc _ _ _).trans ?_
    rw [pullback.condition]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.base) ψ.overT)
  refine ⟨(Over.forget S).mapIso (asIso j), Over.w j, ?_⟩
  exact (congrArg (fun k => k.left) hj).trans (congrArg (a.1.fiber.π.left ≫ ·) hm)

variable (G : Over S) [GrpObj G] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- The representability theorem for the classifying stack of a flat affine
group scheme, packaged at the base point: there is one map from the scheme
stack of `S` to `BG` such that any map from the scheme stack of `B` whose
value at the identity is a torsor `P` admits a space representation with
source the scheme of the total space of `P`. -/
theorem exists_pointRep :
    ∃ πP : (schemeStack S).toSchPseudofunctor ⟶
        (quotientStackOver G (Over.mk (𝟙 S))).X.toSchPseudofunctor,
      ∀ (B : Over S) (P : QuotientStackObj G (Over.mk (𝟙 S)) B)
        (t : (schemeStack B.left).toSchPseudofunctor ⟶
          (quotientStackOver G (Over.mk (𝟙 S))).X.toSchPseudofunctor),
        Nonempty ((t.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
          (show (quotientStackOver G (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩
    from
            SliceExtension.mk B.hom P)) →
        ∃ (R : SpaceRep πP t) (E : R.space ≅ yoneda.obj P.E.left),
          E.inv ≫ R.toSource = yoneda.map P.E.hom ∧
          E.inv ≫ R.toBase = yoneda.map P.π.left := by
  obtain ⟨πP, -, hrep, -⟩ := quotientPointRep G (Over.mk (𝟙 S))
  refine ⟨πP, fun B P t ⟨i⟩ => ?_⟩
  let a : (totalProj (quotientSlice G (Over.mk (𝟙 S)))).Fiber B.left :=
    (t.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩
  obtain ⟨R, e, h₁, h₂⟩ := hrep B.left t
  obtain ⟨c, hc₁, hc₂⟩ := torsorObj_cast_total (SliceExtension.base_eq a) a.1.fiber
  obtain ⟨j, hj₁, hj₂⟩ := exists_totalSpace_iso_of_value_iso P a i
  have heps : ∀ {T : Over S} (q : QuotientStackObj G (Over.mk (𝟙 S)) T),
      q.eps.left = q.E.hom := fun q => (Category.comp_id _).symm.trans (Over.w q.eps)
  refine ⟨R, e ≪≫ yoneda.mapIso (c ≪≫ j), ?_, ?_⟩
  · rw [Iso.trans_inv, Category.assoc, h₁, Functor.mapIso_inv, ← yoneda.map_comp]
    refine congrArg yoneda.map ((Iso.inv_comp_eq _).2 ((heps _).trans ?_))
    rw [Iso.trans_hom, Category.assoc, hj₁]
    exact hc₁.symm
  · rw [Iso.trans_inv, Category.assoc, h₂, Functor.mapIso_inv, ← yoneda.map_comp]
    refine congrArg yoneda.map ((Iso.inv_comp_eq _).2 ?_)
    rw [Iso.trans_hom, Category.assoc, hj₂]
    exact hc₂.symm

/-- A two-Cartesian square stays two-Cartesian after composing its apex with a
fibrewise equivalence of stacks in groupoids. -/
theorem isTwoCartesian_vcomp_fiberwiseEquiv {A' A B C D : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom A' A} (hk : k.IsFiberwiseEquiv)
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) :
    IsTwoCartesian (k.vcomp top) (k.vcomp left) right bottom := by
  let idC : StackInGroupoids.Hom C C := Pseudofunctor.StrongTrans.id C.toSchPseudofunctor
  have hapex : IsTwoCartesian k (k.vcomp left) left idC := by
    refine isTwoCartesian_of_isFiberwiseEquiv hk (StackInGroupoids.Hom.isFiberwiseEquiv_id C)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (k.vcomp left)).inv.as ?_
    intro U
    rw [← Pseudofunctor.StrongTrans.isoApp_inv]
    infer_instance
  exact isTwoCartesian_of_iso_bottom (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) bottom)
    (isTwoCartesian_paste_left h hapex rfl rfl)

/-- For a torsor `P` over `B` classified by `c` and a torsor `N` over `S` with a
section `s` classified by `e`, the square with top map the total space map of
`P`, left map the projection of `P`, and the maps `e`, `c` to the classifying
stack of `G` is two-Cartesian: the fibre product of the neutral section with
the classifying map is represented by the total space of the torsor. -/
theorem torsor_total_isTwoCartesian {B : Over S}
    (P : QuotientStackObj G (Over.mk (𝟙 S)) B)
    (c : StackInGroupoids.Hom (schemeStack B.left) (quotientStackOver G (Over.mk (𝟙 S))).X)
    (hc : Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (quotientStackOver G (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
        SliceExtension.mk B.hom P)))
    (N : QuotientStackObj G (Over.mk (𝟙 S)) (Over.mk (𝟙 S)))
    (s : Over.mk (𝟙 S) ⟶ N.E) (hs : s ≫ N.π = 𝟙 _)
    (e : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G (Over.mk (𝟙 S))).X)
    (he : Nonempty ((e.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅
      (show (quotientStackOver G (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op S⟩ from
        SliceExtension.mk (𝟙 S) N))) :
    IsTwoCartesian (schemeStackMap P.E.hom) (schemeStackMap P.π.left) e c := by
  obtain ⟨πP, hrep⟩ := exists_pointRep G
  have hiso : Nonempty (πP ≅ e) := by
    obtain ⟨R₀, E₀, h₁, h₂⟩ := hrep (Over.mk (𝟙 S)) N e he
    refine nonempty_iso_of_spaceRep_point πP e R₀ (E₀.inv.app (op S) s.left) ?_ ?_
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op S)) s.left
      exact h.trans (Over.w s)
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op S)) s.left
      exact h.trans (congrArg (fun k => k.left) hs)
  obtain ⟨iso⟩ := hiso
  obtain ⟨R, E, h₁, h₂⟩ := hrep B P c hc
  obtain ⟨ε, ⟨i₁⟩, ⟨i₂⟩⟩ := schemeFibreProduct_of_spaceRep iso R E P.E.hom P.π.left h₁ h₂
  let k : StackInGroupoids.Hom (schemeStack P.E.left) (twoFibreProductStack e c) := ε.hom
  have hk : k.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff k).2 fun U => ε.isEquivalence_hom_app ⟨op U⟩
  have h := isTwoCartesian_vcomp_fiberwiseEquiv hk (stackTwoFibreProductCartesianCell e c).1
  rw [← hom_schemeStack_eq_of_iso i₁, ← hom_schemeStack_eq_of_iso i₂]
  exact h

end HodgeAtoms.Stack
