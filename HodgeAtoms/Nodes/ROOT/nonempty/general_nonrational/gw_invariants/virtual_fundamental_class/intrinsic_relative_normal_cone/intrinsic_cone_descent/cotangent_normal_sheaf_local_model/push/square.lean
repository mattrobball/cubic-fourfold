module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.specialize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.conormal_atlas_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
public section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_iso_of_points {U T : Scheme.{0}} {A C : Over U}
    [GrpObj A] [ModObj A C] [Smooth A.hom]
    (x y : (totalProj (quotientSlice A C)).Fiber T)
    (s : T ⟶ x.1.fiber.E.left) (t : T ⟶ y.1.fiber.E.left)
    (hs : (s ≫ x.1.fiber.π.left) ≫ eqToHom x.2 = 𝟙 T)
    (ht : (t ≫ y.1.fiber.π.left) ≫ eqToHom y.2 = 𝟙 T)
    (he : s ≫ x.1.fiber.eps.left = t ≫ y.1.fiber.eps.left) : Nonempty (x ≅ y) := by
  obtain ⟨f,q,rfl⟩ : ∃ (f : T ⟶ U) (q : QuotientStackObj A C (Over.mk f)),
      SliceExtension.mk (F := quotientSlice A C) f q = x :=
    ⟨_, _, SliceExtension.mk_eta x⟩
  obtain ⟨g,r,rfl⟩ : ∃ (g : T ⟶ U) (r : QuotientStackObj A C (Over.mk g)),
      SliceExtension.mk (F := quotientSlice A C) g r = y :=
    ⟨_, _, SliceExtension.mk_eta y⟩
  change (s ≫ q.π.left) ≫ 𝟙 T = _ at hs
  change (t ≫ r.π.left) ≫ 𝟙 T = _ at ht
  change s ≫ q.eps.left = t ≫ r.eps.left at he
  erw [Category.comp_id] at hs ht
  have h₁ : s ≫ q.E.hom = f := by erw [← Over.w q.π, ← Category.assoc, hs, Category.id_comp]; rfl
  have h₂ : t ≫ r.E.hom = g := by erw [← Over.w r.π, ← Category.assoc, ht, Category.id_comp]; rfl
  have hg : f = g := by
    erw [← h₁, ← h₂, ← Over.w q.eps, ← Over.w r.eps, ← Category.assoc s, he, Category.assoc]
  subst g
  let i : Over.mk f ⟶ q.E := Over.homMk s h₁
  let j : Over.mk f ⟶ r.E := Over.homMk t h₂
  let e := quotientStackObjIsoOfSections q r i (Over.OverMorphism.ext hs)
    j (Over.OverMorphism.ext ht) (Over.OverMorphism.ext he)
  exact ⟨sliceExtension_mk_iso (F := quotientSlice A C) (g := f) e⟩

set_option backward.isDefEq.respectTransparency false in
theorem conormalAtlas_push_section {E F T X Y C G : Scheme.{0}}
    (s : T ⟶ E) (u : E ⟶ F) (p : E ⟶ X) (q : F ⟶ Y) (r : E ⟶ C) (b : F ⟶ G)
    (c : C ⟶ G) (ex : X = T) (ey : Y = T) (e : Y = X)
    (hs : (s ≫ p) ≫ eqToHom ex = 𝟙 T) (hp : u ≫ q = p ≫ eqToHom e.symm)
    (hc : u ≫ b = r ≫ c) :
    ((s ≫ u) ≫ q) ≫ eqToHom ey = 𝟙 T ∧ (s ≫ u) ≫ b = (s ≫ r) ≫ c := by
  constructor
  · rw [Category.assoc s u, hp, ← Category.assoc s p, Category.assoc, eqToHom_trans]
    exact hs
  · rw [Category.assoc, hc, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
theorem conormalAtlas_square_of_push {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (a : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (c : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    (g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor) (hH : Scheme.Modules.isFiniteLocallyFree U H.obj)
    (hH' : Scheme.Modules.isFiniteLocallyFree V H'.obj)
    (M : conormalQuotientTransitionModel d d' h a c g) :
    let _A' := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X
    let _C' := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X
    let _A := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
    letI := conormalTranslationGrpObjAdapter H'
    letI := conormalTranslationAction d'
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    let _D := (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck
    let atlas := (conormalTranslationQuotient_chartAtlas d hH).choose
    let atlas' := (conormalTranslationQuotient_chartAtlas d' hH').choose
    Nonempty (atlas' ≫ g ≅ HodgeAtoms.schemeStackMap c ≫ atlas) := by
  intro A' C' A D atlas atlas'
  let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  let := conormalTranslationGrpObjAdapter H'
  let := conormalTranslationAction d'
  have : Smooth A.hom := (conormalGroup_smooth H hH).1
  let z : D := ⟨C'.left, (atlas'.app ⟨op C'.left⟩).toFunctor.obj ⟨⟨𝟙 C'.left⟩⟩⟩
  let x := ((Pseudofunctor.CoGrothendieck.map g).obj z).fiber
  let T := Over.mk ((𝟙 C'.left ≫ c) ≫ C.hom)
  let u : T ⟶ C := Over.homMk (𝟙 C'.left ≫ c) rfl
  let y := (atlas.app ⟨op C'.left⟩).toFunctor.obj ⟨⟨u.left⟩⟩
  let s := (conormalTranslationQuotient_chartAtlas d' hH').choose_spec.choose C' (𝟙 C')
  let t := (conormalTranslationQuotient_chartAtlas d hH).choose_spec.choose T u
  have hs := (conormalTranslationQuotient_chartAtlas d' hH').choose_spec.choose_spec.2.2.2.2 C' (𝟙 C')
  have ht := (conormalTranslationQuotient_chartAtlas d hH).choose_spec.choose_spec.2.2.2.2 T u
  let P := conormalQuotientTotal d'
  let Q := Pseudofunctor.CoGrothendieck.map g ⋙ conormalQuotientTotal d
  have data := conormalAtlas_push_section s.left (M.unit z) (P.obj z).fiber.π.left
    (Q.obj z).fiber.π.left (P.obj z).fiber.eps.left (Q.obj z).fiber.eps.left c
    z.fiber.2 x.2 (M.overTest z) hs.1 (M.overProjection z) (M.overCone z)
  have hc : (s.left ≫ M.unit z) ≫ (Q.obj z).fiber.eps.left = t.left ≫ y.1.fiber.eps.left :=
    data.2.trans ((congrArg (· ≫ c) hs.2).trans ht.2.symm)
  obtain ⟨e⟩ := quotientSlice_iso_of_points (A := A) (C := C) x y
    (s.left ≫ M.unit z) t.left data.1 ht.1 hc
  exact ⟨strongTrans_iso_of_schemeStack_id (atlas' ≫ g) (HodgeAtoms.schemeStackMap c ≫ atlas) e⟩

end HodgeAtoms.Stack
