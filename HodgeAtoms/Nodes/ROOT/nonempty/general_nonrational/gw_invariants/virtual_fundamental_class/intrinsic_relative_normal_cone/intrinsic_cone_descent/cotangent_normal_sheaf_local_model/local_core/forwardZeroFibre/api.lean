module
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTotalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSectionExt.api
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

universe schemeLevel sheafLevel
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Q(" J ", " d ")" => abelianQuotientStack J _ _ d
local notation "sec(" a ", " W ")" => (a).toIso.hom.hom.hom.app (op W)
variable {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P : NormalQuotientPointModel δ d tests geom picard)

theorem chartZeroMarkPost (x y z : K)
    (v : (geom.obj x).fiber.E ⟶ (geom.obj y).fiber.E)
    {T : Type*} (S : T → (Q(J, d)).obj ⟨op (picard.obj x).base⟩)
    (s t : T) (e : s = t)
    (a : picard.obj y ≅ (⟨(picard.obj x).base, S s⟩ : (Q(J, d)).CoGrothendieck))
    (gen : ∀ r, ∀ W : Over (picard.obj x).base,
      (picard.obj x).fiber.torsor.sheaf.obj.obj (op W) → (S r).torsor.sheaf.obj.obj (op W))
    {B : (Q(J, d)).obj ⟨op (picard.obj x).base⟩}
    (mark : ∀ W : Over (picard.obj x).base, B.torsor.sheaf.obj.obj (op W))
    (i : S t ⟶ B) (u : y ⟶ z)
    (b : picard.obj z ≅ (⟨(picard.obj x).base, B⟩ : (Q(J, d)).CoGrothendieck))
    (ha : normalQuotientUnitOnSections P x y v a.inv (gen s))
    (hi : ∀ W p, sec(i, W) (gen t W p) = mark W)
    (h : a.hom ≫ eqToHom (congrArg (fun r => (⟨(picard.obj x).base, S r⟩ :
        (Q(J, d)).CoGrothendieck)) e) ≫
        (Pseudofunctor.CoGrothendieck.ι (Q(J, d)) (picard.obj x).base).map i =
      picard.map u ≫ b.hom) :
    normalQuotientUnitOnSections P x z (v ≫ normalQuotientCarrierMap (geom.map u))
      b.inv (fun W _ => mark W) := by
  subst s
  rw [eqToHom_refl, Category.id_comp] at h
  have hp := normalQuotientUnitOnSections_post P x y v a.inv (gen t) ha u
  have he : a.inv ≫ picard.map u =
      (Pseudofunctor.CoGrothendieck.ι (Q(J, d)) (picard.obj x).base).map i ≫ b.inv := by
    apply (cancel_mono b.hom).mp
    rw [Category.assoc, ← h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [he, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq] at hp
  intro W e
  obtain ⟨p, h₁, h₂⟩ := hp W e
  refine ⟨p, h₁, h₂.trans ?_⟩
  exact congrArg (fun t => sec(b.inv.fiber, W) t) (hi W _)

variable (B : ∀ i : D, (Q(J, d)).obj ⟨op i⟩)
    (mark : ∀ i (W : Over i), (B i).torsor.sheaf.obj.obj (op W))

def chartZeroCarriesMark (i : D) (z x : K) (f : i ⟶ (picard.obj x).base)
    (j : (⟨i, B i⟩ : (Q(J, d)).CoGrothendieck) ⟶ picard.obj z)
    (k : tests.obj i ⟶ (geom.obj z).fiber.E) : Prop :=
  ∀ W : Over i, (picard.obj x).fiber.torsor.sheaf.obj.obj (op ((Over.map f).obj W)) →
    ((P.sections z).inv.app (op ((Over.map j.base).obj W))
      (sec(j.fiber, W) (mark i W))).down.left = tests.map W.hom ≫ k

theorem chartZeroMarkedCell (i : D) (z x : K) (f : i ⟶ (picard.obj x).base)
    (r : B i ⟶ ((Q(J, d)).map f.op.toLoc).toFunctor.obj (B (picard.obj x).base))
    (hr : ∀ W, sec(r, W) (mark i W) = mark (picard.obj x).base ((Over.map f).obj W))
    (b : (⟨(picard.obj x).base, B (picard.obj x).base⟩ : (Q(J, d)).CoGrothendieck) ⟶ picard.obj z)
    (a : (geom.obj x).base ⟶ (geom.obj z).base)
    (t : (geom.obj z).base ⟶ (geom.obj z).fiber.E)
    (hb : normalQuotientUnitOnSections P x z ((geom.obj x).fiber.π ≫ a ≫ t)
      b (fun W _ => mark (picard.obj x).base W)) :
    chartZeroCarriesMark P B mark i z x f
      ((⟨f, r⟩ : (⟨i, B i⟩ : (Q(J, d)).CoGrothendieck) ⟶
        ⟨(picard.obj x).base, B (picard.obj x).base⟩) ≫ b)
      (tests.map f ≫ P.base.inv.app x ≫ a ≫ t) := by
  intro W p
  let j : (⟨i, B i⟩ : (Q(J, d)).CoGrothendieck) ⟶
      ⟨(picard.obj x).base, B (picard.obj x).base⟩ := ⟨f, r⟩
  let V := (Over.map f).obj W
  let e := ((P.sections x).inv.app (op V) p).down
  obtain ⟨e', he', hsec⟩ := hb V e
  have aux {Y Y' : Over (picard.obj z).base} (h : Y = Y')
      {q : (picard.obj z).fiber.torsor.sheaf.obj.obj (op Y)}
      {q' : (picard.obj z).fiber.torsor.sheaf.obj.obj (op Y')} (hq : HEq q q') :
      HEq ((P.sections z).inv.app (op Y) q).down.left
        ((P.sections z).inv.app (op Y') q').down.left := by
    subst Y'
    rw [eq_of_heq hq]
  let Y := (Over.map (j ≫ b).base).obj W
  let Y' := (Over.map b.base).obj V
  have h : Y = Y' := Functor.congr_obj (Over.mapComp_eq j.base b.base) W
  have hq : HEq (sec((j ≫ b).fiber, W) (mark i W))
      ((P.sections z).hom.app (op Y') (ULift.up e')) := by
    refine (quotientTotalSection_comp j b W (mark i W)).trans (heq_of_eq ?_)
    exact (congrArg (fun q => sec(b.fiber, V) q) (hr W)).trans hsec.symm
  refine (eq_of_heq (aux h hq)).trans ?_
  have hinv : (P.sections z).inv.app (op Y') ((P.sections z).hom.app (op Y') (ULift.up e')) =
      ULift.up e' := ((P.sections z).app (op Y')).toEquiv.symm_apply_apply _
  rw [hinv]
  refine he'.trans ?_
  have he : e.left ≫ (geom.obj x).fiber.π = tests.map (W.hom ≫ f) ≫ P.base.inv.app x :=
    Over.w e
  rw [← Category.assoc, he, tests.map_comp, Category.assoc, Category.assoc]

variable [∀ V : D, HasWeakSheafify (J.over V) (Type (max schemeLevel sheafLevel))]
    [∀ V : D, (J.over V).WEqualsLocallyBijective (Type (max schemeLevel sheafLevel))]

theorem chartZeroMarkExt {i i' : D} {z z' x x' : K} (f : i ⟶ (picard.obj x).base)
    (f' : i' ⟶ (picard.obj x').base)
    (j : (⟨i, B i⟩ : (Q(J, d)).CoGrothendieck) ⟶ picard.obj z)
    (j' : (⟨i', B i'⟩ : (Q(J, d)).CoGrothendieck) ⟶ picard.obj z')
    (k : tests.obj i ⟶ (geom.obj z).fiber.E)
    (k' : tests.obj i' ⟶ (geom.obj z').fiber.E)
    (hi : i = i') (hz : z = z') (hb : HEq j.base j'.base) (hk : HEq k k')
    (h : chartZeroCarriesMark P B mark i z x f j k)
    (h' : chartZeroCarriesMark P B mark i' z' x' f' j' k') : HEq j j' := by
  subst i' z'
  rw [← eq_of_heq hk] at h'
  obtain ⟨b, a⟩ := j
  obtain ⟨b', a'⟩ := j'
  change HEq b b' at hb
  have hbb := eq_of_heq hb
  subst b'
  suffices a = a' by subst a'; rfl
  let X := (QuotientObject.pullbackFunctor J B₀ B₁ d f).obj (picard.obj x).fiber
  let X' := (QuotientObject.pullbackFunctor J B₀ B₁ d f').obj (picard.obj x').fiber
  refine sliceQuotient_hom_ext_of_local J B₀ B₁ d i
    (fun W => X.torsor.sheaf.obj.obj (op W) × X'.torsor.sheaf.obj.obj (op W)) ?_
    (fun W _ => mark i W) ?_
  · intro W
    obtain ⟨S, hS, p⟩ := sliceQuotient_sections_local J B₀ B₁ d i X W
    obtain ⟨T, hT, q⟩ := sliceQuotient_sections_local J B₀ B₁ d i X' W
    exact ⟨S ⊓ T, (J.over i).intersection_covering hS hT,
      fun Y g hg => ⟨⟨(p Y g hg.1).some, (q Y g hg.2).some⟩⟩⟩
  · rintro W ⟨p, q⟩
    apply ((P.sections z).app (op ((Over.map b).obj W))).toEquiv.symm.injective
    apply ULift.ext
    exact Over.OverMorphism.ext ((h W p).trans (h' W q).symm)

end HodgeAtoms.Stack.CotangentLocal
