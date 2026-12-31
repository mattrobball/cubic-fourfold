module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_action_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scalar_total_origin
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
local notation "pr(" P ")" => Pseudofunctor.CoGrothendieck.forget P

variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((pr(F)).op ⋙ R(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (h : m.functor ⋙ CG(totalStackProj P) = CG(π) ⋙ E)

set_option quotPrecheck false in
local notation "nM" => (m.functor ⋙ totalStackComparison P)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted zero section agrees with the unit on all tests and arrows. -/
theorem normalSmallZeroComparison (D : NormalScalarDiagram π b L E m h) :
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete F.CoGrothendieckᵒᵖ} (g : c ⟶ d),
      (P.map g).toFunctor.Monoidal)
    ∃ z0 : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
      (nM).obj (CG(D.z).obj (CG(π).obj z)) ≅
        ⟨((nM).obj z).base, 𝟙_ (P.obj ⟨op ((nM).obj z).base⟩)⟩,
      (∀ z, (z0 z).hom = (totalStackComparison P).map
        (D.zero.hom.app (CG(π).obj z) ≫
          CG(scalarZeroSection L).map ((eqToIso h.symm).hom.app z))) ∧
      ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
        (nM).map (CG(D.z).map (CG(π).map f)) ≫ (z0 y).hom =
          (z0 x).hom ≫ Pseudofunctor.CoGrothendieck.Hom.mk (F := P)
            (X := ⟨((nM).obj x).base, 𝟙_ (P.obj ⟨op ((nM).obj x).base⟩)⟩)
            (Y := ⟨((nM).obj y).base, 𝟙_ (P.obj ⟨op ((nM).obj y).base⟩)⟩)
            ((nM).map f).base (Functor.LaxMonoidal.ε (P.map ((nM).map f).base.op.toLoc).toFunctor) := by
  let := L.monoidal
  let := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete F.CoGrothendieckᵒᵖ} (g : c ⟶ d),
    (P.map g).toFunctor.Monoidal)
  let e : CG(π) ⋙ CG(D.z) ⋙ m.functor ≅
      (m.functor ⋙ CG(totalStackProj P)) ⋙ CG(scalarZeroSection L) :=
    Functor.isoWhiskerLeft (CG(π)) D.zero ≪≫ Functor.isoWhiskerRight (eqToIso h.symm) (CG(scalarZeroSection L))
  refine ⟨fun z => (totalStackComparison P).mapIso (e.app z), ?_, ?_⟩
  · intro z
    change (totalStackComparison P).map (e.hom.app z) = _
    simp only [e, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app]
  intro x y f
  have hb : ((nM).map f).base = CG(totalStackProj P).map (m.functor.map f) := by
    have hh := Functor.congr_hom (totalStackComparison_over P) (m.functor.map f)
    change ((nM).map f).base = eqToHom rfl ≫ CG(totalStackProj P).map (m.functor.map f) ≫
      eqToHom rfl at hh
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hh
  have eq := congrArg (fun g => (CG(scalarZeroSection L) ⋙ totalStackComparison P).map g) hb.symm
  have he := (Functor.isoWhiskerRight e (totalStackComparison P)).hom.naturality f
  simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.comp_map] at he
  simp only [Functor.comp_map]
  have hw := eq.trans (scalarZeroSection_total_map L ((nM).map f).base)
  refine he.trans ?_
  exact congrArg (fun g => (totalStackComparison P).map (e.hom.app x) ≫ g) hw

end HodgeAtoms.Stack
