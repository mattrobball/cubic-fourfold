module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.vertical_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
open Pseudofunctor.CoGrothendieck (map forget ι)
namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π pX}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {h : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf S)).obj)}
    {L : StructureSheafLinearPicardStack J ⟨_, h⟩ P}
    {E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck}
    {M : Z.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck}
    (ca : IntrinsicConeActionComparisonMaps A L E M)

set_option quotPrecheck false in
local notation "RR" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf S)).obj
set_option hygiene false in
local notation "NT" => totalStackComparison P
set_option hygiene false in
local notation "AD" => HodgeAtoms.Cones.actionDomain X Z π pX
set_option hygiene false in
local notation "ND" => TauCeti.Stack.twoFiberProduct.{2,1,0,1}
  (scalarProdSnd RR F) (totalStackProj P)
set_option hygiene false in
local notation "SNDAD" => map (TauCeti.Stack.twoFiberProduct.snd.{1,0}
  (TauCeti.Stack.twoFiberProduct.snd.{1,0}
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) pX) π)

set_option backward.isDefEq.respectTransparency false in
/-- Whiskering the acted-on comparison along the flattened total-stack comparison and
down to test schemes gives the forgetful functor on the action domain. -/
theorem chartNativeValueBase_domainEq :
    ca.domain.functor ⋙
        map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} (scalarProdSnd RR F) (totalStackProj P)) ⋙
        NT ⋙ forget P ⋙ forget F ⋙ Over.forget S = forget AD := by
  have step : map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
        (scalarProdSnd RR F) (totalStackProj P)) ⋙ NT ⋙ forget P ⋙ forget F ⋙
        Over.forget S = forget ND ⋙ Over.forget S := by
    have h1 := congrArg (fun H => map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} (scalarProdSnd RR F) (totalStackProj P)) ⋙ H) (totalStackComparison_over P)
    have h2 := congrArg (fun H => H ⋙ forget F ⋙ Over.forget S) h1
    have h3 := congrArg (fun H => H ⋙ forget F ⋙ Over.forget S)
      (Pseudofunctor.CoGrothendieck.map_comp_eq
        (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} (scalarProdSnd RR F) (totalStackProj P))
        (totalStackProj P)).symm
    have h4 := congrArg (fun H => H ⋙ Over.forget S)
      (Pseudofunctor.CoGrothendieck.map_comp_forget
        ((TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} (scalarProdSnd RR F) (totalStackProj P)) ≫
          totalStackProj P))
    exact h2.trans (h3.trans h4)
  rw [step]
  exact ca.domainOverTests



set_option backward.isDefEq.respectTransparency false in
/-- Composition in an action-domain fibre is componentwise in the second component. -/
theorem chartNativeValueBase_comp_snd {T : Scheme.{0}}
    {x y z' : (HodgeAtoms.Cones.actionDomain X Z π pX).obj ⟨op T⟩} (φ : x ⟶ y) (ψ : y ⟶ z') :
    (φ ≫ ψ).snd = φ.snd ≫ ψ.snd := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The second projection pseudofunctor maps a fibre morphism to its second component. -/
theorem chartNativeValueBase_sndApp_map {T : Scheme.{0}}
    {x y : (HodgeAtoms.Cones.actionDomain X Z π pX).obj ⟨op T⟩} (φ : x ⟶ y) :
    ((TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (TauCeti.Stack.twoFiberProduct.snd.{1,0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) pX) π).app
      ⟨op T⟩).toFunctor.map φ = φ.snd := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The naturality comparison of the second projection is the identity. -/
theorem chartNativeValueBase_sndNaturality_app {T T' : Scheme.{0}}
    (θ : (⟨op T'⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ) ⟶ ⟨op T⟩)
    (y : (HodgeAtoms.Cones.actionDomain X Z π pX).obj ⟨op T'⟩) :
    ((TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (TauCeti.Stack.twoFiberProduct.snd.{1,0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) pX) π).naturality
      θ).hom.toNatTrans.app y = 𝟙 _ := rfl


set_option backward.isDefEq.respectTransparency false in
/-- Transporting a scalar point along an equality of scalars does not change the
second component. -/
theorem chartNativeValueBase_existsCastHom {T : Scheme.{0}} (u : Γ(T, ⊤)) (hu : u = 0)
    (y : Z.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ hom : (scalarSectionOnTest π pX T 0).obj y ⟶ (scalarSectionOnTest π pX T u).obj y,
      hom.snd = eqToHom (by
        rw [scalarSectionOnTest_obj_snd, scalarSectionOnTest_obj_snd] :
        ((scalarSectionOnTest π pX T 0).obj y).snd =
          ((scalarSectionOnTest π pX T u).obj y).snd) :=
  ⟨eqToHom (congrArg (fun u => (scalarSectionOnTest π pX T u).obj y) hu.symm), by
    subst hu
    simp [scalarSectionOnTest_obj_snd]
    rw [show CategoryTheory.Limits.CategoricalPullback.Hom.snd
        (𝟙 ((scalarSectionOnTest π pX T 0).obj y)) =
      𝟙 (((scalarSectionOnTest π pX T 0).obj y).snd) from rfl]
    simp only [scalarSectionOnTest_obj_snd]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism of test points lifts to the constant zero section of the action
domain: the second projection of the lift is the given morphism. -/
theorem chartNativeValueBase_existsSigmaHom :
    ∀ {w w₂ : Z.toSchPseudofunctor.CoGrothendieck} (f : w ⟶ w₂),
      ∃ g : (⟨w.base, (scalarSectionOnTest π pX w.base 0).obj w.fiber⟩ : Pseudofunctor.CoGrothendieck AD) ⟶ (⟨w₂.base, (scalarSectionOnTest π pX w₂.base 0).obj w₂.fiber⟩ : Pseudofunctor.CoGrothendieck AD), (SNDAD).map g = f := by
  obtain ⟨restrictSection, hrestrict_snd⟩ := scalarSectionRestrictionComparison X Z π pX
  let σobj : Z.toSchPseudofunctor.CoGrothendieck → Pseudofunctor.CoGrothendieck AD :=
    fun w => ⟨w.base, (scalarSectionOnTest π pX w.base 0).obj w.fiber⟩
  intro w w₂ f
  have h0 : ((forget Z.toSchPseudofunctor).map f).appTop (0 : Γ(w₂.base, ⊤)) = 0 := map_zero _
  obtain ⟨castHom, hcast_snd⟩ := chartNativeValueBase_existsCastHom _ h0
    (((Z.toSchPseudofunctor.map f.base.op.toLoc).toFunctor).obj w₂.fiber)
  refine ⟨Pseudofunctor.CoGrothendieck.Hom.mk (X := σobj w) (Y := σobj w₂) f.base ?_, ?_⟩
  · exact (scalarSectionOnTest π pX w.base 0).map f.fiber ≫ castHom ≫
      (restrictSection ((forget Z.toSchPseudofunctor).map f) 0).hom.app w₂.fiber
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [chartNativeValueBase_sndApp_map, chartNativeValueBase_sndNaturality_app,
      scalarSectionOnTest_map_snd, hcast_snd, chartNativeValueBase_comp_snd,
      scalarSectionOnTest_obj_snd, hrestrict_snd]
    exact Category.comp_id f.fiber


set_option backward.isDefEq.respectTransparency false in
/-- Restricting a flattened comparison isomorphism to the constant zero section and
precomposing with the second projection gives a comparison, over test schemes, from
the model followed by the test projection to the forgetful functor. -/
theorem chartNativeValueBase_existsIso
    (iso1 : (SNDAD ⋙ M.functor ⋙ NT ⋙ forget P ⋙ forget F ⋙ Over.forget S) ≅ forget AD)
    (hσ : ∀ {w w₂ : Z.toSchPseudofunctor.CoGrothendieck} (f : w ⟶ w₂),
      ∃ g : (⟨w.base, (scalarSectionOnTest π pX w.base 0).obj w.fiber⟩ : Pseudofunctor.CoGrothendieck AD) ⟶ (⟨w₂.base, (scalarSectionOnTest π pX w₂.base 0).obj w₂.fiber⟩ : Pseudofunctor.CoGrothendieck AD), (SNDAD).map g = f) :
    Nonempty ((M.functor ⋙ NT ⋙ forget P ⋙ forget F ⋙ Over.forget S) ≅
      forget Z.toSchPseudofunctor) := by
  let σobj : Z.toSchPseudofunctor.CoGrothendieck → Pseudofunctor.CoGrothendieck AD :=
    fun w => ⟨w.base, (scalarSectionOnTest π pX w.base 0).obj w.fiber⟩
  let iso' : (M.functor ⋙ NT ⋙ forget P ⋙ forget F ⋙ Over.forget S) ≅
      forget Z.toSchPseudofunctor := by
    refine NatIso.ofComponents
      (fun w => ⟨iso1.hom.app (σobj w), iso1.inv.app (σobj w),
        iso1.hom_inv_id_app _, iso1.inv_hom_id_app _⟩) ?_
    intro w w₂ f
    obtain ⟨g, hg⟩ := hσ f
    have hgbase : g.base = f.base := by
      have hgg := congrArg Pseudofunctor.CoGrothendieck.Hom.base hg
      simpa using hgg
    have hnat := iso1.hom.naturality g
    simpa only [Functor.comp_map, Pseudofunctor.CoGrothendieck.forget_map, hg, hgbase] using hnat
  exact ⟨iso'⟩

set_option backward.isDefEq.respectTransparency false in
/-- The underlying test-scheme morphism of the flattened projection comparison is
independent of the scalar: both scalars give, up to heterogeneous equality, the same
morphism to the flattened total stack. -/
theorem chartNativeValueBase (z : Z.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)) :
    let a := intrinsicConeActionCompareAt ca z.base s z.fiber
    let b := intrinsicConeActionCompareAt ca z.base t z.fiber
    HEq ((NT).map a.projection.hom).base.base.left
      ((NT).map b.projection.hom).base.base.left := by
  let iso1 : (SNDAD ⋙ M.functor ⋙ NT ⋙ forget P ⋙ forget F ⋙ Over.forget S) ≅ forget AD :=
    Functor.isoWhiskerRight ca.actedOn (NT ⋙ forget P ⋙ forget F ⋙ Over.forget S) ≪≫
      eqToIso (chartNativeValueBase_domainEq ca)
  obtain ⟨iso'⟩ := chartNativeValueBase_existsIso iso1 chartNativeValueBase_existsSigmaHom
  let iso2 : (SNDAD ⋙ M.functor ⋙ NT ⋙ forget P ⋙ forget F ⋙ Over.forget S) ≅ forget AD :=
    Functor.isoWhiskerLeft SNDAD iso'
  have huniq : iso1 = iso2 := forget_natIso_unique AD ⟨iso1⟩ iso1 iso2
  have heq_of_eq : ∀ {α : Type} {a b : α}, a = b → HEq a b := by
    intro α a b h
    subst h
    exact HEq.rfl
  have heq_comp : ∀ {X' Y' Y'' : Scheme.{0}} (e : Y' = Y'') (f : X' ⟶ Y') (g : X' ⟶ Y''),
      f ≫ eqToHom e = g → HEq g f := by
    intro X' Y' Y'' e f g hfg
    subst e
    simp only [eqToHom_refl, Category.comp_id] at hfg
    subst hfg
    exact HEq.rfl
  have key : ∀ u : Γ(z.base, ⊤),
      HEq ((NT).map (intrinsicConeActionCompareAt ca z.base u z.fiber).projection.hom).base.base.left
        (iso'.hom.app z) := by
    intro u
    rw [intrinsicConeActionCompareAt_eq ca z.base u z.fiber]
    have hleft : ((NT).map (ca.actedOn.hom.app
          ((ι AD z.base).obj ((scalarSectionOnTest π pX z.base u).obj z.fiber)))).base.base.left =
        (Functor.isoWhiskerRight ca.actedOn (NT ⋙ forget P ⋙ forget F ⋙ Over.forget S)).hom.app
          ((ι AD z.base).obj ((scalarSectionOnTest π pX z.base u).obj z.fiber)) := rfl
    have hcomp : iso1.hom.app
          ((ι AD z.base).obj ((scalarSectionOnTest π pX z.base u).obj z.fiber)) =
        iso'.hom.app z :=
      congrArg (fun e : (SNDAD ⋙ M.functor ⋙ NT ⋙ forget P ⋙ forget F ⋙ Over.forget S) ≅
        forget AD => e.hom.app _) huniq
    have hiso1 : iso1.hom.app
          ((ι AD z.base).obj ((scalarSectionOnTest π pX z.base u).obj z.fiber)) =
        (Functor.isoWhiskerRight ca.actedOn (NT ⋙ forget P ⋙ forget F ⋙ Over.forget S)).hom.app
          ((ι AD z.base).obj ((scalarSectionOnTest π pX z.base u).obj z.fiber)) ≫
          eqToHom (congrArg (fun H => H.obj
            ((ι AD z.base).obj ((scalarSectionOnTest π pX z.base u).obj z.fiber))) (chartNativeValueBase_domainEq ca)) := by
      show (Functor.isoWhiskerRight ca.actedOn
          (NT ⋙ forget P ⋙ forget F ⋙ Over.forget S) ≪≫ eqToIso (chartNativeValueBase_domainEq ca)).hom.app _ = _
      simp
    exact (heq_of_eq hleft).trans ((heq_comp _ _ _ hiso1.symm).symm.trans (heq_of_eq hcomp))
  show HEq ((NT).map (intrinsicConeActionCompareAt ca z.base s z.fiber).projection.hom).base.base.left
    ((NT).map (intrinsicConeActionCompareAt ca z.base t z.fiber).projection.hom).base.base.left
  exact (key s).trans (key t).symm

