module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_action_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison_public.scalarSectionRestrictionIso
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj
set_option quotPrecheck false in
local notation "Snd(" B ", " b ", " π ")" =>
  TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B)) b) π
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
set_option quotPrecheck false in
local notation "sD" => Snd(Base, b, π)
set_option quotPrecheck false in
local notation "cD" => normalActionScalarCoordinate π b

set_option quotPrecheck false in
local notation "pt(" z ", " s ")" =>
  (⟨(z).base, (scalarSectionOnTest π b (z).base s).obj (z).fiber⟩ :
    (actionDomain X N π b).CoGrothendieck)
set_option quotPrecheck false in
local notation "scaled(" z ", " s ", " α ")" =>
  ((scalarSectionOnTest π b (z).base s) ⋙ ((α).app ⟨op (z).base⟩).toFunctor)

set_option backward.isDefEq.respectTransparency false in
/-- An arrow with its target scalar lifts to the canonical scalar sections.
Under an action the lift is the action on the fibre followed by restriction. -/
theorem normalSmallSectionArrow (α : actionDomain X N π b ⟶ N.toSchPseudofunctor)
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s : Γ(y.base, ⊤)) :
    ∃ k : pt(x, f.base.appTop s) ⟶ pt(y, s), CG(sD).map k = f ∧
      CG(α).map k = ⟨f.base,
        (scaled(x, f.base.appTop s, α)).map f.fiber ≫ scalarActionPullbackAt π b α f.base s
          (scalarSectionRestrictionIso X N π b f.base s) y.fiber⟩ := by
  let k : pt(x, f.base.appTop s) ⟶ pt(y, s) :=
    ⟨f.base, (scalarSectionOnTest π b x.base (f.base.appTop s)).map f.fiber ≫
      (scalarSectionRestrictionIso X N π b f.base s).hom.app y.fiber⟩
  refine ⟨k, ?_, ?_⟩
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.comp_id]
    change (f.fiber ≫ 𝟙 _) ≫ 𝟙 _ = f.fiber
    rw [Category.comp_id, Category.comp_id]
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.comp_id]
    exact ((congrArg (fun t => t ≫ (α.naturality f.base.op.toLoc).hom.toNatTrans.app
        (pt(y, s)).fiber)
      (((α.app ⟨op x.base⟩).toFunctor).map_comp
        ((scalarSectionOnTest π b x.base (f.base.appTop s)).map f.fiber)
        ((scalarSectionRestrictionIso X N π b f.base s).hom.app y.fiber))).trans
      (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The geometric section comparisons are natural over every test arrow. -/
theorem normalSmallSectionComparison (D : NormalScalarDiagram π b L E m h) :
    ∃ c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      (nM).obj (CG(D.α).obj pt(z, r)) ≅
        ⟨((nM).obj z).base, (L.scalar ((nM).obj z).base (D.s z r)).obj ((nM).obj z).fiber⟩,
      (∀ z r, ∃ e, (c z r).hom = D.τ.hom.app pt(z, r) ≫ eqToHom e) ∧
      ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s : Γ(y.base, ⊤)),
        (nM).map (show CG(D.α).obj pt(x, f.base.appTop s) ⟶ CG(D.α).obj pt(y, s) from
          ⟨f.base, (scaled(x, f.base.appTop s, D.α)).map f.fiber ≫
            scalarActionPullbackAt π b D.α f.base s
              (scalarSectionRestrictionIso X N π b f.base s) y.fiber⟩) ≫ (c y s).hom =
          (c x (f.base.appTop s)).hom ≫
            normalPicardScaledArrowFrom L ((nM).map f) (D.s y s)
              (D.s x (f.base.appTop s)) (D.res f s) := by
  let T := fun (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)) =>
    (⟨((nM).obj z).base, (L.scalar ((nM).obj z).base (D.s z r)).obj ((nM).obj z).fiber⟩ :
      P.CoGrothendieck)
  have hc : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      (cD) pt(z, r) = r := by
    intro z r
    rw [normalActionScalarCoordinate_eq]
    exact AffineSpace.homOfVector_appTop_coord _ _ _
  let e : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      D.Ψ.obj pt(z, r) = T z r := fun z r =>
    (D.obj pt(z, r)).trans (congrArg (T z) (hc z r))
  refine ⟨fun z r => D.τ.app pt(z, r) ≪≫ eqToIso (e z r), fun z r => ⟨e z r, rfl⟩, ?_⟩
  intro x y f s
  obtain ⟨k, hk, ha⟩ := normalSmallSectionArrow π b D.α f s
  obtain ⟨hr, hm⟩ := D.arrow k
  have he : D.Ψ.map k ≫ eqToHom (e y s) = eqToHom (e x (f.base.appTop s)) ≫
      normalPicardScaledArrowFrom L ((nM).map f) (D.s y s) (D.s x (f.base.appTop s))
        (D.res f s) := by
    have aux : ∀ (g : x ⟶ y) (t : Γ(y.base, ⊤)) (u : Γ(x.base, ⊤))
        (e₁ : D.Ψ.obj pt(x, f.base.appTop s) = T x u) (e₂ : D.Ψ.obj pt(y, s) = T y t)
        (hg : D.s x u = R(Base).map ((nM).map g).base.base.op (D.s y t)),
        D.Ψ.map k ≫ eqToHom e₂ = eqToHom e₁ ≫
          normalPicardScaledArrowFrom L ((nM).map g) (D.s y t) (D.s x u) hg →
        g = f → t = s → u = f.base.appTop s → D.Ψ.map k ≫ eqToHom (e y s) =
          eqToHom (e x (f.base.appTop s)) ≫ normalPicardScaledArrowFrom L ((nM).map f)
            (D.s y s) (D.s x (f.base.appTop s)) (D.res f s) := by
      intro g t u e₁ e₂ hg hm' hg' ht hu
      subst g t u
      exact hm'
    exact aux (CG(sD).map k) _ _ (D.obj _) (D.obj _) hr hm hk (hc y s) (hc x _)
  have ht := D.τ.hom.naturality k
  change (nM).map (CG(D.α).map k) ≫ _ = _ at ht
  rw [ha] at ht
  simp only [Iso.trans_hom, Iso.app_hom, eqToIso.hom]
  rw [← Category.assoc, ht, Category.assoc, he, Category.assoc]

end HodgeAtoms.Stack
