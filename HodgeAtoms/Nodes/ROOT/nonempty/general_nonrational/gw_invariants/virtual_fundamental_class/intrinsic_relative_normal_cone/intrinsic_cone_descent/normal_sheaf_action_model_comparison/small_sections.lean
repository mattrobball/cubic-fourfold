module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_zero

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
set_option quotPrecheck false in
local notation "pt(" z ", " s ")" =>
  (⟨(z).base, (scalarSectionOnTest π b (z).base s).obj (z).fiber⟩ :
    (actionDomain X N π b).CoGrothendieck)
set_option quotPrecheck false in
local notation "scaled(" z ", " s ", " α ")" =>
  ((scalarSectionOnTest π b (z).base s) ⋙ ((α).app ⟨op (z).base⟩).toFunctor)

variable {π b L E m h}

set_option backward.isDefEq.respectTransparency false in
/-- The two section comparisons on a fixed scalar diagram, with the formulas
needed to transfer the unit, zero and multiplication cells. -/
structure NormalScalarSections (D : NormalScalarDiagram π b L E m h) where
  c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      (nM).obj (CG(D.α).obj pt(z, r)) ≅
        ⟨((nM).obj z).base, (L.scalar ((nM).obj z).base (D.s z r)).obj ((nM).obj z).fiber⟩
  spec : ∀ z r, ∃ e, (c z r).hom = D.τ.hom.app pt(z, r) ≫ eqToHom e
  natural : ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s : Γ(y.base, ⊤)),
        (nM).map (show CG(D.α).obj pt(x, f.base.appTop s) ⟶ CG(D.α).obj pt(y, s) from
          ⟨f.base, (scaled(x, f.base.appTop s, D.α)).map f.fiber ≫
            scalarActionPullbackAt π b D.α f.base s
              (scalarSectionRestrictionIso X N π b f.base s) y.fiber⟩) ≫ (c y s).hom =
          (c x (f.base.appTop s)).hom ≫
            normalPicardScaledArrowFrom L ((nM).map f) (D.s y s)
              (D.s x (f.base.appTop s)) (D.res f s)
  z0 :
    letI := L.monoidal
    ∀ z : N.toSchPseudofunctor.CoGrothendieck,
      (nM).obj (CG(D.z).obj (CG(π).obj z)) ≅
        ⟨((nM).obj z).base, 𝟙_ (P.obj ⟨op ((nM).obj z).base⟩)⟩
  zeroSpec : ∀ z, (z0 z).hom = (totalStackComparison P).map
        (D.zero.hom.app (CG(π).obj z) ≫
          CG(scalarZeroSection L).map ((eqToIso h.symm).hom.app z))
  zeroNatural :
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete F.CoGrothendieckᵒᵖ} (g : c ⟶ d),
      (P.map g).toFunctor.Monoidal)
      ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
        (nM).map (CG(D.z).map (CG(π).map f)) ≫ (z0 y).hom =
          (z0 x).hom ≫ Pseudofunctor.CoGrothendieck.Hom.mk (F := P)
            (X := ⟨((nM).obj x).base, 𝟙_ (P.obj ⟨op ((nM).obj x).base⟩)⟩)
            (Y := ⟨((nM).obj y).base, 𝟙_ (P.obj ⟨op ((nM).obj y).base⟩)⟩)
            ((nM).map f).base (Functor.LaxMonoidal.ε (P.map ((nM).map f).base.op.toLoc).toFunctor)

/-- The scalar and zero comparisons can be chosen simultaneously on D. -/
theorem normalSmallSections (D : NormalScalarDiagram π b L E m h) :
    Nonempty (NormalScalarSections D) := by
  obtain ⟨c, hc, hn⟩ := normalSmallSectionComparison π b L E m h D
  obtain ⟨z, hz, hzn⟩ := normalSmallZeroComparison π b L E m h D
  exact ⟨c, hc, hn, z, hz, hzn⟩

end HodgeAtoms.Stack
