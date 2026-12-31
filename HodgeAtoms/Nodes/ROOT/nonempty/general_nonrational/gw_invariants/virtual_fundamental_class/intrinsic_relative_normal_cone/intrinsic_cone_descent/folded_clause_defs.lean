module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_action_comparison_maps

/-! Folded unit and zero clauses for comparisons transported along an equivariant morphism, and
the section, unit and zero maps at the native Picard stack. -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe v₁ u₁ v₂ u₂ v₃ u₃

section gen
variable {Base : Scheme.{0}} {X N₁ N₂ : StackInGroupoids.{0}}
    {baseMap : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    {π₁ : N₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {π₂ : N₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {A : Cones.PointedContractingA1Action X N₁ π₁ baseMap}
    {B : Cones.PointedContractingA1Action X N₂ π₂ baseMap}
    {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
    (m : N₁.toSchPseudofunctor.CoGrothendieck ⥤ E)
    (d : (Cones.actionDomain X N₁ π₁ baseMap).CoGrothendieck ⥤ E')

set_option quotPrecheck false in
local notation "pt₁(" T ", " s ", " y ")" =>
  (Pseudofunctor.CoGrothendieck.ι (Cones.actionDomain X N₁ π₁ baseMap) T).obj
    ((Cones.scalarSectionOnTest π₁ baseMap T s).obj y)

variable {D : Type u₃} [Category.{v₃} D]

/-- Unit clause, for arbitrary functors. -/
structure UnitClauseFor (qA qS : E' ⥤ E) (sec : E → E') (σ : ∀ y : E, y ⟶ qS.obj (sec y))
    (η : ∀ y : E, y ⟶ qA.obj (sec y))
    (κA : Pseudofunctor.CoGrothendieck.map A.action ⋙ m ≅ d ⋙ qA)
    (κS : Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} _ π₁) ⋙ m ≅ d ⋙ qS) : Prop where
  out : ∀ (T : Scheme.{0}) (y : N₁.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ u : d.obj pt₁(T, 1, y) ≅ sec (m.obj ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor T).obj y)),
        qS.map u.hom = κS.inv.app pt₁(T, 1, y) ≫
          σ (m.obj ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor T).obj y)) ∧
        m.map ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor T).map ((A.unitIso T).hom.app y)) ≫
            κA.hom.app pt₁(T, 1, y) ≫ qA.map u.hom =
          η (m.obj ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor T).obj y))

/-- Zero clause, for arbitrary functors. -/
structure ZeroClauseFor (qA qS : E' ⥤ E) (sec : E → E') (σ : ∀ y : E, y ⟶ qS.obj (sec y))
    (c : X.toSchPseudofunctor.CoGrothendieck ⥤ D) (zs : D ⥤ E) (p : E ⥤ D)
    (ζ : ∀ y : E, qA.obj (sec y) ⟶ zs.obj (p.obj y))
    (κA : Pseudofunctor.CoGrothendieck.map A.action ⋙ m ≅ d ⋙ qA)
    (κS : Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} _ π₁) ⋙ m ≅ d ⋙ qS)
    (zero₁ : Pseudofunctor.CoGrothendieck.map A.zeroSection ⋙ m ≅ c ⋙ zs)
    (proj₁ : Pseudofunctor.CoGrothendieck.map π₁ ⋙ c ≅ m ⋙ p) : Prop where
  out : ∀ (T : Scheme.{0}) (y : N₁.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ u : d.obj pt₁(T, 0, y) ≅ sec (m.obj ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor T).obj y)),
        qS.map u.hom = κS.inv.app pt₁(T, 0, y) ≫
          σ (m.obj ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor T).obj y)) ∧
        κA.hom.app pt₁(T, 0, y) ≫ qA.map u.hom ≫
            ζ (m.obj ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor T).obj y)) =
          m.map ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor T).map ((A.zeroIso T).hom.app y)) ≫
            zero₁.hom.app ((Pseudofunctor.CoGrothendieck.map π₁).obj
              ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor T).obj y)) ≫
            zs.map (proj₁.hom.app ((Pseudofunctor.CoGrothendieck.ι N₁.toSchPseudofunctor T).obj y))

end gen

section total

variable {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)

set_option hygiene false in
set_option quotPrecheck false in
local notation "RR" => (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj
set_option hygiene false in
set_option quotPrecheck false in
local notation "TSND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd RR Fbig) (totalStackProj Pic))
set_option hygiene false in
set_option quotPrecheck false in
local notation "TACT" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)
set_option hygiene false in
set_option quotPrecheck false in
local notation "TSEC(" b ")" => (Pseudofunctor.CoGrothendieck.map (scalarSection (R := RR) (P := Pic) b)).obj

/-- The section map from an object to its scalar section, as the identity in the section
coordinate. -/
def sectionSigma (b : Bool) (y : (totalStack Pic).CoGrothendieck) :
    y ⟶ (TSND).obj (TSEC(b) y) := 𝟙 y

/-- The unit map at a scalar section, coming from the native unit cell. -/
def scalarEta (y : (totalStack Pic).CoGrothendieck) : y ⟶ (TACT).obj (TSEC(true) y) :=
  (Pseudofunctor.CoGrothendieck.ι (totalStack Pic) y.base).map
    (((nativeScalarOne L).hom.as.app ⟨op y.base⟩).toNatTrans.app y.fiber)

/-- The zero map at a zero scalar section, coming from the native zero cell. -/
def scalarZeta (y : (totalStack Pic).CoGrothendieck) : (TACT).obj (TSEC(false) y) ⟶
    (Pseudofunctor.CoGrothendieck.map (scalarZeroSection L)).obj
      ((Pseudofunctor.CoGrothendieck.map (totalStackProj Pic)).obj y) :=
  (Pseudofunctor.CoGrothendieck.ι (totalStack Pic) y.base).map
    (((nativeScalarZero L).hom.as.app ⟨op y.base⟩).toNatTrans.app y.fiber)

end total

end HodgeAtoms
