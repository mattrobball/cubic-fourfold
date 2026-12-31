module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_restriction_points

/-!
# Factorizations given by a lift and its restriction

The data of a lift and of its restriction along a morphism of thickenings, in the form used for the pair of two
lifts: the two factorizations of the test points, their values under a projection, and the 2-cell which compares
them.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))
set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))


set_option hygiene false in
set_option quotPrecheck false in
local notation "Pr₁" p:max h:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h

set_option hygiene false in
set_option quotPrecheck false in
local notation "Pr₂" p:max h:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h

set_option hygiene false in
set_option quotPrecheck false in
/-- The value of a 2-cell at a point. -/
local notation "ValueAt[" α "," T "]" z:max =>
  Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app
    (Pseudofunctor.StrongTrans.Hom.as (Iso.hom α)) ⟨op T⟩) |>.app z

set_option hygiene false in
set_option quotPrecheck false in
/-- The value of a square on the universal points is the point `P`, after a retraction. -/
local notation "HasValue[" i "," t "," P "," r ";" δ "," a "," w "," s "," θ ";" W "," T "," T' "]" =>
  ∃ m₀ : (component a T').obj (TestPoint s T') ≅ P,
    (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
        (Pseudofunctor.StrongTrans.naturality a (Quiver.Hom.op i).toLoc).hom.toNatTrans.app (TestPoint s T') ≫
          (restrict W i).map (Iso.hom m₀) ≫ Iso.hom r =
      (ValueAt[w, T] (TestPoint t T))

set_option hygiene false in
set_option quotPrecheck false in
/-- The equation of a lift: the square `θ`, composed with the retraction, is the factorization `ρ`. -/
local notation "LiftEq[" i "," t "," M "," ρ ";" δ "," a "," w "," s "," θ "," m "]" =>
  Pseudofunctor.StrongTrans.associator t δ a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w ≪≫
        Pseudofunctor.StrongTrans.rightUnitor t ≪≫ ρ =
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap i) s a ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) m


set_option quotPrecheck false in
/-- The point of the base change given by an object over the thickening and its identification. -/
local notation "PointOf[" p₀ "," h₀ "," x₀ "," φ₀ ";" V₀ "]" =>
  (CategoricalPullback.mk (F := component p₀ V₀) (G := component h₀ V₀) x₀ (ULift.up (Discrete.mk (𝟙 V₀))) φ₀)

section Restriction

variable {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
  {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
  (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
  (sa : Rep U ⟶ Rep T) (sb : Rep U' ⟶ Rep T') (g : Rep T ⟶ X.toSchPseudofunctor)
  (m : (twoFibreProductStack p (sb ≫ h')).toSchPseudofunctor ⟶ (twoFibreProductStack p h').toSchPseudofunctor)
  (eFst : m ≫ (Pr₁ p h') ≅ (Pr₁ p (sb ≫ h')))
  (eSnd : m ≫ (Pr₂ p h') ≅ (Pr₂ p (sb ≫ h')) ≫ sb)
  (hm : eFst.hom ▷ p ≫ (twoFibreProductComm.{u, u + 1} p (sb ≫ h') ≪≫ (α_ (Pr₂ p (sb ≫ h')) sb h').symm).hom =
    (α_ m (Pr₁ p h') p).hom ≫ m ◁ (twoFibreProductComm.{u, u + 1} p h').hom ≫
      (α_ m (Pr₂ p h') h').inv ≫ eSnd.hom ▷ h')
  (tj : Rep U ⟶ (twoFibreProductStack p (sb ≫ h')).toSchPseudofunctor)
  (ti : Rep T ⟶ (twoFibreProductStack p h').toSchPseudofunctor) (Θ : tj ≫ m ≅ sa ≫ ti)
  (αi : ti ≫ (Pr₁ p h') ≅ g) (αj : tj ≫ (Pr₁ p (sb ≫ h')) ≅ sa ≫ g)
  (hΘ : Θ.hom ▷ (Pr₁ p h') = ((α_ tj m (Pr₁ p h')) ≪≫ Bicategory.whiskerLeftIso tj eFst ≪≫ αj ≪≫
    ((α_ sa ti (Pr₁ p h')) ≪≫ Bicategory.whiskerLeftIso sa αi).symm).hom)
  (ew : sa ≫ schemeStackMap i ≅ schemeStackMap j ≫ sb)
  (ea : (component sa U).obj (ULift.up (Discrete.mk (𝟙 U))) ≅
    (restrict (schemeStack T) a).obj (ULift.up (Discrete.mk (𝟙 T))))
  (eb : (component sb U').obj (ULift.up (Discrete.mk (𝟙 U'))) ≅
    (restrict (schemeStack T') b).obj (ULift.up (Discrete.mk (𝟙 T'))))

include hm hΘ in
/-- **The factorizations given by a lift and by its restriction**, with the values of the squares of a pair
under one of the two projections. -/
theorem exists_liftCells_of_restriction
    (Fi : Fibre X T') (φi : (component p T').obj Fi ≅ TestPoint h' T')
    (Fj : Fibre X U') (φj : (component p U').obj Fj ≅ TestPoint (sb ≫ h') U')
    (μ : Fj ≅ (restrict X b).obj Fi)
    (hφ : φj.hom ≫ (component h' U').map eb.hom ≫
        (h'.naturality b.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T'))) =
      (component p U').map μ.hom ≫ (p.naturality b.op.toLoc).hom.toNatTrans.app Fi ≫
        (restrict S b).map φi.hom)
    (xi : (restrict X i).obj Fi ≅ TestPoint g T) (xj : (restrict X j).obj Fj ≅ TestPoint (sa ≫ g) U)
    (hx : xj.hom ≫ ((component g U).map ea.hom ≫
        (g.naturality a.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T)))) ≫
          (restrict X a).map xi.inv ≫ (squareZeroRestrictionSquareIso X w).hom.app Fi =
      (restrict X j).map μ.hom)
    (ri : (restrict (twoFibreProductStack p h') i).obj PointOf[p, h', Fi, φi; T'] ≅ TestPoint ti T)
    (rj : (restrict (twoFibreProductStack p (sb ≫ h')) j).obj PointOf[p, (sb ≫ h'), Fj, φj; U'] ≅ TestPoint tj U)
    (hi : (component (Pr₁ p h') T).map ri.hom ≫ (ValueAt[αi, T] (ULift.up (Discrete.mk (𝟙 T)))) = xi.hom)
    (hj : (component (Pr₁ p (sb ≫ h')) U).map rj.hom ≫ (ValueAt[αj, U] (ULift.up (Discrete.mk (𝟙 U)))) = xj.hom)
    {D₁ D₂ : StackInGroupoids.{u}}
    (δ₁ : (twoFibreProductStack p h').toSchPseudofunctor ⟶ D₁.toSchPseudofunctor)
    (f₁ : D₁.toSchPseudofunctor ⟶ (twoFibreProductStack p h').toSchPseudofunctor)
    (z₁ : δ₁ ≫ f₁ ≅ 𝟙 (twoFibreProductStack p h').toSchPseudofunctor)
    (k₁ : Rep T' ⟶ D₁.toSchPseudofunctor) (σ₁ : ti ≫ δ₁ ≅ schemeStackMap i ≫ k₁)
    (V₁ : HasValue[i, ti, PointOf[p, h', Fi, φi; T'], ri; δ₁, f₁, z₁, k₁, σ₁; (twoFibreProductStack p h'), T, T'])
    (δ₂ : (twoFibreProductStack p (sb ≫ h')).toSchPseudofunctor ⟶ D₂.toSchPseudofunctor)
    (f₂ : D₂.toSchPseudofunctor ⟶ (twoFibreProductStack p (sb ≫ h')).toSchPseudofunctor)
    (z₂ : δ₂ ≫ f₂ ≅ 𝟙 (twoFibreProductStack p (sb ≫ h')).toSchPseudofunctor)
    (k₂ : Rep U' ⟶ D₂.toSchPseudofunctor) (σ₂ : tj ≫ δ₂ ≅ schemeStackMap j ≫ k₂)
    (V₂ : HasValue[j, tj, PointOf[p, (sb ≫ h'), Fj, φj; U'], rj; δ₂, f₂, z₂, k₂, σ₂; (twoFibreProductStack p (sb ≫ h')), U, U']) :
    ∃ (M₁ : Rep T' ⟶ (twoFibreProductStack p h').toSchPseudofunctor) (ρ₁ : ti ≅ schemeStackMap i ≫ M₁)
      (e₁ : k₁ ≫ f₁ ≅ M₁)
      (M₂ : Rep U' ⟶ (twoFibreProductStack p (sb ≫ h')).toSchPseudofunctor) (ρ₂ : tj ≅ schemeStackMap j ≫ M₂)
      (e₂ : k₂ ≫ f₂ ≅ M₂) (β : M₂ ≫ m ≅ sb ≫ M₁),
      Θ ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) sa ρ₁ ≪≫
          (Pseudofunctor.StrongTrans.associator sa (schemeStackMap i) M₁).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ew M₁ ≪≫
              Pseudofunctor.StrongTrans.associator (schemeStackMap j) sb M₁) =
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ρ₂ m ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap j) M₂ m) ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap j) β ∧
      LiftEq[i, ti, M₁, ρ₁; δ₁, f₁, z₁, k₁, σ₁, e₁] ∧ LiftEq[j, tj, M₂, ρ₂; δ₂, f₂, z₂, k₂, σ₂, e₂] := by
  let pa : (restrict (twoFibreProductStack p h') a).obj (TestPoint ti T) ≅
      (component ti U).obj ((component sa U).obj (ULift.up (Discrete.mk (𝟙 U)))) :=
    ((component ti U).mapIso ea ≪≫ (Cat.Hom.toNatIso (ti.naturality a.op.toLoc)).app
      (ULift.up (Discrete.mk (𝟙 T)))).symm
  have hpa : pa.inv = (component ti U).map ea.hom ≫
      (ti.naturality a.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))) := rfl
  obtain ⟨M₁, ρ₁, M₂, ρ₂, β, E, h₁, h₂⟩ := exists_liftCells_of_points w p h' (sb ≫ h') m eFst
    ((Pr₂ p (sb ≫ h')) ≫ sb) (twoFibreProductComm.{u, u + 1} p (sb ≫ h') ≪≫ (α_ (Pr₂ p (sb ≫ h')) sb h').symm)
    eSnd hm tj ti sa sb Θ ew pa ea.hom hpa PointOf[p, h', Fi, φi; T'] PointOf[p, (sb ≫ h'), Fj, φj; U'] ri rj μ eb eb
    (restrictedPoint_snd p h' sb Fi φi Fj φj μ eb hφ)
    (restrictedPoint_fst w p h' sa g (sb ≫ h') m eFst tj ti Θ αi αj hΘ _ _ ri rj xi hi xj hj μ pa ea.hom hpa hx)
  obtain ⟨e₁, H₁⟩ := h₁ δ₁ f₁ z₁ k₁ σ₁ V₁
  obtain ⟨e₂, H₂⟩ := h₂ δ₂ f₂ z₂ k₂ σ₂ V₂
  exact ⟨M₁, ρ₁, e₁, M₂, ρ₂, e₂, β, E, H₁, H₂⟩

end Restriction

end HodgeAtoms.Stack
