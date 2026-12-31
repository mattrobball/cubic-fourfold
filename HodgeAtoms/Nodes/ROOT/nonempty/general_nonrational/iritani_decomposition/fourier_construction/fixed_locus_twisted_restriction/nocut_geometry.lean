module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_section
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd

/-- Geometry of the universal families for a matching with no arms. The cartesian square
compares the same domains and sections as the comparison of maps to the targets. -/
def BigJFixedNocutGeometry {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    {n m : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β₂ : IntegralSingularHomology 2 (ComplexPoint F.over)}
    (A : PrestableTheory Y n β) (A₂ : PrestableTheory F m β₂)
    (τ : StackInGroupoids.Hom (stableMapDMRealization F m β₂).X (stableMapDMRealization Y n β).X) : Prop :=
    let M := stableMapDMRealization Y n β
    let W := stableMapDMRealization F m β₂
    let g := A.p
    let q := A.q
    let p₂ := A₂.p
    let q₂ := A₂.q
    let D₁ := A.theory
    let D₂ := A₂.theory
    let X := twoFibreProductStack g q
    let Z := twoFibreProductStack p₂ q₂
    let π : StackInGroupoids.Hom X M.X := TauCeti.Stack.twoFiberProduct.fst g q
    let r : StackInGroupoids.Hom X A.C := TauCeti.Stack.twoFiberProduct.snd g q
    let π₂ : StackInGroupoids.Hom Z W.X := TauCeti.Stack.twoFiberProduct.fst p₂ q₂
    let ρ₂ : StackInGroupoids.Hom Z A₂.C := TauCeti.Stack.twoFiberProduct.snd p₂ q₂
    let e₂ := twoFibreProductComm p₂ q₂
    n = m ∧
    (∀ z, let f := ((stableMapFamily Y n β).obj ((Pseudofunctor.CoGrothendieck.map τ).obj z)).fiber.of.obj
          ∃ x : f.curve.total ⟶ F.scheme, x ≫ i.left = f.map ≫ pullback.fst _ _) ∧
    ∃ (θ : StackInGroupoids.Hom Z X)
    (baseMap : StackInGroupoids.Hom A₂.B A.B)
    (iC : StackInGroupoids.Hom A₂.C A.C)
    (sq : TwoCartesianSquareAt (Y := St Z) π τ θ π₂)
    (c : Cell(W.X, A.B; τ ≫ g, p₂ ≫ baseMap)) (eC : Cell(A₂.C, A.B; iC ≫ q, q₂ ≫ baseMap))
    (eρ : Cell(Z, A.C; θ ≫ r, ρ₂ ≫ iC)),
    baseMap.IsFiberwiseEquiv ∧ iC.IsFiberwiseEquiv ∧
    Nonempty (Cell(A₂.B,schemeStack S;baseMap.vcomp D₁.b,D₂.b)) ∧
    (∀ T x,
      (g.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (baseMap.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        ((twoFibreProductComm g q).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x)) ∧
    let b := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let iT := schemeStackMap i.left
    Nonempty (Cell(schemeStack F.scheme,schemeStack S;iT.vcomp (schemeStackMap Y.structureMap),
      (schemeStackMap F.structureMap).vcomp b)) ∧
    Nonempty (Cell(A₂.C,schemeStack S;iC.vcomp D₁.h,D₂.h.vcomp b)) ∧
    Nonempty (Cell(Z,schemeStack Y.scheme;θ.vcomp D₁.F,D₂.F.vcomp iT))

/-- The witnesses of postcomposition, including the equation on individual marked curves. -/
theorem bigJFixedNocutGeometry_iff {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    {n m : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β₂ : IntegralSingularHomology 2 (ComplexPoint F.over)}
    (A : PrestableTheory Y n β) (A₂ : PrestableTheory F m β₂)
    (τ : StackInGroupoids.Hom (stableMapDMRealization F m β₂).X (stableMapDMRealization Y n β).X) :
    BigJFixedNocutGeometry i A A₂ τ ↔
    let M := stableMapDMRealization Y n β
    let W := stableMapDMRealization F m β₂
    let g := A.p
    let q := A.q
    let p₂ := A₂.p
    let q₂ := A₂.q
    let D₁ := A.theory
    let D₂ := A₂.theory
    let X := twoFibreProductStack g q
    let Z := twoFibreProductStack p₂ q₂
    let π : StackInGroupoids.Hom X M.X := TauCeti.Stack.twoFiberProduct.fst g q
    let r : StackInGroupoids.Hom X A.C := TauCeti.Stack.twoFiberProduct.snd g q
    let π₂ : StackInGroupoids.Hom Z W.X := TauCeti.Stack.twoFiberProduct.fst p₂ q₂
    let ρ₂ : StackInGroupoids.Hom Z A₂.C := TauCeti.Stack.twoFiberProduct.snd p₂ q₂
    let e₂ := twoFibreProductComm p₂ q₂
    n = m ∧
    (∀ z, let f := ((stableMapFamily Y n β).obj ((Pseudofunctor.CoGrothendieck.map τ).obj z)).fiber.of.obj
          ∃ x : f.curve.total ⟶ F.scheme, x ≫ i.left = f.map ≫ pullback.fst _ _) ∧
    ∃ (θ : StackInGroupoids.Hom Z X)
    (baseMap : StackInGroupoids.Hom A₂.B A.B)
    (iC : StackInGroupoids.Hom A₂.C A.C)
    (sq : TwoCartesianSquareAt (Y := St Z) π τ θ π₂)
    (c : Cell(W.X, A.B; τ ≫ g, p₂ ≫ baseMap)) (eC : Cell(A₂.C, A.B; iC ≫ q, q₂ ≫ baseMap))
    (eρ : Cell(Z, A.C; θ ≫ r, ρ₂ ≫ iC)),
    baseMap.IsFiberwiseEquiv ∧ iC.IsFiberwiseEquiv ∧
    Nonempty (Cell(A₂.B,schemeStack S;baseMap.vcomp D₁.b,D₂.b)) ∧
    (∀ T x,
      (g.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (baseMap.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        ((twoFibreProductComm g q).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x)) ∧
    let b := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let iT := schemeStackMap i.left
    Nonempty (Cell(schemeStack F.scheme,schemeStack S;iT.vcomp (schemeStackMap Y.structureMap),
      (schemeStackMap F.structureMap).vcomp b)) ∧
    Nonempty (Cell(A₂.C,schemeStack S;iC.vcomp D₁.h,D₂.h.vcomp b)) ∧
    Nonempty (Cell(Z,schemeStack Y.scheme;θ.vcomp D₁.F,D₂.F.vcomp iT)) := Iff.rfl

end HodgeAtoms.Stack
