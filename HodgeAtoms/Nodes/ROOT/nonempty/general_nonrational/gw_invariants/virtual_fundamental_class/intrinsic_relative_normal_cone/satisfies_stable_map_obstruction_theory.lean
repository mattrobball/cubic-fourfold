module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.SquareZeroLiftingTest
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.SquareZeroLiftingTest
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.stableMapCotangentComparisonAt
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Data.FinEnum.Option

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false in
/-- This is the universe-`0` instance used by the surrounding intrinsic-relative-normal-cone
construction. On a relative square `p : M → B`, `q : C → B` over a scheme `S` with
target morphism `F : M ×_B C → Y` and smooth structure map `y : Y → S`, a scheme nodal trace
family with a `NodalTraceDescentSystem`, and `hasAffineNodalSchemeCharts` for
`π : M ×_B C → M`, this asserts the full relative duality and perfect obstruction-theory
specification from `perfect_obstruction_theory` together with an optional continuation
predicate `extra` evaluated on each smooth atlas `a` of `B`, the obstruction complex `E`,
and the universal cotangent morphism `φ : E → L_{M/B}` for that same atlas. -/
@[blueprint "satisfies_stable_map_obstruction_theory"]
def SatisfiesStableMapObstructionTheory
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    {B C : StackInGroupoids.{0}}
    {moduli : StackOver S}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (hM : IsDeligneMumford moduli.X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (eF : Cell(twoFibreProductStack p q, schemeStack S;
      F.vcomp (schemeStackMap y),
      (TauCeti.Stack.twoFiberProduct.snd p q : StackInGroupoids.Hom (twoFibreProductStack p q) C).vcomp h))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (hρ : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd p q : StackInGroupoids.Hom (twoFibreProductStack p q) C))
    (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q) (S := moduli.X)
      (TauCeti.Stack.twoFiberProduct.fst p q))
    (extra : SmoothAtlas B.toSchPseudofunctor →
      ∀ (I : RelativeDmCotangentPresentation p)
        (E : DerivedCategory (Modules moduli.X)),
      (E ⟶ I.cotangentObject hM hB) → Prop) : Prop :=
  let M := moduli.X
  let U := twoFibreProductStack p q
  let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
  let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
  let Ω := (sheafDifferentialPair
    (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
  let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
  StableMapObstructionComplexWith y p q π ρ (twoFibreProductComm p q)
    hM hU hB hC hρ h F eF system hc
    (fun condition => ∀ a a' aS, condition a a' aS)
    (fun a I E φ =>
      IsIso ((DerivedCategory.homologyFunctor (Modules M) 0).map φ) ∧
      Epi ((DerivedCategory.homologyFunctor (Modules M) (-1)).map φ) ∧
      bfSquareZeroLiftNaturality hM hB p hp I φ ∧
      dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU (SDM Y)
        E
        TY (some (fun e =>
          ∀ (t : SquareZeroLiftingTest p b),
            ∃ hJ : SheafOfModules.isQuasicoherent
                (ringCatSheaf (structureSheafCommRing (schemeStack t.T.left).toSchPseudofunctor))
                (comparisonIdeal t.i),
              stableMapCotangentComparisonAt p q F S y hM hB hU hp
                I E φ TY t.i t.hi t.b' t.g.left t.h' t.γ
                (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 0)
                (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 1))) ∧
      extra a I E φ)

end HodgeAtoms.Stack
