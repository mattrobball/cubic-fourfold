module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_square
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_square

public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p


variable {M B C D Q : StackInGroupoids.{0}}
    (g : St M ⟶ St B) (q : St C ⟶ St B) (p : St Q ⟶ St D)
    (τ : St Q ⟶ St M) (γ : St D ⟶ St B) (c : τ ≫ g ≅ p ≫ γ)
    (outer : Square[St (twoFibreProductStack p (pulledCurves γ q));
      pulledFamilyMap g q p τ γ c, fst(p,pulledCurves γ q); fst(g,q), τ])

/-- The coherence equation on the two projections of the specified family square. -/
theorem bigJFixed_coherent_square_iff :
    bigJFixed_coherent_square g q p τ γ c outer ↔
    let π := pulledCurves γ q
    let Z := twoFibreProductStack p π
    let θ := pulledFamilyMap g q p τ γ c
    let r : St Z ⟶ St Q := fst(p,π)
    let s : St Z ⟶ St (twoFibreProductStack γ q) := snd(p,π)
    let v : St (twoFibreProductStack γ q) ⟶ St C := snd(γ,q)
    ∃ R : θ ≫ snd(g,q) ≅ s ≫ v, ∀ T x,
      F(g,T).map (cellAt (cartesianSquareCell outer).hom T x) ≫
        cellAt c.hom T (F(r,T).obj x) ≫ F(γ,T).map (cellAt (twoFibreProductComm p π).hom T x) =
      cellAt (twoFibreProductComm g q).hom T (F(θ,T).obj x) ≫
        F(q,T).map (cellAt R.hom T x) ≫ cellAt (twoFibreProductComm γ q).inv T (F(s,T).obj x) := Iff.rfl

/-- Choose a family square with compatible projection cells. -/
theorem bigJFixed_coherent_pull :
    ∃ sq, bigJFixed_coherent_square g q p τ γ c sq := by
  obtain ⟨sq,R,h⟩ := pulledFamilyMap_cartesian g q p τ γ c
  exact ⟨sq,(bigJFixed_coherent_square_iff ..).mpr ⟨R,h⟩⟩

end HodgeAtoms.Stack
