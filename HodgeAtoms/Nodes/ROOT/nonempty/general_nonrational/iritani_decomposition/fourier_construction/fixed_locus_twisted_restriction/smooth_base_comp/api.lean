module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false
local notation "Pairs" A:arg B:arg h:arg =>
  Σ k : (B).base.U ⟶ (A).base.U, SchemeMap k ≫ (A).base.map ≅ (B).base.map ≫ h

variable {X S Y T W U : StackInGroupoids.{u}}
  {f : St X ⟶ St S} {q : St Y ⟶ St T} {m : St W ⟶ St U}
  {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation q}
  {C : RelativeDmCotangentPresentation m}
  {g g' : St Y ⟶ St X} {h : St T ⟶ St S}
  {e : g ≫ f ≅ q ≫ h} {e' : g' ≫ f ≅ q ≫ h}
  (P : RelativeDmCotangentPresentationMap A B g h e)
  (R : RelativeDmCotangentPresentationMap A B g' h e')

/-- The base atlas data of a composite are independent of the source
cells as soon as the two pairs of base data agree. -/
theorem bigJFixed_smooth_base_comp
    {j j' : St W ⟶ St Y} {l : St U ⟶ St T}
    {c : j ≫ q ≅ m ≫ l} {d : j' ≫ q ≅ m ≫ l}
    (V : RelativeDmCotangentPresentationMap B C j l c)
    (Z : RelativeDmCotangentPresentationMap B C j' l d)
    (h₁ : (⟨P.baseMap,P.baseComm⟩ : Pairs A B h) = ⟨R.baseMap,R.baseComm⟩)
    (h₂ : (⟨V.baseMap,V.baseComm⟩ : Pairs B C l) = ⟨Z.baseMap,Z.baseComm⟩) :
    (⟨(V.comp P).baseMap,(V.comp P).baseComm⟩ : Pairs A C (l ≫ h)) =
      ⟨(Z.comp R).baseMap,(Z.comp R).baseComm⟩ := by
  cases P
  cases R
  cases V
  cases Z
  obtain ⟨ha,hb⟩ := Sigma.mk.inj h₁
  obtain ⟨hc,hd⟩ := Sigma.mk.inj h₂
  cases ha
  cases hc
  cases eq_of_heq hb
  cases eq_of_heq hd
  rfl

end HodgeAtoms.Stack
