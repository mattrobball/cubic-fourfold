module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- A lifted square is determined by the two scheme morphisms together with their cells. -/
theorem bigJFixed_presentation_ext
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P R : RelativeDmCotangentPresentationMap A B g h e)
    (hs : (⟨P.sourceMap, P.sourceComm⟩ :
        Σ k : B.source.U ⟶ A.source.U, SchemeMap k ≫ A.source.map ≅ B.source.map ≫ g) =
      ⟨R.sourceMap, R.sourceComm⟩)
    (hb : (⟨P.baseMap, P.baseComm⟩ :
        Σ k : B.base.U ⟶ A.base.U, SchemeMap k ≫ A.base.map ≅ B.base.map ≫ h) =
      ⟨R.baseMap, R.baseComm⟩) :
    P = R := by
  cases P
  cases R
  obtain ⟨hs₁, hs₂⟩ := Sigma.mk.inj hs
  obtain ⟨hb₁, hb₂⟩ := Sigma.mk.inj hb
  cases hs₁
  cases hb₁
  cases eq_of_heq hs₂
  cases eq_of_heq hb₂
  rfl

end HodgeAtoms.Stack
