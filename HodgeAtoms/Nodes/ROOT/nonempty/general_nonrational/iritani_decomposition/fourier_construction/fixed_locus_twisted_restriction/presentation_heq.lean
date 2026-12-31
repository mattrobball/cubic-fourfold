module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
set_option backward.isDefEq.respectTransparency false

/-- A comparison cell into a scheme stack is unique. -/
theorem bigJFixed_scheme_iso_eq {S : Scheme.{u}} {Y : StackInGroupoids.{u}}
    {f g : St[Y] ⟶ St[schemeStack S]} (a b : f ≅ g) : a = b := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro V
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  exact Discrete.hom_eq (X := ((f.app V).toFunctor.obj x).down)
    (Y := ((g.app V).toFunctor.obj x).down)

/-- Equality of the source data determines a presentation map into
a presentation over the identity scheme atlas. -/
theorem bigJFixed_presentation_heq {S : Scheme.{u}} {X Y B : StackInGroupoids.{u}}
    {p : St[X] ⟶ St[schemeStack S]} {f : St[Y] ⟶ St[B]}
    (J : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation f)
    (hj : J.base = schemeStackSmoothAtlas S)
    {g g' : St[Y] ⟶ St[X]} {h h' : St[B] ⟶ St[schemeStack S]}
    {e : g ≫ p ≅ f ≫ h} {e' : g' ≫ p ≅ f ≫ h'}
    (P : RelativeDmCotangentPresentationMap J F g h e)
    (Q : RelativeDmCotangentPresentationMap J F g' h' e')
    (hg : g = g') (hh : h = h') (hm : P.sourceMap = Q.sourceMap)
    (he : HEq P.sourceComm Q.sourceComm) : HEq P Q := by
  subst g' h'
  have he' : e = e' := bigJFixed_scheme_iso_eq e e'
  subst e'
  have hb : P.baseMap = Q.baseMap := by
    have hJ : StackInGroupoids.Hom.IsFiberwiseEquiv J.base.map := by
      rw [hj]
      exact schemeStackSmoothAtlas_map_isFiberwiseEquiv S
    let V := LocallyDiscrete.mk (op F.base.U)
    let G := (J.base.map.app V).toFunctor
    have : G.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hJ F.base.U
    have a : G.obj ⟨⟨𝟙 _ ≫ P.baseMap⟩⟩ ⟶ G.obj ⟨⟨𝟙 _ ≫ Q.baseMap⟩⟩ :=
      ((P.baseComm.hom ≫ Q.baseComm.inv).as.app V).toNatTrans.app ⟨⟨𝟙 _⟩⟩
    have w : 𝟙 _ ≫ P.baseMap = 𝟙 _ ≫ Q.baseMap :=
      Discrete.eq_of_hom (X := ⟨𝟙 _ ≫ P.baseMap⟩) (Y := ⟨𝟙 _ ≫ Q.baseMap⟩) (G.preimage a)
    simpa only [Category.id_comp] using w
  cases P with
  | mk i j u v c d =>
    cases Q with
    | mk i' j' u' v' c' d' =>
      change i = i' at hm
      change j = j' at hb
      subst i' j'
      have hu : u = u' := eq_of_heq he
      have hv : v = v' := bigJFixed_scheme_iso_eq (Y := schemeStack F.base.U) (S := S) v v'
      subst u' v'
      rfl
end HodgeAtoms.Stack
