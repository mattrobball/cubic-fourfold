module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells

public section
open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
local notation "eqCell" h:arg =>
  @CategoryTheory.eqToIso (@Quiver.Hom SchPseudofunctor _ _ _)
    (Bicategory.homCategory (B := SchPseudofunctor) _ _) _ _ h
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- Pasting equality cells in a face square is compatible with the chosen
representatives of the two composite maps. -/
theorem strictFacePasting
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (a : i.vcomp k = kOuter) (b : j.vcomp g = gOuter)
    {c : k.vcomp f = q.vcomp g} {d : i.vcomp q = r.vcomp j}
    {e : kOuter.vcomp f = r.vcomp gOuter}
    (hc : cartesianSquareCell sq₁ = eqCell c)
    (hd : cartesianSquareCell sq₂ = eqCell d)
    (he : cartesianSquareCell outer = eqCell e) :
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso a) f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r (eqToIso b) := by
  rw [hc, hd, he]
  subst kOuter gOuter
  have hp := pastedCell_eqToIso c d e
  erw [hp]
  rw [whiskerRightIso_eqToIso, whiskerLeftIso_eqToIso]
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]

end HodgeAtoms.Stack
