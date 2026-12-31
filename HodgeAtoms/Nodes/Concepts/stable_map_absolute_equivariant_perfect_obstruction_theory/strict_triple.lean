module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.Concepts.two_cartesian_square_cancellation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api


public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms




local notation "eqCell" h:arg =>
  @CategoryTheory.eqToIso (@Quiver.Hom SchPseudofunctor _ _ _)
    (Bicategory.homCategory (B := SchPseudofunctor) _ _) _ _ h


open AlgebraicGeometry
open scoped MonObj
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "pr[" G "," X "," b "]" => groupSchemeActionProjectionPseudofunctor G ⟨X, b⟩


/-- The map on triple products has a Cartesian projection square for
the equality cell induced by the faces, with strict compatibility at
all three vertices. -/
theorem EquivariantDmStackMorphism.exists_strictTripleMap
    {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackInGroupoids.{u}}
    {x : StackInGroupoids.Hom X (schemeStack S)} {y : StackInGroupoids.Hom Y (schemeStack S)}
    {f : StackInGroupoids.Hom X Y}
    {a : DmStackGroupAction (G := G) X x} {b : DmStackGroupAction (G := G) Y y}
    (m : EquivariantDmStackMorphism X Y x y f a b) :
    let sx : StackInGroupoids.Hom (tripDom (G := G) x) X :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) x
    let sy : StackInGroupoids.Hom (tripDom (G := G) y) Y :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) y
    ∃ r : StackInGroupoids.Hom (tripDom (G := G) x) (tripDom (G := G) y),
    ∃ t₀ : sx ≫ₛ f = r ≫ₛ sy,
      IsTwoCartesianWithCell f sy sx r (eqCell t₀) ∧
      a.faceDrop ≫ₛ m.onProduct = r ≫ₛ b.faceDrop ∧
      a.mulWhisker ≫ₛ m.onProduct = r ≫ₛ b.mulWhisker ∧
      (a.assoc ≫ₛ a.actWhisker) ≫ₛ m.onProduct = r ≫ₛ b.assoc ≫ₛ b.actWhisker ∧
      (a.faceDrop ≫ₛ a.smul) ≫ₛ f = r ≫ₛ b.faceDrop ≫ₛ b.smul ∧
      (a.mulWhisker ≫ₛ a.smul) ≫ₛ f = r ≫ₛ b.mulWhisker ≫ₛ b.smul := by
  intro sx sy
  obtain ⟨r, d₁, d₂, d₀, _, kt⟩ := m.exists_tripleMap
  have paste : ∀ {i : StackInGroupoids.Hom (tripDom (G := G) x) ((groupSchemeActionProduct G ⟨X, x⟩).X)}
      {j : StackInGroupoids.Hom (tripDom (G := G) y) ((groupSchemeActionProduct G ⟨Y, y⟩).X)}
      {k : StackInGroupoids.Hom ((groupSchemeActionProduct G ⟨X, x⟩).X) X} {g : StackInGroupoids.Hom ((groupSchemeActionProduct G ⟨Y, y⟩).X) Y},
      i ≫ₛ m.onProduct = r ≫ₛ j → k ≫ₛ f = m.onProduct ≫ₛ g →
      (i ≫ₛ k) ≫ₛ f = r ≫ₛ j ≫ₛ g := by
    intro i j k g d e
    exact (Category.assoc (obj := StackInGroupoids.{u}) i k f).trans
      ((congrArg (i ≫ₛ ·) e).trans ((Category.assoc (obj := StackInGroupoids.{u}) i m.onProduct g).symm.trans
        ((congrArg (· ≫ₛ g) d).trans (Category.assoc (obj := StackInGroupoids.{u}) r j g))))
  have t₀ : sx ≫ₛ f = r ≫ₛ sy :=
    (congrArg (· ≫ₛ f) a.faceDrop_snd.symm).trans
      ((paste d₀ m.onProduct_snd.symm).trans (congrArg (r ≫ₛ ·) b.faceDrop_snd))
  obtain ⟨V, hV₀⟩ := exists_squareAt_of_outer (A := tripDom (G := G) x)
    (B := tripDom (G := G) y) (X := X) (Y := Y) (D := gSq (G := G))
    sx r f sy (tripFst (G := G) y) y (gSqToS (G := G))
    (isTwoCartesian_snd_fst (gSqToS (G := G)) y) (tripFst (G := G) x) kt x m.overBase
    (isTwoCartesian_snd_fst (gSqToS (G := G)) x) (eqToIso t₀)
  have hv : IsTwoCartesianWithCell f sy sx r (eqCell t₀) :=
    IsTwoCartesianWithCell.of_square V.square V.apex_eq V.fst_heq V.snd_heq
      ((TwoCartesianSquareAt.comm_heq V).symm.trans
        (heq_of_eq ((cartesianSquareCell_eq_comm V).symm.trans hV₀)))
  exact ⟨r, t₀, hv, d₀, d₁, d₂, paste d₀ m.smul_hom, paste d₁ m.smul_hom⟩

end HodgeAtoms
