module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cube
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack_of_representable
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_cartesian

/-! # Geometry of a 2-fibre product after base change

A map `i : B₂ ⟶ B₁` pulls back a map `M₁ ⟶ B₁` and a family `C₁ ⟶ B₁`. The 2-fibre product of the
new data is the base change of the old one, and it inherits its geometric properties. -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)
local notation "pr₁[" M ";" p "," q "]" => (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q :
  StackInGroupoids.Hom (twoFibreProductStack p q) M)
local notation "pr₂[" C ";" p "," q "]" => (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q :
  StackInGroupoids.Hom (twoFibreProductStack p q) C)

/-- A map which is representable with a property is representable. -/
theorem IsRepresentableWith.representable {F G : SchPseudofunctor.{0}} {f : F ⟶ G}
    {P : BaseHomProperty.{0}} (h : IsRepresentableWith P f) :
    IsRepresentableWith (fun _ _ _ => True) f :=
  ⟨h.1, h.2.1, fun T t => (h.2.2 T t).elim fun R _ => ⟨R, trivial⟩⟩

variable {M₁ M₂ B₁ B₂ C₁ C₂ : StackInGroupoids.{0}}

/-- A square which is Cartesian on every test scheme is a 2-fibre product square. -/
theorem exists_squareAt_of_squareComparison
    (p₁ : StackInGroupoids.Hom M₁ B₁) (p₂ : StackInGroupoids.Hom M₂ B₂)
    (τ : StackInGroupoids.Hom M₂ M₁) (i : StackInGroupoids.Hom B₂ B₁)
    (z : Cell(M₂, B₁; τ ≫ p₁, p₂ ≫ i))
    (hz : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[τ,T] fib[p₂,T] fib[p₁,T] fib[i,T] cell[z,T]).IsEquivalence) :
    ∃ sq : TwoCartesianSquareAt (Y := M₂.toSchPseudofunctor) p₁ i τ p₂, cartesianSquareCell sq = z := by
  let Q : TwoCartesianSquare p₁ i := {
    isGroupoidValued_source := M₁.isGroupoid
    isGroupoidValued_target := B₁.isGroupoid
    isGroupoidValued_base := B₂.isGroupoid
    apex := M₂.toSchPseudofunctor
    fst := τ
    snd := p₂
    comm := z
    isEquivalence := fun b => hz ⟨b⟩ }
  refine ⟨TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl, ?_⟩
  rw [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]

/-- Two Cartesian squares over `i : B₂ ⟶ B₁` make the 2-fibre product over `B₂` the base change of
the 2-fibre product over `B₁`, along each of the two projections, and the cube of these stacks
commutes. -/
theorem exists_cubeMap_squares
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (τ : StackInGroupoids.Hom M₂ M₁) (k : StackInGroupoids.Hom C₂ C₁)
    (i : StackInGroupoids.Hom B₂ B₁)
    (z : Cell(M₂, B₁; τ ≫ p₁, p₂ ≫ i)) (d : Cell(C₂, B₁; k ≫ q₁, q₂ ≫ i))
    (hz : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[τ,T] fib[p₂,T] fib[p₁,T] fib[i,T] cell[z,T]).IsEquivalence)
    (hd : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[k,T] fib[q₂,T] fib[q₁,T] fib[i,T] cell[d,T]).IsEquivalence) :
    let θ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack p₁ q₁) :=
      twoFiberProductCubeMap p₁ q₁ p₂ q₂ τ k i z d
    ∃ (sq : TwoCartesianSquareAt (Y := (twoFibreProductStack p₂ q₂).toSchPseudofunctor)
        pr₁[M₁; p₁, q₁] τ θ pr₁[M₂; p₂, q₂])
      (eρ : Cell(twoFibreProductStack p₂ q₂, C₁; θ ≫ pr₂[C₁; p₁, q₁], pr₂[C₂; p₂, q₂] ≫ k)),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[θ,T] fib[pr₂[C₂; p₂, q₂],T]
        fib[pr₂[C₁; p₁, q₁],T] fib[k,T] cell[eρ,T]).IsEquivalence) ∧
      ∀ T x,
        (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
            (z.hom.as.app T).toNatTrans.app ((pr₁[M₂; p₂, q₂].app T).toFunctor.obj x) ≫
            (i.app T).toFunctor.map
              (((twoFibreProductComm.{0, 1} p₂ q₂).hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm.{0, 1} p₁ q₁).hom.as.app T).toNatTrans.app
              ((θ.app T).toFunctor.obj x) ≫
            (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            (d.hom.as.app T).toNatTrans.app ((pr₂[C₂; p₂, q₂].app T).toFunctor.obj x) := by
  intro θ
  obtain ⟨sm, hm⟩ := exists_squareAt_of_squareComparison p₁ p₂ τ i z hz
  obtain ⟨sc, hc⟩ := exists_squareAt_of_squareComparison q₁ q₂ k i d hd
  obtain ⟨sq, eρ, sr, hr, hpt⟩ := twoCartesianSquareAt_cubeBaseChange p₁ q₁ p₂ q₂ τ k i z d
    sm hm sc hc
  exact ⟨sq, eρ, fun T => isEquivalence_of_twoCartesianSquareAt eρ sr
    ((cartesianSquareCell_eq_comm sr).symm.trans hr) T.as, hpt⟩

/-- Let `M₂ ⟶ B₂` and `C₂ ⟶ B₂` be the base changes of `M₁ ⟶ B₁` and `C₁ ⟶ B₁` along a
representable map `B₂ ⟶ B₁`, and let `C₂ ⟶ C₁` be representable. If `U₁`, the 2-fibre product of
`M₁` and `C₁`, is Deligne–Mumford, representable over `C₁` and has affine nodal charts over `M₁`,
then the 2-fibre product of `M₂` and `C₂` has the same properties, and `B₂` and `C₂` are algebraic.
-/
theorem twoFibreProduct_baseChange_geometry
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hB₁ : IsAlgebraicStack B₁) (hC₁ : IsAlgebraicStack C₁)
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (τ : StackInGroupoids.Hom M₂ M₁) (k : StackInGroupoids.Hom C₂ C₁)
    (i : StackInGroupoids.Hom B₂ B₁)
    (z : Cell(M₂, B₁; τ ≫ p₁, p₂ ≫ i)) (d : Cell(C₂, B₁; k ≫ q₁, q₂ ≫ i))
    (hz : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[τ,T] fib[p₂,T] fib[p₁,T] fib[i,T] cell[z,T]).IsEquivalence)
    (hd : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[k,T] fib[q₂,T] fib[q₁,T] fib[i,T] cell[d,T]).IsEquivalence)
    (hi : IsRepresentableWith (fun _ _ _ => True) i)
    (hk : IsRepresentableWith (fun _ _ _ => True) k)
    (hU₁ : IsDeligneMumford (twoFibreProductStack p₁ q₁))
    (hρ₁ : IsRepresentableWith (fun _ _ _ => True) pr₂[C₁; p₁, q₁])
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc₁ : hasAffineNodalSchemeCharts (X := twoFibreProductStack p₁ q₁) (S := M₁)
      pr₁[M₁; p₁, q₁]) :
    IsAlgebraicStack B₂ ∧ IsAlgebraicStack C₂ ∧
      IsDeligneMumford (twoFibreProductStack p₂ q₂) ∧
      IsRepresentableWith (fun _ _ _ => True) pr₂[C₂; p₂, q₂] ∧
      hasAffineNodalSchemeCharts (X := twoFibreProductStack p₂ q₂) (S := M₂) pr₁[M₂; p₂, q₂] := by
  obtain ⟨sq, eρ, hr, -⟩ := exists_cubeMap_squares p₁ q₁ p₂ q₂ τ k i z d hz hd
  obtain ⟨sr, -⟩ := exists_squareAt_of_squareComparison (M₁ := twoFibreProductStack p₁ q₁)
    (M₂ := twoFibreProductStack p₂ q₂) pr₂[C₁; p₁, q₁] pr₂[C₂; p₂, q₂]
    (twoFiberProductCubeMap p₁ q₁ p₂ q₂ τ k i z d) k eρ hr
  have hsq : IsTwoCartesian (A := twoFibreProductStack p₂ q₂) (B := twoFibreProductStack p₁ q₁)
      (twoFiberProductCubeMap p₁ q₁ p₂ q₂ τ k i z d) pr₁[M₂; p₂, q₂] pr₁[M₁; p₁, q₁] τ :=
    ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
  have hsr : IsTwoCartesian (A := twoFibreProductStack p₂ q₂) (B := twoFibreProductStack p₁ q₁)
      (twoFiberProductCubeMap p₁ q₁ p₂ q₂ τ k i z d) pr₂[C₂; p₂, q₂] pr₂[C₁; p₁, q₁] k :=
    ⟨sr.square, sr.apex_eq, sr.fst_heq, sr.snd_heq⟩
  have hπ₁ : IsRepresentableWith (fun _ _ _ => True) pr₁[M₁; p₁, q₁] :=
    IsRepresentableWith.representable
      (nodalSchemeCharts_proper_flat_fp pr₁[M₁; p₁, q₁] hU₁ hM₁ hc₁).2
  exact ⟨isAlgebraicStack_of_representable i hi hB₁, isAlgebraicStack_of_representable k hk hC₁,
    isDeligneMumford_of_representable pr₁[M₂; p₂, q₂]
      (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hsq) hπ₁) hM₂,
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hsr) hρ₁,
    hasAffineNodalSchemeCharts_of_isTwoCartesian hsq
      (system.closed pr₁[M₁; p₁, q₁] τ hU₁ hM₁ hM₂ hc₁).2⟩

end HodgeAtoms.Stack
