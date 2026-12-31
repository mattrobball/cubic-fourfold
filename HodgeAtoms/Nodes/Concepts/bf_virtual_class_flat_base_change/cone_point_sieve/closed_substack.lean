module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Two closed substacks of the total spaces cut out by the same equations at points correspond. -/
theorem closedSubstack_eq_inverseImage_of_criteria {X X' S S' V V' : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {p' : StackInGroupoids.Hom X' S'}
    {g : StackInGroupoids.Hom X' X} {i : StackInGroupoids.Hom S' S}
    (e : (g ≫ p : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ p' ≫ i)
    (charts : ∀ (W : RelativeConeEmbeddingChart p) (x : X'.toSchPseudofunctor.CoGrothendieck)
      (φ : (Pseudofunctor.CoGrothendieck.map g).obj x ⟶ W.point),
      ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
        ∃ (W' : RelativeConeEmbeddingChart p') (sq : RelativeChartSquare (g := g) (i := i) e W W')
          (φ' : restrictPoint x f ⟶ W'.point), (Pseudofunctor.CoGrothendieck.map g).map φ' ≫ sq.pointMap =
            (Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap x f) ≫ φ)
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    (Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop)
    (q : StackInGroupoids.Hom V X) (q' : StackInGroupoids.Hom V' X') (gV : StackInGroupoids.Hom V' V)
    (over : gV.vcomp q = q'.vcomp g) (Z : ClosedSubstack V) (Z' : ClosedSubstack V')
    (m : ∀ y : V.toSchPseudofunctor.CoGrothendieck, N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map q).obj y)))
    (m' : ∀ y : V'.toSchPseudofunctor.CoGrothendieck,
      N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj ((Pseudofunctor.CoGrothendieck.map q').obj y))))
    (hm : ∀ y, HEq (m ((Pseudofunctor.CoGrothendieck.map gV).obj y)) (m' y))
    (hZ : ∀ y : V.toSchPseudofunctor.CoGrothendieck, Z.objects.prop ⟨op y.base⟩ y.fiber ↔
      conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map q).obj y) (m y) ∈ Scheme.fppfTopology y.base)
    (hZ' : ∀ y : V'.toSchPseudofunctor.CoGrothendieck, Z'.objects.prop ⟨op y.base⟩ y.fiber ↔
      conePointSieve (N := stackFiniteLocallyFree_pullback g N) (stackFiniteLocallyFree_pullbackMap g δ)
        (SquareFrame e Good) ((Pseudofunctor.CoGrothendieck.map q').obj y) (m' y) ∈ Scheme.fppfTopology y.base) :
    Z' = Z.inverseImage gV := by
  have key : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : V'.toSchPseudofunctor.obj T),
      Z'.objects.prop T x ↔ (Z.inverseImage gV).objects.prop T x := by
    intro T x
    let y : V'.toSchPseudofunctor.CoGrothendieck := ⟨T.as.unop, x⟩
    have hy : (Pseudofunctor.CoGrothendieck.map q).obj ((Pseudofunctor.CoGrothendieck.map gV).obj y) =
        (Pseudofunctor.CoGrothendieck.map g).obj ((Pseudofunctor.CoGrothendieck.map q').obj y) :=
      congrArg (fun a => (Pseudofunctor.CoGrothendieck.map a).obj y) over
    refine Iff.trans ?_ (ClosedSubstack.mem_inverseImage_iff _ gV T x).symm
    refine (hZ' y).trans ((conePointSieve_square_iff charts δ Good
      ((Pseudofunctor.CoGrothendieck.map q').obj y) (m' y)).trans ?_)
    exact (conePointSieve_mem_congr hy (hm y)).symm.trans (hZ ((Pseudofunctor.CoGrothendieck.map gV).obj y)).symm
  exact le_antisymm (ClosedSubstack.le_iff.mpr fun T x => (key T x).mp) (ClosedSubstack.le_iff.mpr fun T x => (key T x).mpr)

end HodgeAtoms.Stack
