module

public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_unique_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_line_trivial_of_cocone
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic

/-!
# Lines on the stack of curves are trivial along families of three-marked smooth genus-zero curves
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A vector bundle of rank one on the spectrum of a field is trivial. -/
theorem nonempty_trivial_iso_of_rank_one_spec_field {K : Type u} [Field K]
    (E : FiniteLocallyFreeSheaf (Spec (.of K))) (hE : ∀ t, E.rank t = 1) :
    Nonempty ((InvertibleSheaf.toFiniteLocallyFree (Spec (.of K))).obj
      (InvertibleSheaf.trivial (Spec (.of K))) ≅ E) := by
  let L : InvertibleSheaf (Spec (.of K)) :=
    ⟨E.obj, (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one E).mpr hE⟩
  let : Field (CommRingCat.of K) := inferInstanceAs (Field K)
  obtain ⟨e⟩ := (InvertibleSheaf.nonempty_iso_trivial_iff_free L).mpr
    (Module.Free.of_divisionRing (CommRingCat.of K) _)
  exact ⟨((InvertibleSheaf.toFiniteLocallyFree _).mapIso e.symm).trans
    (ObjectProperty.isoMk _ (Iso.refl _))⟩

/-- Two arrows of a contravariant Grothendieck category with the same base agree if arrows from
the source fibre object to the restrictions of the target are unique. -/
theorem coGrothendieck_hom_eq_of_subsingleton {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {x y : F.CoGrothendieck} (g g' : x ⟶ y)
    (hb : g.base = g'.base)
    (h : ∀ b : x.base ⟶ y.base,
      Subsingleton (x.fiber ⟶ (F.map b.op.toLoc).toFunctor.obj y.fiber)) :
    g = g' := by
  obtain ⟨b, f⟩ := g
  obtain ⟨b', f'⟩ := g'
  obtain rfl : b = b' := hb
  have := h b
  exact congrArg _ (Subsingleton.elim f f')

set_option quotPrecheck false in
/-- The object `z` of the stack of three-marked curves is represented by a smooth scheme family. -/
local notation "Line[" z "]" => ∃ C : PointedPrestableFamily _ 3,
  GenusZero C.toBase ∧ Smooth C.toBase ∧
    Nonempty ((ShrinkHoms.fromShrinkHoms z).obj.of ≅ MarkedCurveFamily.ofPointed C)

/-- Let a stack over the complex numbers map to the stack of three-marked curves so that every
value is a smooth scheme family. Then every line on the stack of curves pulls back to a trivial
line: every family is, in exactly one way, the pullback of one curve over the complex numbers. -/
theorem stackLine_pullback_iso_unit_of_smooth_three_pointed (Z : StackOver (Spec (.of ℂ)))
    (hG : IsGroupoidValued (markedCurveStack.{0} 3))
    (hS : (markedCurveStack.{0} 3).IsStack Scheme.fppfTopology)
    (b : Z.X.toSchPseudofunctor ⟶ markedCurveStack 3)
    (L : StackFiniteLocallyFreeModule (⟨markedCurveStack 3, hG, hS⟩ : StackInGroupoids))
    (hL : ∀ x, ∀ t : x.base, FiniteLocallyFreeSheaf.rank (L.pullback x) t = 1)
    (hb : ∀ (V : Scheme.{0}) (x : Z.X.toSchPseudofunctor.obj ⟨op V⟩),
      Line[((b.app ⟨op V⟩).toFunctor.obj x)]) :
    Nonempty ((stackFiniteLocallyFree_pullback (Z := Z.X)
        (Y := ⟨markedCurveStack 3, hG, hS⟩) b L).carrier ≅
      (stackFiniteLocallyFree_unit Z.X).carrier) := by
  obtain ⟨ξ, hξ⟩ := exists_smooth_three_pointed_complex
  let o : (markedCurveStack.{0} 3).CoGrothendieck := ⟨Spec (.of ℂ), ξ⟩
  obtain ⟨θ⟩ := nonempty_trivial_iso_of_rank_one_spec_field (L.pullback o) (hL o)
  let q (x : Z.X.toSchPseudofunctor.CoGrothendieck) : x.base ⟶ Spec (.of ℂ) :=
    ((Z.toBase.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as
  have hq {x' x : Z.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x) : f.base ≫ q x = q x' := by
    have h1 := Discrete.eq_of_hom ((Z.toBase.app ⟨op x'.base⟩).toFunctor.map f.fiber)
    have h2 := Discrete.eq_of_hom
      ((Z.toBase.naturality f.base.op.toLoc).hom.toNatTrans.app x.fiber)
    exact (h1.trans h2).symm
  have hu (x : Z.X.toSchPseudofunctor.CoGrothendieck) (g : x.base ⟶ Spec (.of ℂ)) :
      Nonempty (Unique ((b.app ⟨op x.base⟩).toFunctor.obj x.fiber ⟶
        ((markedCurveStack.{0} 3).map g.op.toLoc).toFunctor.obj ξ)) :=
    nonempty_unique_markedCurveStack_hom g _ _ (hb x.base x.fiber)
      (markedCurveStack_map_smooth g ξ hξ)
  refine stackFiniteLocallyFree_pullback_iso_unit_of_cocone (Z := Z.X)
    (Y := ⟨markedCurveStack 3, hG, hS⟩) b L o θ (fun x => ⟨q x, (hu x (q x)).some.default⟩) ?_
  intro x' x f
  exact coGrothendieck_hom_eq_of_subsingleton _ _ (hq f)
    (fun g => (hu x' g).some.instSubsingleton)

end HodgeAtoms.Stack
