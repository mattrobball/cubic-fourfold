module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Functoriality
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.DifferentialSections
import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
public import StacksFrontier.Topology.Sheaves.Modules.Differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.scheme_section_cotangent_is_invertible
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import Mathlib.RingTheory.Kaehler.Basic
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base

import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.marked_chart_map
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.chart_arrow

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms.Stack

universe u

variable {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)

set_option quotPrecheck false in
local notation "Curves" => (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)

set_option backward.isDefEq.respectTransparency false

/-- Compatible chart comparisons give one natural family of representing
equivalences on all affine tests admitting a schematic presentation. -/
theorem markedLift_schematic
    (L : StackFiniteLocallyFreeModule Curves)
    (hcharts : (∃ α : ∀ (x : (markedCurveStack.{u} n).CoGrothendieck)
          (P : PointedPrestableFamily x.base n)
          (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total),
          e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom →
          (∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom) →
          ((L.pullback x).obj ≅ gwMarkedSectionCotangentLine.{u} P.toBase (P.marking i)),
        ∀ (x y : (markedCurveStack.{u} n).CoGrothendieck) (t : x ⟶ y)
          (P : PointedPrestableFamily x.base n)
          (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total)
          (heBase : e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom)
          (heMark : ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom)
          (Q : PointedPrestableFamily y.base n)
          (e' : (familyOf y.fiber).space.left.obj ≅ yoneda.obj Q.total)
          (he'Base : e'.hom ≫ yoneda.map Q.toBase = (familyOf y.fiber).space.hom.hom)
          (he'Mark : ∀ j, yoneda.map (Q.marking j) ≫ e'.inv = ((familyOf y.fiber).marking j).hom)
          (φ : P.total ⟶ Q.total),
          e.hom ≫ yoneda.map φ =
            (familyHom t.fiber).left.hom ≫
              pullback.fst (familyOf y.fiber).space.hom.hom (AlgSpace.ofScheme.map t.base).hom ≫
              e'.hom →
          ∀ (hπ : φ ≫ Q.toBase = P.toBase ≫ t.base)
            (hσ : P.marking i ≫ φ = t.base ≫ Q.marking i),
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (L.pullback y)).symm ≫
            (stackFiniteLocallyFree_trans L t).hom.hom ≫ (α x P e heBase heMark).hom =
            (Scheme.Modules.pullback t.base).map (α y Q e' he'Base he'Mark).hom ≫
              schemeSectionCotangentPullback Q.toBase (Q.marking i) P.toBase (P.marking i)
                t.base φ t.base hπ hσ)) :
      let obj {R : CommRingCat.{u}} (x : Family n (Spec R)) :
          (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
      let sections {R : CommRingCat.{u}} (x : Family n (Spec R)) : ModuleCat.{u} R :=
        (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op (obj x)))
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
        Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
      let schematic {R : CommRingCat.{u}} (x : Family n (Spec R)) : Prop :=
        ∃ (P : PointedPrestableFamily (Spec R) n)
          (e : (familyOf x).space.left.obj ≅ yoneda.obj P.total),
          e.hom ≫ yoneda.map P.toBase = (familyOf x).space.hom.hom ∧
          ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x).marking j).hom
        ∃ e : ∀ (R : CommRingCat.{u}) (x : Family n (Spec R)) (_ : schematic x) (N : ModuleCat.{u} R),
            (sections x ⟶ N) ≃ markedCurveInfinitesimalLifts (familyOf x) i N,
          ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (x : Family n (Spec A)) (y : Family n (Spec R))
            (hx : schematic x) (hy : schematic y) (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
            (N : ModuleCat.{u} R) (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
            (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
            (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
            ∀ (ω : sections y ⟶ N) (ω' : sections x ⟶ P),
              (∀ a, ω' (L.carrier.val.map t.op a) = (g (TrivSqZeroExt.inr (ω a))).snd) →
              let arrow := (familyHom t.fiber).left.hom ≫
                pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
              arrow.app (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) (e A x hx P ω').val =
                (familyOf y).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op (e R y hy N ω).val := by
  intro obj sections schematic
  obtain ⟨α, hα⟩ := hcharts
  have hp (R : CommRingCat.{u}) (x : Family n (Spec R)) (hx : schematic x) :
      ∃ (P : PointedPrestableFamily (Spec R) n)
        (e : (familyOf x).space.left.obj ≅ yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase = (familyOf x).space.hom.hom ∧
        ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x).marking j).hom := hx
  choose Q b hb hm using hp
  have hE := fun (R : CommRingCat.{u}) (x : Family n (Spec R)) (hx : schematic x)
      (N : ModuleCat.{u} R) =>
    markedLift_affine_equiv L x N (familyOf x) i (Q R x hx).toBase ((Q R x hx).marking i)
      ((Q R x hx).marking_comp_toBase i) (b R x hx) (hb R x hx) (hm R x hx i)
      (α (obj x) _ _ (hb R x hx) (hm R x hx))
  choose E hE using hE
  refine ⟨E, ?_⟩
  intro R A f x y hx hy t ht N P g hg hg' ω ω' hω
  obtain ⟨φ, hφ, hq, ha⟩ := markedLift_chart_arrow t (Q A x hx) (b A x hx)
    (hb A x hx) (hm A x hx) (Q R y hy) (b R y hy) (hb R y hy) (hm R y hy)
  have hu := hα _ _ t _ _ (hb A x hx) (hm A x hx) _ _ (hb R y hy) (hm R y hy)
    φ hφ hq (ha i)
  let p := (familyHom t.fiber).left.hom ≫
    pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
  have hφ' : (b A x hx).hom ≫ yoneda.map φ = p ≫ (b R y hy).hom :=
    hφ.trans (Category.assoc _ _ _).symm
  exact markedLift_chart_map L f x y t ht (familyOf y) (familyOf x) i
    (Q R y hy).toBase ((Q R y hy).marking i) (Q A x hx).toBase ((Q A x hx).marking i)
    (b R y hy) (b A x hx) (hm R y hy i) (hm A x hx i) p φ hφ' hq (ha i) N P
    _ _ hu g hg hg' ω ω' hω _ _ (hE R y hy N ω) (hE A x hx P ω')

end HodgeAtoms.Stack
