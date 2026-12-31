module

public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_translate
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.marked_fibre
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.marked_motion
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.frame_mark
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_leading
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.saturated_open_quotient
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "M" => Pseudofunctor.CoGrothendieck.map
local notation "pt" K:max => Spec (CommRingCat.of K)

set_option backward.isDefEq.respectTransparency false in
/-- A section that separates markings over fields and admits any affine rescaling
determines a weight on the fibre of a generically framed line. -/
theorem marked_orbit_leading_weight
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    {D : StackInGroupoids.{0}} (q : StackInGroupoids.Hom Q.X D)
    (t : StackInGroupoids.Hom (schemeStack S) D)
    (sq : IsTwoCartesian k Y.toBase q t)
    (L : StackFiniteLocallyFreeModule D)
    (τ : L.carrier.val.obj (op (schemePointObject t)))
    (shift : ∀ (R : Type) [CommRing R] (u : Rˣ)
      (z : D.toSchPseudofunctor.obj ⟨op (pt R)⟩)
      (α : (⟨pt R,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject t),
      ∃ β : (⟨pt R,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject t,
        L.carrier.val.map β.op τ =
          specSectionScalar (Q := D) z u.val • L.carrier.val.map α.op τ)
    (sep : ∀ (F : Type) [Field F] (z : D.toSchPseudofunctor.obj ⟨op (pt F)⟩)
      (α β : (⟨pt F,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject t),
      L.carrier.val.map α.op τ = L.carrier.val.map β.op τ → α = β)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (P : StackFiniteLocallyFreeModule Q.X)
    (hP : ∀ (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (P.pullback x).rank t = 1)
    (B : Set (dmFiniteTypeProperStacks.points V.W.toStack))
    (hB : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (T_B : ClosedSubstack V.W.toStack)
    (hTB : ∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
      T_B.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ B)
    (frame : let U := T_B.openComplement (V.W.toStackOver Y)
      Nonempty ((stackFiniteLocallyFree_pullback
        ((U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k) P).carrier ≅
          (stackFiniteLocallyFree_unit U.1.X).carrier)) :
    let U := T_B.openComplement (V.W.toStackOver Y)
    let j := (U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k
    ∀ (K : Type) [Field K] (x : U.1.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let y := (Pseudofunctor.CoGrothendieck.map j).obj ⟨Spec (CommRingCat.of K), x⟩
      let R := TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Q.X.toSchPseudofunctor Q.X.isGroupoid)
      ∃ (α : (M q).obj y ⟶ schemePointObject t) (a : ℤ) (b : P.carrier.val.obj (op y)),
        b ≠ 0 ∧ ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (pt F)⟩),
          let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨pt F,z⟩
          ∀ (f g : w ⟶ y) (r : (R.obj.obj (op w))ˣ),
            L.carrier.val.map ((M q).map g ≫ α).op τ =
              r.val • L.carrier.val.map ((M q).map f ≫ α).op τ →
            P.carrier.val.map g.op b = (r ^ a).val • P.carrier.val.map f.op b := by
  intro U j K _ x y R
  obtain ⟨φ,hφ,ho,ha⟩ := sq.exists_trivialization_arrows
  let A := stackFiniteLocallyFree_pullback q L
  let v := fun z : Y.X.toSchPseudofunctor.CoGrothendieck => L.carrier.val.map (φ z).op τ
  have hn {w z : Y.X.toSchPseudofunctor.CoGrothendieck} (f : w ⟶ z) :
      A.carrier.val.map ((M k).map f).op (v z) = v w := by
    exact (specSectionScalar_map_comp L ((M q).map ((M k).map f)) (φ z) τ).trans
      (by rw [hφ])
  obtain ⟨z,hz,δ,hδ,hv⟩ := orbit_translate k V.W C hV B hB T_B hTB A v hn K x.obj x.property
    (by
      intro R _ i u
      obtain ⟨z,a,ha,he⟩ := marked_affine_motion k q _ φ ho L τ x.obj.obj i u (shift R u)
      refine ⟨z,a,ha,he.trans ?_⟩
      have hs : specSectionScalar (Q := D) ((M q).obj ((M k).obj ⟨pt R,z⟩)).fiber u.val =
          specSectionScalar (Q := Q.X) ((M k).obj ⟨pt R,z⟩).fiber u.val :=
        (specSectionScalar_apply (Q := D) _ _).trans (specSectionScalar_apply (Q := Q.X) _ _).symm
      rw [hs]
      exact congrArg (fun s : L.carrier.val.obj (op ((M q).obj ((M k).obj ⟨pt R,z⟩))) =>
        specSectionScalar (Q := Q.X) ((M k).obj ⟨pt R,z⟩).fiber u.val • s)
          (specSectionScalar_map_comp L ((M q).map a) (φ ⟨pt K,x.obj.obj⟩) τ).symm)
    (by
      intro z a hb he
      have h := sep K _ ((M q).map a ≫ φ ⟨pt K,x.obj.obj⟩) (φ ⟨pt K,z⟩)
        ((specSectionScalar_map_comp L ((M q).map a) (φ ⟨pt K,x.obj.obj⟩) τ).symm.trans he)
      obtain ⟨b,hb',_⟩ := ha _ _ _ a hb h
      obtain ⟨c,_⟩ := exists_ι_map_of_base_eq_id b hb'
      exact ⟨c⟩)
  let i := U.2.left.vcomp (V.W.inclusionOver Y).left
  let ψ := fun w : U.1.X.toSchPseudofunctor.CoGrothendieck => φ ((M i).obj w)
  have hψ {w z : U.1.X.toSchPseudofunctor.CoGrothendieck} (b : w ⟶ z) :
      (M q).map ((M j).map b) ≫ ψ z = ψ w := by
    unfold j
    rw [map_vcomp_map]
    exact hφ ((M i).map b)
  obtain ⟨s,hs,hs0⟩ := unitSection_of_pullback_iso_unit j P frame.some
  let z' : U.1.X.toSchPseudofunctor.obj ⟨op (pt (RatFunc K))⟩ := ⟨z,hz⟩
  let Z : U.1.X.toSchPseudofunctor.CoGrothendieck := ⟨pt (RatFunc K),z'⟩
  let X : U.1.X.toSchPseudofunctor.CoGrothendieck := ⟨pt K,x⟩
  obtain ⟨a,b,hb,h⟩ := orbit_frame_leading_weight P A hP δ hδ (s X) (s Z)
    (L.carrier.val.map (ψ X).op τ) (L.carrier.val.map (ψ Z).op τ) (hs0 _ z') hv
    (fun _ _ w f => frame_pullback_ne_zero j P s hs hs0 w X f)
    (by
      intro F _ w f g he
      have heq := sep F _ ((M q).map f ≫ ψ Z) ((M q).map g ≫ ψ Z)
        (((specSectionScalar_map_comp L ((M q).map f) (ψ Z) τ).symm.trans he).trans
          (specSectionScalar_map_comp L ((M q).map g) (ψ Z) τ))
      refine frame_eq_of_marking_eq j P s hs q _ ψ hψ ?_ Z _ f g heq
      intro W l r a hbase he'
      obtain ⟨c,hc,ec⟩ := ha W l.obj.obj r.obj.obj a hbase he'
      obtain ⟨d,ed⟩ := exists_ι_map_of_base_eq_id c hc
      let d' : l ⟶ r := ObjectProperty.homMk (ObjectProperty.homMk d)
      refine ⟨(Pseudofunctor.CoGrothendieck.ι U.1.X.toSchPseudofunctor W).map d', ?_⟩
      unfold j
      rw [map_vcomp_map]
      exact (congrArg (M k).map
        ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι i W d').trans ed)).trans ec)
  refine ⟨ψ X,a,b,hb,?_⟩
  intro F _ z w f g r he
  apply h F z f g r
  exact ((specSectionScalar_map_comp L ((M q).map g) (ψ X) τ).trans he).trans
    (congrArg (fun s : L.carrier.val.obj (op ((M q).obj w)) => r.val • s)
      (specSectionScalar_map_comp L ((M q).map f) (ψ X) τ).symm)

end HodgeAtoms.Stack
