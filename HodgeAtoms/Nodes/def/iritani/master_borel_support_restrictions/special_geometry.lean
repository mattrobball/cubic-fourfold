module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import Hironaka.Scheme.BlowUp.Glue.Global
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Other.AlgebraicGeometry.ComplexPoint.DenseNonvanishing
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.blowup_bridge

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A centre all of whose points have codimension at least `2` is not everything. -/
theorem support_ne_top_of_codim {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (I : X.IdealSheafData) (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    I.support ≠ ⊤ := by
  intro h
  have hη : genericPoint X ∈ Set.range I.subschemeι := by
    rw [I.range_subschemeι, h]
    trivial
  obtain ⟨z, hz⟩ := hη
  obtain ⟨m, -, hm⟩ := hcodim z
  have h0 : Order.coheight (genericPoint X) = 0 :=
    Order.coheight_eq_zero.2 fun y _ => genericPoint_specializes y
  rw [hz, h0, Nat.cast_eq_zero] at hm
  omega

/-- The complex points of a smooth blow-up of a smooth integral complex variety along a centre
which is not everything form a path connected space, in which the points away from the
exceptional divisor are dense. -/
theorem blowUp_complexPoint_pathConnected_and_dense
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left]
    (I : X.left.IdealSheafData) (hI : I.support ≠ ⊤) [Smooth (I.blowUpπ ≫ X.hom)] :
    PathConnectedSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))) ∧
      ∃ V : TopologicalSpace.Opens (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))),
        Dense (V : Set (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom)))) ∧
        ∀ x ∈ V, I.blowUpπ x.underlying ∉ (I.support : Set X.left) := by
  obtain ⟨e, he⟩ := exists_iso_blowup_of_isBlowUp (Scheme.IdealSheafData.blowUp.isBlowUp I)
  have hint : AlgebraicGeometry.IsIntegral I.blowup := I.isIntegral_blowup hI
  have hU : Nonempty I.support.compl := by
    by_contra h
    refine hI (eq_top_iff.mpr fun x _ => ?_)
    by_contra hx
    exact h ⟨⟨x, hx⟩⟩
  obtain ⟨u⟩ := hU
  let U : X.left.Opens := I.support.compl
  obtain ⟨x', hx'⟩ : ∃ x' : I.blowup, I.blowupToBase x' ∈ U := by
    let v : (I.blowupToBase ⁻¹ᵁ U).toScheme := (inv (I.blowupToBase ∣_ U)) u
    exact ⟨v.1, v.2⟩
  have hb : I.blowUpπ (e.inv x') ∈ U := by
    have h : e.inv ≫ I.blowUpπ = I.blowupToBase := by
      rw [← he, Iso.inv_hom_id_assoc]
    have h' : I.blowUpπ (e.inv x') = I.blowupToBase x' := by
      rw [← h]
      rfl
    rw [h']
    exact hx'
  have : Nonempty I.blowUp := ⟨e.inv x'⟩
  have hintB : AlgebraicGeometry.IsIntegral I.blowUp := isIntegral_of_isOpenImmersion e.hom
  let B : Over S := Over.mk (I.blowUpπ ≫ X.hom)
  have : AlgebraicGeometry.IsIntegral B.left := hintB
  have : Smooth B.hom := ‹Smooth (I.blowUpπ ≫ X.hom)›
  have : IsLocallyNoetherian S := inferInstance
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  refine ⟨(ComplexPoint.pathConnectedSpace_iff_connectedSpace B).2
    (ComplexPoint.connectedSpace B), ?_⟩
  let UB : B.left.Opens := I.blowUpπ ⁻¹ᵁ U
  have : Nonempty UB := ⟨⟨e.inv x', hb⟩⟩
  exact ⟨⟨Point.overOpen UB, Point.isOpen_overOpen UB⟩, ComplexPoint.dense_overOpen B UB,
    fun x hx => hx⟩

/-- The closed subscheme cut out by the kernel of a closed immersion is the source of the
immersion, and so is smooth of the same relative dimension. -/
theorem exists_iso_ker_subscheme_of_isClosedImmersion {X W : Over S} (j : X ⟶ W)
    [IsClosedImmersion j.left] (n : ℕ) [SmoothOfRelativeDimension n X.hom] :
    ∃ e : j.left.ker.subscheme ≅ X.left, e.hom ≫ j.left = j.left.ker.subschemeι ∧
      SmoothOfRelativeDimension n (j.left.ker.subschemeι ≫ W.hom) := by
  have hker_eq : j.left.ker.subschemeι.ker = j.left.ker := j.left.ker.ker_subschemeι
  have : IsIso (IsClosedImmersion.lift j.left.ker.subschemeι j.left hker_eq.le) :=
    IsClosedImmersion.isIso_lift _ _ hker_eq
  let e : j.left.ker.subscheme ≅ X.left :=
    (asIso (IsClosedImmersion.lift j.left.ker.subschemeι j.left hker_eq.le)).symm
  have he_fac : e.hom ≫ j.left = j.left.ker.subschemeι := by
    refine (Iso.inv_comp_eq (asIso (IsClosedImmersion.lift j.left.ker.subschemeι j.left
      hker_eq.le))).2 ?_
    exact (IsClosedImmersion.lift_fac j.left.ker.subschemeι j.left hker_eq.le).symm
  refine ⟨e, he_fac, ?_⟩
  have hres : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} n) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension n) := hres.toRespects
  have hcomp : j.left.ker.subschemeι ≫ W.hom = e.hom ≫ X.hom := by
    rw [← he_fac, Category.assoc, Over.w j]
  rw [hcomp]
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@SmoothOfRelativeDimension n) e.hom X.hom).2 inferInstance

/-- The ideal of the image of an equivariant closed immersion is invariant under the group. -/
theorem ker_comap_smul_eq_comap_snd {G : Over S} [GrpObj G] [Flat G.hom] {X W : Over S}
    [ModObj G X] [ModObj G W] (j : X ⟶ W) [IsModHom G j] [IsClosedImmersion j.left] :
    j.left.ker.comap (ModObj.smul (M := G) (X := W)).left =
      j.left.ker.comap (snd G W).left := by
  obtain ⟨hq, ha, -⟩ := equivariantActionSquares (G := G) j
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j.left ha).symm.trans
    (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j.left hq)

end HodgeAtoms
