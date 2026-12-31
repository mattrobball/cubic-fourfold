module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.descend_points
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.iso_of_points

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open SeidelVarietyHelpers

/-- The coordinate lifting property identifies every admissible model with the chosen
one over an isomorphism of bases, respecting the marked total spaces on complex points. -/
theorem equivariantTangentModel_comparison
    (Y : Over S) [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [ModObj (T).X Y] [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)]
    {U₀ B₀ : Over S} {V₀ : Over B₀.left}
    {π₀ : U₀ ⟶ B₀}
    {cover₀ : U₀ ⊗ Y ⟶ (Over.map B₀.hom).obj V₀}
    {coordinates₀ : ComplexPoint U₀ ≃ₜ (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ))}
    {eB₀ : ComplexPoint B₀ ≃ₜ borelApproximation PUnit.{1} 2}
    {eV₀ : ComplexPoint ((Over.map B₀.hom).obj V₀) ≃ₜ
      borelApproximation (ComplexPoint Y) 2}
    {functions₀ : Fin (2 + 1) → U₀.left.presheaf.obj (Opposite.op ⊤)}
    {m₀ n₀ : ℕ}
    (hM : Smooth U₀.hom ∧ Smooth π₀.left ∧ Smooth cover₀.left ∧ Smooth V₀.hom ∧
      AlgebraicGeometry.IsIntegral B₀.left ∧ IsProjective B₀.hom ∧
        SmoothOfRelativeDimension m₀ B₀.hom ∧
      AlgebraicGeometry.IsIntegral ((Over.map B₀.hom).obj V₀).left ∧
        IsProjective ((Over.map B₀.hom).obj V₀).hom ∧
        SmoothOfRelativeDimension n₀ ((Over.map B₀.hom).obj V₀).hom ∧
      (∀ (u : ComplexPoint U₀) (j : Fin (2 + 1)), (coordinates₀ u).val j =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (functions₀ j))) ∧
      BorelAssociatedBundleChart 2 U₀ Y B₀ V₀ π₀ cover₀ coordinates₀ eB₀ eV₀)
    (hlift : ∀ (Z : Over S) (φ : Fin (2 + 1) → Z.left.presheaf.obj (Opposite.op ⊤)),
      (∀ z : Z.left, ∃ j, z ∈ Z.left.basicOpen (φ j)) →
      ∃ f : Z ⟶ U₀, ∀ j, f.left.appTop (functions₀ j) = φ j) :
    ∀ (U B : Over S) (V : Over B.left) (π : U ⟶ B)
      (cover : U ⊗ Y ⟶ (Over.map B.hom).obj V)
      (coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)))
      (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} 2)
      (eV : ComplexPoint ((Over.map B.hom).obj V) ≃ₜ
        borelApproximation (ComplexPoint Y) 2)
      (functions : Fin (2 + 1) → U.left.presheaf.obj (Opposite.op ⊤)) (m n : ℕ)
      [Smooth U.hom] [Smooth π.left] [Smooth cover.left]
      [AlgebraicGeometry.IsIntegral B.left] [IsProjective B.hom]
      [SmoothOfRelativeDimension m B.hom]
      [AlgebraicGeometry.IsIntegral ((Over.map B.hom).obj V).left]
      [IsProjective ((Over.map B.hom).obj V).hom]
      [SmoothOfRelativeDimension n ((Over.map B.hom).obj V).hom] [Smooth V.hom],
      (∀ (u : ComplexPoint U) (j : Fin (2 + 1)), (coordinates u).val j =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (functions j))) →
      BorelAssociatedBundleChart 2 U Y B V π cover coordinates eB eV →
      ∃ (a : (Over.map B.hom).obj V ≅ (Over.map B₀.hom).obj V₀)
        (b : B ≅ B₀),
        (a.hom ≫ (Over.homMk V₀.hom rfl :
            (Over.map B₀.hom).obj V₀ ⟶ B₀) =
          (Over.homMk V.hom rfl :
            (Over.map B.hom).obj V ⟶ B) ≫ b.hom) ∧
        (TopCat.ofHom (Point.continuousMap a.hom) ≫
          (TopCat.ofHom ⟨eV₀, eV₀.continuous⟩ :
            TopCat.of (ComplexPoint ((Over.map B₀.hom).obj V₀)) ⟶
              borelApproximation (ComplexPoint Y) 2) =
          (TopCat.ofHom ⟨eV, eV.continuous⟩ :
            TopCat.of (ComplexPoint ((Over.map B.hom).obj V)) ⟶
              borelApproximation (ComplexPoint Y) 2)) := by
  classical
  obtain ⟨_, _, _, _, hIntB₀, hProjB₀, hDimB₀, hIntV₀, hProjV₀, hDimV₀,
    hcoord₀, hchart₀⟩ := hM
  intro U B V π cover coordinates eB eV functions m n _ _ _ _ _ _ _ _ _ _ hcoord hchart
  have hopen : ∀ z : U.left, ∃ j, z ∈ U.left.basicOpen (functions j) := by
    let O : U.left.Opens := ⨆ j, U.left.basicOpen (functions j)
    have : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace U.hom
    intro z
    rw [← TopologicalSpace.Opens.mem_iSup]
    by_contra hz
    obtain ⟨w, hw, hc⟩ := nonempty_inter_closedPoints (Z := (O : Set U.left)ᶜ)
      ⟨z, hz⟩ O.isOpen.isClosed_compl.isLocallyClosed
    have hc' := mem_closedPoints_iff.mp hc
    let u : ComplexPoint U := ⟨pointOfClosedPoint U.hom w hc', 𝟙 _, by simp⟩
    apply (coordinates u).property
    funext j
    change (coordinates u).val j = 0
    by_contra hj
    rw [hcoord, ← ptEval_apply] at hj
    have hmem := mem_basicOpen_of_ptEval_ne_zero u (functions j) hj (IsLocalRing.closedPoint ℂ)
    have heq : (u.left : S ⟶ U.left) (IsLocalRing.closedPoint ℂ) = w :=
      pointOfClosedPoint_apply U.hom w hc' _
    rw [heq] at hmem
    exact hw (TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hmem⟩)
  obtain ⟨f, hf⟩ := hlift U functions hopen
  have hcoords (u : ComplexPoint U) : coordinates₀ (u ≫ f) = coordinates u := by
    apply Subtype.ext
    funext j
    rw [hcoord₀, hcoord, ← ptEval_apply, ptEval_comp, hf, ptEval_apply]
  have descend {A Q X : Over S} (q : A ⟶ Q) [Smooth q.left]
      [AlgebraicGeometry.IsIntegral Q.left] [Smooth Q.hom] [IsProper Q.hom]
      [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProper X.hom]
      {D : Type} (e : ComplexPoint Q ≃ D) (e' : ComplexPoint X ≃ D)
      (g : A ⟶ X) (hs : ∀ b : ComplexPoint Q, ∃ p : ComplexPoint A, p ≫ q = b)
      (he : ∀ p : ComplexPoint A, e' (p ≫ g) = e (p ≫ q)) :
      ∃ i : Q ≅ X, ∀ b : ComplexPoint Q, e' (b ≫ i.hom) = e b := by
    have : Surjective q.left := surjective_of_points q hs
    have hconst : ∀ p p' : ComplexPoint A, p ≫ q = p' ≫ q → p ≫ g = p' ≫ g := by
      intro p p' h
      apply e'.injective
      rw [he, he, h]
    obtain ⟨k, hk, _⟩ := existsUnique_descend_of_points q g hconst
    have heq (b : ComplexPoint Q) : e' (b ≫ k) = e b := by
      obtain ⟨p, rfl⟩ := hs b
      rw [Category.assoc, hk, he]
    have hmap : ⇑(Point.continuousMap k) = ⇑(e.trans e'.symm) := by
      funext b
      exact (e'.eq_symm_apply.mpr (heq b))
    have : IsIso k := isIso_of_bijective_points k (hmap.symm ▸ (e.trans e'.symm).bijective)
    exact ⟨asIso k, heq⟩
  have : Smooth B.hom := SmoothOfRelativeDimension.smooth m B.hom
  have : Smooth B₀.hom := SmoothOfRelativeDimension.smooth m₀ B₀.hom
  have : Smooth ((Over.map B.hom).obj V).hom := SmoothOfRelativeDimension.smooth n _
  have : Smooth ((Over.map B₀.hom).obj V₀).hom := SmoothOfRelativeDimension.smooth n₀ _
  have hrep := hchart.cover_surjective
  have hbase := hchart.base_comp
  have hbase₀ := hchart₀.base_comp
  rw [borelAssociatedBundleChart_iff] at hchart hchart₀
  have hsπ (b : ComplexPoint B) : ∃ u : ComplexPoint U, u ≫ π = b := by
    obtain ⟨⟨v, x⟩, hv⟩ := Quotient.exists_rep (eB b)
    refine ⟨coordinates.symm v, eB.injective ?_⟩
    have hu := (hchart.2 (coordinates.symm v)).1
    rw [Homeomorph.apply_symm_apply] at hu
    exact hu.trans hv
  have hb' (u : ComplexPoint U) : eB₀ (u ≫ f ≫ π₀) = eB (u ≫ π) := by
    rw [← Category.assoc]
    exact (hchart₀.2 (u ≫ f)).1.trans (by rw [hcoords]; exact (hchart.2 u).1.symm)
  obtain ⟨b, hb⟩ := descend π eB.toEquiv eB₀.toEquiv (f ≫ π₀) hsπ hb'
  have hsc (v : ComplexPoint ((Over.map B.hom).obj V)) :
      ∃ p : ComplexPoint (U ⊗ Y), p ≫ cover = v := by
    obtain ⟨u, y, hy⟩ := hrep v
    exact ⟨lift u y, hy⟩
  have ha' (p : ComplexPoint (U ⊗ Y)) :
      eV₀ (p ≫ (f ▷ Y) ≫ cover₀) = eV (p ≫ cover) := by
    have hp : ∃ (u : ComplexPoint U) (y : ComplexPoint Y), p = lift u y :=
      ⟨p ≫ fst U Y, p ≫ snd U Y, CartesianMonoidalCategory.hom_ext _ _
        (lift_fst _ _).symm (lift_snd _ _).symm⟩
    obtain ⟨u, y, rfl⟩ := hp
    rw [lift_whiskerRight_assoc]
    exact ((hchart₀.2 (u ≫ f)).2 y).trans (by rw [hcoords]; exact ((hchart.2 u).2 y).symm)
  obtain ⟨a, ha⟩ := descend cover eV.toEquiv eV₀.toEquiv ((f ▷ Y) ≫ cover₀) hsc ha'
  refine ⟨a, b, ?_, TopCat.hom_ext (ContinuousMap.ext ha)⟩
  apply hom_ext_points
  intro v
  rw [← Category.assoc, ← Category.assoc]
  apply eB₀.injective
  exact (hbase₀ (v ≫ a.hom)).trans
    ((congrArg (borelApproximationPointProjection (ComplexPoint Y) 2) (ha v)).trans
      ((hbase v).symm.trans (hb _).symm))

end HodgeAtoms
