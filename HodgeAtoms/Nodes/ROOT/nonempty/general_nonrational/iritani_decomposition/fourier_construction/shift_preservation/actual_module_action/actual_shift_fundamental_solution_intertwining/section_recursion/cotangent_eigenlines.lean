module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.eigen_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.descend_eigenlines
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FiniteOrderBiproducts
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
open Scheme.Modules Stacks.AlgebraicGeometry.Scheme.Hom


open scoped MonObj
open TauCeti.AlgebraicGeometry
set_option quotPrecheck false
local notation "U" => _root_.SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
attribute [local instance high] SubMulAction.mulAction

/-- The pullback of the relative cotangent sheaf to the constant section
is a sum of lines indexed by the eigenspaces with degrees minus k times their weights. -/
theorem seidelCotangentEigenlines (hk : k = -1 ∨ k = 1) [ModObj (T₀).X Y.over]
    (hact : ∀ (s : ℂˣ) (z : ComplexPoint Y.over),
      Point.map ((toUnit Y.over ≫ ClosedPointAction.pointsEquiv.symm s) • (𝟙 Y.over)) z = s • z)
    (F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) (p : ComplexPoint F.over)
    (E : SeidelVariety k Y) (E₀ : SeidelVariety k pointVariety)
    (f : E.variety.over ⟶ E₀.variety.over)
    (hf : ∀ v y, Point.map f (E.points (seidelMk k v y)) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v (p ≫ i)))
    (e₁ : projectiveLine ℂ ≅ (P₁).left)
    (he₁ : e₁.hom ≫ (P₁).hom = projectiveLine ℂ ↘ S) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℤ) (L : J → InvertibleSheaf (P₁).left),
      (∀ a, w a = 0 ∨ w a ∈ Wt) ∧
      (∀ j : Wt, Fintype.card {a // w a = j.val} = (V j).rank (genericPoint F.scheme)) ∧
      (∀ a, ((InvertibleSheaf.pullback e₁.hom).obj (L a)).eulerDegree ℂ = -(k * w a)) ∧
      Nonempty ((pullback c.left).obj (relativeDifferentials f.left) ≅
        Limits.biproduct fun a => (L a).obj) := by
  obtain ⟨J,inst,w,m,r,π,e,hw,hn,hm,ho,hr,hπ,he⟩ :=
    seidelEigenTransition hact F i hWt V hV p E E₀ f hf c hc
  have hdeg (a : J) : -(k * w a) = -1 ∨ -(k * w a) = 0 ∨ -(k * w a) = 1 := by
    rcases hw a with ha|ha
    · simp [ha]
    have h := hWt ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases hk with rfl|rfl <;> rcases h with h|h <;> simp [h]
  choose L l hl ht using fun a => seidelWeightLineFrame π hπ e₁ he₁ _ (hdeg a)
  refine ⟨J,inst,w,L,hw,hn,hl,?_⟩
  have hqc := isQuasicoherent_relativeDifferentials f.left
  have hu : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (P).left
      ((pullback (P).hom).obj U) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (P).left).prop_of_iso
      (pullbackObjUnitIso (P).hom).symm (by infer_instance)
  have hcomp : ∀ v : SeidelVector, Point.map (c ≫ f)
      (vectorToComplexPoint (n := 1) v.val v.property) =
      E₀.points (seidelMk k v pointVarietyPoint) := by
    intro v
    change Point.map f (Point.map c _) = _
    rw [hc,hf]
  refine seidelDescendEigenlines E₀ (c ≫ f) hcomp π hπ c.left (p ≫ i).left
    (relativeDifferentials f.left) (relativeDifferentials Y.structureMap) e U
    (fun a => (L a).obj) m r hm ho hr l ?_
  intro u v s hs x hx hy xu xv pu pv
  obtain ⟨d,hd,hd'⟩ := he u v s hs _ xu xv pu pv
  refine ⟨d,fun a => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (s.val ^ (k * w a)),
    fun a => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (s.val ^ (-(k * w a))),
    hd,?_,hd',fun a => ht a u v s hs x hx hy⟩
  intro a
  rw [← map_mul, ← zpow_add₀ s.ne_zero, add_neg_cancel, zpow_zero, map_one]

end HodgeAtoms
