module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.vertical_weight_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.tangent_determinant_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.vertical_determinant_sequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.tangent_extension
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.projective_line
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_iso
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveLine

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry MonoidalClosed
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
namespace HodgeAtoms
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "PL" => TauCeti.AlgebraicGeometry.projectiveLine ℂ

/-- Along a section over a projective line the anticanonical bundle
is the vertical determinant times a line of degree two. The vertical
degree is the signed multiplicity of the given line splitting times k. -/
theorem seidelSectionDeterminantDegree {X Y B : Scheme.{0}}
    [X.Over Pt] [Y.Over Pt] [B.Over Pt] [IsProper (X ↘ Pt)]
    (x : X) (hdim : topologicalKrullDim X ≤ 1) (e : PL ≅ X)
    (he : e.hom ≫ (X ↘ Pt) = PL ↘ Pt) (d : ℕ) [SmoothOfRelativeDimension d (Y ↘ Pt)]
    (f : Y ⟶ B) [Smooth f] [Smooth (B ↘ Pt)] (hf : f ≫ (B ↘ Pt) = Y ↘ Pt)
    (c : X ⟶ Y) (hc : c ≫ (Y ↘ Pt) = X ↘ Pt) [IsIso (c ≫ f)]
    (D : InvertibleSheaf Y)
    (hD : Nonempty ((SheafOfModules.exteriorPower Y.sheaf d).obj
      ((ihom (Y.relativeDifferentials ℂ)).obj (SheafOfModules.unit Y.ringCatSheaf)) ≅ D.obj))
    (Tv : FiniteLocallyFreeSheaf Y) (hv : Nonempty (Tv.dual.obj ≅ Stacks.Smooth.cotangentSheaf f))
    {n : ℕ} (L : Fin n → InvertibleSheaf X)
    (hs : Nonempty ((Scheme.Modules.pullback c).obj Tv.obj ≅ Limits.biproduct fun j => (L j).obj))
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (r : Wt → ℕ) (w : Fin n → ℤ)
    (hw : ∀ j, w j = 0 ∨ w j ∈ Wt)
    (hcard : ∀ a : Wt, Fintype.card {j // w j = a.val} = r a)
    (k : ℤ) (hd : ∀ j, ((InvertibleSheaf.pullback e.hom).obj (L j)).eulerDegree ℂ = k * w j) :
    ∃ A C : InvertibleSheaf X,
      Nonempty (((InvertibleSheaf.pullback c).obj D).obj ≅ (InvertibleSheaf.tensorProduct A C).obj) ∧
      A.eulerDegree ℂ = k * ((if h : 1 ∈ Wt then (r ⟨1, h⟩ : ℤ) else 0) -
        (if h : -1 ∈ Wt then (r ⟨-1, h⟩ : ℤ) else 0)) ∧ C.eulerDegree ℂ = 2 := by
  let b := e.hom ≫ (c ≫ f)
  have hb : b ≫ (B ↘ Pt) = PL ↘ Pt := by simp only [b, Category.assoc, hf, hc, he]
  have : IsIso b := by unfold b; infer_instance
  have : SmoothOfRelativeDimension 0 b := by infer_instance
  have : SmoothOfRelativeDimension (0 + 1) (b ≫ (B ↘ Pt)) := by
    rw [hb]
    infer_instance
  have : SmoothOfRelativeDimension 1 (B ↘ Pt) :=
    SmoothOfRelativeDimension.of_comp_surjective (m := 0) b _
  obtain ⟨T, ht, _, ⟨hT⟩⟩ := seidelTangentDeterminantComparison ℂ Y d
  obtain ⟨U, hu, hU, _⟩ := seidelTangentDeterminantComparison ℂ B 1
  obtain ⟨S, hS, ⟨i⟩, ⟨j⟩, ⟨l⟩⟩ := exists_pullback_tangent_shortExact f (B ↘ Pt) c
    Tv T.obj U.obj hv (by rw [hf]; exact ht) hu
  let V := (FiniteLocallyFreeSheaf.pullback c).obj Tv
  let v : V.obj ≅ (Scheme.Modules.pullback c).obj Tv.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj c Tv)
  obtain ⟨s⟩ := hs
  obtain ⟨A, ha, ⟨φ⟩⟩ := verticalDeterminantSequence x c (c ≫ f) V L (v ≪≫ s) T U S hS
    (i ≪≫ v.symm) j l
  refine ⟨_, (InvertibleSheaf.pullback (c ≫ f)).obj ((FiniteLocallyFreeSheaf.determinant B 1).obj U), ?_, verticalWeightDegree hdim e he A L
    (eqToIso (congrArg ObjectProperty.FullSubcategory.obj ha) ≪≫ v ≪≫ s) hWt r w hw hcard k hd, ?_⟩
  · obtain ⟨h⟩ := hD
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj c D) ≪≫
      (Scheme.Modules.pullback c).mapIso (hT ≪≫ h).symm ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj c _).symm ≪≫ (ObjectProperty.ι _).mapIso φ⟩
  · obtain ⟨u⟩ := tangentDeterminant_pullback_isIso ℂ b hb 1
    rw [← hU, ← LineBundleClass.eulerDegree_mk,
      ← LineBundleClass.eulerDegree_pullback_of_isIso e.hom he,
      ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, LineBundleClass.pullback_mk,
      LineBundleClass.eulerDegree_mk]
    exact (InvertibleSheaf.eulerDegree_congr (k := ℂ) ((ObjectProperty.ι _).mapIso u.symm)).trans
      projectiveLine_tangentDeterminant_eulerDegree

end HodgeAtoms
