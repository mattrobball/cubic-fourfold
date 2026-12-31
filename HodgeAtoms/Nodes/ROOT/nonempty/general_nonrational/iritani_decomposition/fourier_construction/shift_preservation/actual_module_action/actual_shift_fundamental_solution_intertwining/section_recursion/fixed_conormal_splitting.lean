module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.commuting_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.invariant_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_conormal_sequence
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
open MonoidalClosed CategoryTheory.Limits

/-- For normal weights in {-1,1}, the conormal sequence splits with a
torus-invariant section of the cotangent sheaf of the fixed component. -/
theorem seidelFixedConormalSplitting (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) :
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    letI : F.scheme.Over S := ⟨F.structureMap⟩
    letI : i.left.IsOver S := ⟨i.w⟩
    let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
    let q := cotangentMap ℂ i.left
    ∃ (hz : z ≫ q = 0) (b : (ShortComplex.mk z q hz).Splitting),
    ∀ t : 𝟙_ (Over S) ⟶ (T₀).X,
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    ∃ ca : i.left ≫ a.left = i.left,
    letI : a.left.IsOver S := ⟨a.w⟩
    let Ω := Y.scheme.relativeDifferentials ℂ
    b.s ≫ (Scheme.Modules.pullbackCongr ca.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i.left a.left).inv.app Ω ≫
      (Scheme.Modules.pullback i.left).map (cotangentMap ℂ a.left) = b.s := by
  letI : Y.scheme.Over S := ⟨Y.structureMap⟩
  letI : F.scheme.Over S := ⟨F.structureMap⟩
  letI : i.left.IsOver S := ⟨i.w⟩
  have : Smooth Y.structureMap := Y.smooth
  have : Smooth F.structureMap := F.smooth
  have : IsProjective Y.structureMap := Y.projective
  have : IsProjective F.structureMap := F.projective
  obtain ⟨hz, hex, hq⟩ := conormalSequence_fixedQuotient F.scheme Y.scheme Y.structureMap
    F.structureMap i.left i.w
  obtain ⟨m, r, hm, hs, ho, he⟩ := bigJFixed_conormal_eigen Y F i V hV
  let s := ClosedPointAction.pointsEquiv.symm (-1 : ℂˣ)
  let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ s) • (𝟙 Y.over)
  obtain ⟨ca, hca⟩ := he s
  have ha : i.left ≫ a.left = i.left := ca.trans (Category.id_comp _)
  letI : a.left.IsOver S := ⟨a.w⟩
  let Ω := Y.scheme.relativeDifferentials ℂ
  let d := (Scheme.Modules.pullbackCongr ha.symm).hom.app Ω ≫
    (Scheme.Modules.pullbackComp i.left a.left).inv.app Ω ≫
    (Scheme.Modules.pullback i.left).map (cotangentMap ℂ a.left)
  let w := fun j : Wt => F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
    ((ClosedPointAction.pointsEquiv s).val ^ (j : ℤ)))
  have hw (j : Wt) : IsUnit (w j - 1) := by
    let φ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ F.over.hom.appTop
    have h : IsUnit ((ClosedPointAction.pointsEquiv s).val ^ (j : ℤ) - 1) := by
      have hj := hWt j.property
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj <;> simp [s, hj, isUnit_iff_ne_zero] <;> norm_num
    have h' := h.map φ.hom
    rw [map_sub, map_one] at h'
    exact h'
  obtain ⟨b, hb⟩ := invariantSectionOfSummands hex (fun j => (V j).dual.obj) m r hm hs ho d
    (hq a.left a.w ha) (fun j => Scheme.Modules.globalSectionsSmul (V j).dual.obj (w j))
    (fun j => globalSectionsSmulDifference _ _ (hw j)) hca
  refine ⟨hz, b, ?_⟩
  intro t a'
  obtain ⟨ca', -⟩ := he t
  have ha' : i.left ≫ a'.left = i.left := ca'.trans (Category.id_comp _)
  letI : a'.left.IsOver S := ⟨a'.w⟩
  refine ⟨ha', ?_⟩
  exact hb _ (hq a'.left a'.w ha')
    (pointedCotangent_comm i.left a.left a'.left ha ha' (fixedTorusCotangent_comm Y s t))

end HodgeAtoms
