module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_field_lift
import Mathlib.CategoryTheory.Sites.Sieves.Functoriality

/-!
# The comparison functor sends étale coverings to coverings

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…scheme_etale_comparison.comparison_dense_subsite.preserves_covering.family_cover` (stated there
for `ℂ`-schemes; nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A jointly surjective family of étale morphisms in the small étale category of a scheme `S`
maps, under the comparison functor, to a covering family of the scheme-object site of the stack
`h_S`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.family_cover"]
theorem schemeEtaleComparison_familyCover (S : Scheme.{u}) {ι : Type*}
    (U : S.Etale) (V : ι → S.Etale) (f : ∀ i, V i ⟶ U)
    (hEtale : ∀ i, Etale (f i).left)
    (hcover : ⋃ i, Set.range ((f i).left) = Set.univ) :
    Sieve.ofArrows (fun i => (schemeEtaleComparisonFunctor S).obj (V i))
      (fun i => (schemeEtaleComparisonFunctor S).map (f i)) ∈
        schemeObjectSite (schemeStack S).toSchPseudofunctor
          ((schemeEtaleComparisonFunctor S).obj U) := by
  classical
  let X := (schemeStack S).toSchPseudofunctor
  let Fc := schemeEtaleComparisonFunctor S
  let forget := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
  have hpt : ∀ x : U.left, ∃ i : ι, x ∈ Set.range ((f i).left) := by
    intro x
    have hx : x ∈ ⋃ i, Set.range ((f i).left) := by
      simp [hcover]
    exact Set.mem_iUnion.mp hx
  choose idx hmem using hpt
  let V₀ : U.left → S.Etale := fun x => V (idx x)
  let f₀ : ∀ x, V₀ x ⟶ U := fun x => f (idx x)
  let Y : U.left → InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun A : SchemeChartEtaleObjectData X => A.object) := fun x => Fc.obj (V₀ x)
  let g : ∀ x, Y x ⟶ Fc.obj U := fun x => Fc.map (f₀ x)
  have hle : Sieve.ofArrows Y g ≤
      Sieve.ofArrows (fun i => Fc.obj (V i)) (fun i => Fc.map (f i)) := by
    intro W ψ hψ
    obtain ⟨x, a, rfl⟩ := (Sieve.mem_ofArrows_iff Y g ψ).mp hψ
    exact Sieve.downward_closed _
      (Sieve.ofArrows_mk (fun i => Fc.obj (V i)) (fun i => Fc.map (f i)) (idx x)) a
  have hsmall : Sieve.ofArrows Y g ∈ schemeObjectSite X (Fc.obj U) := by
    let R : Presieve (Fc.obj U) := Presieve.ofArrows Y g
    have hR : R ∈ (etalePrecoverage X).comap forget (Fc.obj U) := by
      rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, etalePrecoverage_mem_iff]
      constructor
      · intro W φ hφ
        cases hφ with
        | mk x =>
          rw [schemeEtaleComparisonFunctor_map_φ]
          exact (schemeYoneda_morphism_isEtale_iff U.left (V₀ x).left (f₀ x).left).mp
            (hEtale (idx x))
      · intro p
        obtain ⟨fp, rfl⟩ := Points.exists_rep p
        obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
        let _ : Field K := hK.toField
        let pt : fp.S :=
          (Scheme.Hom.homeomorph e.hom).symm (Classical.arbitrary (α := ↥(Spec K)))
        let v : fp.S ⟶ U.left := fp.x
        let y0 : U.left := v pt
        obtain ⟨w0, hw0⟩ := hmem y0
        obtain ⟨L, hL, iLU, w, hiw⟩ :=
          exists_fieldPoint_lift (a := (f₀ y0).left) fp.isSpecOfField v w0
            ⟨pt, by simpa [f₀, y0] using hw0⟩
        refine ⟨forget.obj (Y y0), forget.map (g y0), Presieve.ofArrows.mk y0,
          Points.mk ⟨L, hL, w⟩, ?_⟩
        rw [schemeEtaleComparisonFunctor_map_φ, AlgSpace.ofScheme_map_hom]
        erw [Points.map_mk]
        apply Points.sound
        refine ⟨L, hL, 𝟙 L, iLU, ?_⟩
        exact hiw
    exact Precoverage.generate_mem_toGrothendieck hR
  exact (schemeObjectSite X).superset_covering hle hsmall

end HodgeAtoms.Stack
