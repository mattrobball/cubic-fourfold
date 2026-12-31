module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_stages
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_cap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.padded_moving
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_stage_cut
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Use the moving presentation at the first stage and the ordered complex at the last.
The normalization path gives the filtered cut between them weight by weight. -/
theorem movingStages : StageConstruction := by
  constructor
  intro emb F hF _ E desc G hg desc' hd g Q₀ hQ dQ hdQ inc m free e kQ zQ V₀ U R
    hemb π corr hc X Y q Q πQ gp B₁ Bzero c₁ c₀ r₁ r₀ supp₀ hs₀ q₀ u hfree N S n s rN rS K hK
    D path χ hQcap hN hS
  obtain ⟨V,hV,B,r,support,_,hr,hB,_⟩ := bigJFixed_arm_euler F hF E desc π corr hc
  obtain ⟨K₀,hK₀,hl,hz⟩ := bigJFixed_padded_moving F hF E desc G hg g emb hemb V hV B
    (fun l i _ => hB l i)
  let C := fun l => Function.extend emb (B l) (fun _ => stackFiniteLocallyFree_zero _)
  let c := fun l => Function.extend emb (r l) (fun _ => 0)
  let W := fun (l : ℤ) (A : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X)
    (j : Fin 2) i => if j = 0 then stackFiniteLocallyFree_pullback g.left (C l i)
      else stackFiniteLocallyFree_pullback inc.left (A i)
  let w := fun (l : ℤ) (a : (Fin 1 →₀ ℤ) → ℕ) (j : Fin 2) => if j = 0 then c l else a
  let H := fun (j : Fin 2) => if j = 0 then K₀ else K
  have hrank (l : ℤ) (A : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X)
      (a : (Fin 1 →₀ ℤ) → ℕ) (ha : ∀ i x, ∀ t : x.base, ((A i).pullback x).rank t = a i) :
      ∀ j i x, ∀ t : x.base, ((W l A j i).pullback x).rank t = w l a j i := by
    intro j i
    by_cases hj : j = 0
    · simp only [W,w,ite_eq_left hj]
      exact movingStageRank g.left emb (B l) (r l) (hr l) i
    · simp only [W,w,ite_eq_right hj]
      exact stackFiniteLocallyFree_pullback_rank inc.left _ _ (ha i)
  have hcut (i : Fin 1 →₀ ℤ) (hi : i ≠ 0) :
      FilteredCut (OnBase G).X
        ((List.ofFn fun j => N j i).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _))
        (fun j => S j i) (K₀ i) (K i) := by
    obtain ⟨A₀,A₁,h₀,hz',⟨h₁⟩,hp⟩ := path i hi
    have ei : Nonempty (A₀ ≅ DerivedCategory.Q.obj (K₀ i)) := by
      by_cases h : i ∈ Set.range emb
      · obtain ⟨j,rfl⟩ := h
        exact ⟨(h₀ j rfl).some.symm ≪≫ (hl j (fun hj => hi ((congrArg emb hj).trans hemb))).some⟩
      · exact ⟨(hz' h).iso (hz i h)⟩
    exact movingStageCut _ _ _ _ A₀ A₁ ei.some h₁ hp
  apply (stages_iff ..).mpr
  intro P k
  refine k gp B₁ Bzero c₁ c₀ r₁ r₀ supp₀ hs₀ q₀ u hfree (W (-1) B₁) (W 0 Bzero)
    (w (-1) c₁) (w 0 c₀) N S n s (hrank _ _ _ r₁) (hrank _ _ _ r₀) rN rS
    rfl rfl rfl rfl H ?_ hcut hl hz hQcap hN hS
  intro j i hi
  by_cases hj : j = 0
  · simp only [W,H,ite_eq_left hj]
    exact hK₀ i hi
  · simp only [W,H,ite_eq_right hj]
    exact hK i hi
end HodgeAtoms.BigJAssembly
