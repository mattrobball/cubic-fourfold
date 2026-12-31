module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_prestack_zariski
import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

@[blueprint "slice_descent_zariski_cover_torsor_stack_sieve_reduction"]
theorem quotientSlice_terminal_essSurj_zariski_of_openCovers (G : Over S) [GrpObj G]
    {Q : Over S} (_hQ : IsTerminal Q) [ModObj G Q]
    (hFamily : ∀ {T : Over S} {I : Type (u + 1)} (U : I → Over S)
      (f : ∀ i, U i ⟶ T) (hf : ∀ i, IsOpenImmersion (f i).left)
      (hcov : ∀ x : T.left, ∃ i, x ∈ Set.range (f i).left),
      ((quotientSlice G Q).toDescentData f).EssSurj)
    {T : Over S} (R : Sieve T)
    (hR : R ∈ Scheme.zariskiTopology.over S T) :
    ((quotientSlice G Q).toDescentData (fun f : R.arrows.category => f.obj.hom)).EssSurj := by
  haveI hpre : (quotientSlice G Q).IsPrestack (Scheme.zariskiTopology.over S) :=
    quotientSlice_isPrestack_zariski G Q
  have hJ : Scheme.zariskiTopology.over S =
      (Scheme.zariskiPrecoverage.comap (Over.forget S)).toGrothendieck :=
    over_toGrothendieck_eq_toGrothendieck_comap_forget _ S
  have hR' : R ∈ (Scheme.zariskiPrecoverage.comap (Over.forget S)).toGrothendieck T := by
    rwa [← hJ]
  obtain ⟨R₀, hR₀, hle⟩ :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hR'
  obtain ⟨I, U, f, hf⟩ := Presieve.exists_eq_ofArrows R₀
  subst hf
  -- hR₀ : Presieve.ofArrows U f ∈ comap-precoverage T
  -- hle : Presieve.ofArrows U f ≤ R.arrows
  have hcov : ∀ x : T.left, ∃ i, x ∈ Set.range (f i).left := by
    have := hR₀
    simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows,
      Scheme.ofArrows_mem_precoverage_iff, Over.forget_map] at this
    exact this.1
  have hopen : ∀ i, IsOpenImmersion (f i).left := by
    have := hR₀
    simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows,
      Scheme.ofArrows_mem_precoverage_iff, Over.forget_map] at this
    exact this.2
  -- the cover is effective: EssSurj, hence IsEquivalence with the prestack FF
  have hcover : Sieve.ofArrows U f ∈ Scheme.zariskiTopology.over S T := by
    rw [hJ]
    exact Precoverage.generate_mem_toGrothendieck hR₀
  haveI : (quotientSlice G Q).IsPrestack (Scheme.zariskiTopology.over S) := hpre
  have hff : ((quotientSlice G Q).toDescentData f).FullyFaithful :=
    Pseudofunctor.fullyFaithfulToDescentData (F := quotientSlice G Q) (X := U) f hcover
  haveI hfull : ((quotientSlice G Q).toDescentData f).Full := hff.full
  haveI hfaith : ((quotientSlice G Q).toDescentData f).Faithful := hff.faithful
  haveI : ((quotientSlice G Q).toDescentData f).EssSurj := hFamily U f hopen hcov
  haveI hEq : ((quotientSlice G Q).toDescentData f).IsEquivalence := { }
  have hle' : Sieve.ofArrows U f ≤ Sieve.ofArrows (fun g : R.arrows.category => g.obj.left) 
      (fun g : R.arrows.category => g.obj.hom) := by
    rw [show Sieve.ofArrows (fun g : R.arrows.category => g.obj.left)
        (fun g : R.arrows.category => g.obj.hom) = R from Sieve.ofArrows_category R]
    rw [← Sieve.generate_sieve R]
    exact Sieve.generate_mono hle
  have hEquiv : ((quotientSlice G Q).toDescentData (fun g : R.arrows.category => g.obj.hom)).IsEquivalence :=
    Pseudofunctor.DescentData.isEquivalence_toDescentData_of_sieve_le
      (F := quotientSlice G Q) (f := fun g : R.arrows.category => g.obj.hom)
      (X' := U) (f' := f) hcover hle'
  exact hEquiv.essSurj

end HodgeAtoms.Stack
