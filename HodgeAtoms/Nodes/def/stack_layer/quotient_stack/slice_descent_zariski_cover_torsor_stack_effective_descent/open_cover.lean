module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_prestack_zariski
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.structure_gluing
import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

@[blueprint "slice_descent_zariski_cover_torsor_stack_open_cover"]
theorem quotientSlice_terminal_essSurj_zariski_openCover (G : Over S) [GrpObj G]
    {Q : Over S} (_hQ : IsTerminal Q) [ModObj G Q]
    {T : Over S} {I : Type*} (U : I → Over S) (f : ∀ i, U i ⟶ T)
    (hf : ∀ i, IsOpenImmersion (f i).left)
    (hcov : ∀ x : T.left, ∃ i, x ∈ Set.range (f i).left) :
    ((quotientSlice G Q).toDescentData f).EssSurj := by
  -- One member of the family for each point of `T`: a subfamily indexed by a type in universe `u`.
  choose c hc using hcov
  have hsub : ((quotientSlice G Q).toDescentData (fun x : T.left => f (c x))).EssSurj :=
    ⟨fun D => by
      obtain ⟨x, a, -⟩ := quotientSlice_openCover_structureGlue G
        (fun x : T.left => U (c x)) (fun x => f (c x)) (fun x => hf (c x))
        (fun x => ⟨x, hc x⟩) D
      exact ⟨x, ⟨a⟩⟩⟩
  have hpre : (quotientSlice G Q).IsPrestack (Scheme.zariskiTopology.over S) :=
    quotientSlice_isPrestack_zariski G Q
  have hcover : Sieve.ofArrows (fun x : T.left => U (c x)) (fun x => f (c x)) ∈
      Scheme.zariskiTopology.over S T := by
    rw [show Scheme.zariskiTopology.over S =
      (Scheme.zariskiPrecoverage.comap (Over.forget S)).toGrothendieck from
        over_toGrothendieck_eq_toGrothendieck_comap_forget _ S]
    apply Precoverage.generate_mem_toGrothendieck
    simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows,
      Scheme.ofArrows_mem_precoverage_iff, Over.forget_map]
    exact ⟨fun x => ⟨x, hc x⟩, fun x => hf (c x)⟩
  have hff := Pseudofunctor.fullyFaithfulToDescentData (F := quotientSlice G Q)
    (fun x : T.left => f (c x)) hcover
  have := hff.full
  have := hff.faithful
  have : ((quotientSlice G Q).toDescentData (fun x : T.left => f (c x))).IsEquivalence := { }
  have hle : Sieve.ofArrows (fun x : T.left => U (c x)) (fun x => f (c x)) ≤
      Sieve.ofArrows U f := by
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨x⟩
    exact Sieve.ofArrows_mk U f (c x)
  have : ((quotientSlice G Q).toDescentData f).IsEquivalence :=
    Pseudofunctor.DescentData.isEquivalence_toDescentData_of_sieve_le
      (F := quotientSlice G Q) hcover hle
  infer_instance

end HodgeAtoms.Stack
