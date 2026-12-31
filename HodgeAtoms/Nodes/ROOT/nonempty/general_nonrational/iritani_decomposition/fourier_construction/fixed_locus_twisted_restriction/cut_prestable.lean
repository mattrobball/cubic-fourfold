module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_retract
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- The schematic closure of a labelled punctured component adds only
the attaching section. Its original open lifts as an open immersion. -/
theorem bigJFixed_cut_off_node {C X S : Scheme.{0}} (i : X ⟶ C) [IsClosedImmersion i]
    (s : S ⟶ X) (U V : C.Opens) [QuasiCompact U.ι] (hi : i.ker = U.ι.ker)
    (hd : Disjoint (U : Set C) V)
    (hc : (U : Set C) ∪ V = (Set.range (s ≫ i))ᶜ) :
    ∃ e : U.toScheme ⟶ X, IsOpenImmersion e ∧ e ≫ i = U.ι ∧
      Set.range e = (Set.range s)ᶜ := by
  let e := IsClosedImmersion.lift i U.ι hi.le
  have he : e ≫ i = U.ι := IsClosedImmersion.lift_fac ..
  have ho : IsOpenImmersion (e ≫ i) := by rw [he]; infer_instance
  have inj := (IsClosedImmersion.isClosedEmbedding i).injective
  refine ⟨e,MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_id_snd_comp_mono e i).flip ho,he,?_⟩
  have mem (x : X) : i x ∈ Set.range (s ≫ i) ↔ x ∈ Set.range s := by
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y, inj hy⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,rfl⟩
  have cl : closure (Set.range i) = closure (U : Set C) := by
    rw [← Scheme.Hom.support_ker, hi, Scheme.Hom.support_ker, U.range_ι]
  ext x
  rw [Set.mem_compl_iff, ← mem, ← Set.mem_compl_iff, ← hc]
  constructor
  · rintro ⟨a,rfl⟩
    left
    rw [← Scheme.Hom.comp_apply,he]
    exact a.property
  · rintro (hu|hv)
    · rw [← U.range_ι, ← he] at hu
      obtain ⟨a,ha⟩ := hu
      exact ⟨a, inj ha⟩
    · have h : i x ∈ closure (U : Set C) := cl ▸ subset_closure (Set.mem_range_self x)
      obtain ⟨a,ha,hb⟩ := mem_closure_iff.mp h V V.isOpen hv
      exact (Set.disjoint_left.mp hd hb ha).elim

/-- For either cut piece, prestability can be checked solely by giving
smooth one-dimensional étale charts along the new marking. -/
theorem bigJFixed_cut_prestable {X Y C S : Scheme.{0}} (π : C ⟶ S) [PrestableFamily π]
    {i : X ⟶ C} [IsClosedImmersion i] {j : Y ⟶ C} {s : S ⟶ X} {t : S ⟶ Y}
    (h : IsPushout s t i j) (hs : s ≫ i ≫ π = 𝟙 S)
    (U V : C.Opens) [QuasiCompact U.ι] (hi : i.ker = U.ι.ker)
    (hd : Disjoint (U : Set C) V) (hc : (U : Set C) ∪ V = (Set.range (s ≫ i))ᶜ)
    (smooth : ∀ y : S, ∃ (W : Scheme.{0}) (k : W ⟶ X), Etale k ∧
      s y ∈ Set.range k ∧ SmoothOfRelativeDimension 1 (k ≫ i ≫ π)) :
    PrestableFamily (i ≫ π) := by
  obtain ⟨e,he,eq,cov⟩ := bigJFixed_cut_off_node i s U V hi hd hc
  obtain ⟨_,con,_⟩ := bigJFixed_cut_retract π h hs
  refine { toIsProper := inferInstance, toGeometricallyConnected := con,
           atWorstNodalOfRelativeDimensionOne := ?_ }
  have localChart (x : X) : ∃ (W : Scheme.{0}) (k : W ⟶ X), Etale k ∧
      x ∈ Set.range k ∧ AtWorstNodalOfRelativeDimensionOne (k ≫ i ≫ π) := by
    by_cases hx : x ∈ Set.range s
    · obtain ⟨y,rfl⟩ := hx
      obtain ⟨W,k,hk,hm,hn⟩ := smooth y
      exact ⟨W,k,hk,hm,AtWorstNodalOfRelativeDimensionOne.of_smooth _⟩
    refine ⟨_,e,inferInstance,by rw [cov]; exact hx,?_⟩
    rw [← Category.assoc,eq]
    exact (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := π)).comp_of_etale _
  choose W k hk hm hn using localChart
  exact AtWorstNodalOfRelativeDimensionOne.of_etale_cover _ k (fun x => ⟨x,hm x⟩) hn

end HodgeAtoms
