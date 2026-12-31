module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_component_degree_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.very_ample_component_map_degree_dichotomy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.constant_map_euler_degree
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeAtoms.Nodes.def.stack_layer.special_point_count
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.fibre_iso.cohomology_iso
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import StacksFrontier.AlgebraicGeometry.Quot.CurvesPrestableOpen

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

universe u

/-- The first cohomology of the structure sheaf of the total space of a
genus-zero prestable curve over an algebraically closed field vanishes. -/
theorem subsingleton_cohomology_unit_of_genusZero {K : Type u} [Field K] [IsAlgClosed K]
    {n : ℕ} (P : PointedPrestableFamily (Spec (.of K)) n)
    (hgenus : Stack.GenusZero P.toBase) :
    Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit P.total.ringCatSheaf) 1) := by
  have hZ : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit
        (Limits.pullback P.toBase (𝟙 (Spec (.of K)))).ringCatSheaf) 1) :=
    hgenus K (𝟙 (Spec (.of K)))
  haveI : IsIso (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) := inferInstance
  letI : (Limits.pullback P.toBase (𝟙 (Spec (.of K)))).Over (Spec (.of K)) :=
    ⟨Limits.pullback.snd _ _⟩
  let φ : Limits.pullback P.toBase (𝟙 (Spec (.of K))) ≅ P.total :=
    asIso (Limits.pullback.fst _ _)
  haveI : φ.hom.IsOver (Spec (.of K)) := ⟨by
    show Limits.pullback.fst P.toBase (𝟙 (Spec (.of K))) ≫ P.toBase =
      Limits.pullback.snd P.toBase (𝟙 (Spec (.of K)))
    rw [Limits.pullback.condition]
    simp⟩
  obtain ⟨e⟩ := nonempty_cohomology_trivial_linearEquiv_of_iso K φ 1
  haveI hZtriv : Subsingleton (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (Limits.pullback P.toBase (𝟙 (Spec (.of K))))).obj 1) := by
    rw [InvertibleSheaf.trivial_obj]
    exact (Scheme.Modules.subsingleton_cohomology_congr
      (TauCeti.SheafOfModules.freePUnitIsoUnit
        (Limits.pullback P.toBase (𝟙 (Spec (.of K)))).ringCatSheaf) 1).mpr hZ
  haveI hPtriv : Subsingleton (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial P.total).obj 1) :=
    ⟨fun a b ↦ by
      have hab : e.symm a = e.symm b := Subsingleton.elim _ _
      calc a = e (e.symm a) := (LinearEquiv.apply_symm_apply e a).symm
        _ = e (e.symm b) := by rw [hab]
        _ = b := LinearEquiv.apply_symm_apply e b⟩
  have h := hPtriv
  rw [InvertibleSheaf.trivial_obj] at h
  exact (Scheme.Modules.subsingleton_cohomology_congr
    (TauCeti.SheafOfModules.freePUnitIsoUnit P.total.ringCatSheaf) 1).mp h

/-- If the pullback of a very ample sheaf along a closed immersion `c` is the
stable-map polarization of `f`, then every component contracted by `f` has at
least three special points. -/
@[blueprint "fiber_trivial_implies_stable"]
theorem specialPoints_ge_three_of_polarization_pullback_isVeryAmple
    {K : Type u} [Field K] [IsAlgClosed K] {Y Q : Scheme.{u}}
    [Y.Over (Spec (.of K))] [Q.Over (Spec (.of K))]
    [IsSeparated (Y ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (n : ℕ) (P : PointedPrestableFamily (Spec (.of K)) n)
    (hgenus : Stack.GenusZero P.toBase)
    (f : P.total ⟶ Y) (hf : f ≫ (Y ↘ Spec (.of K)) = P.toBase)
    (H : InvertibleSheaf Y)
    (c : P.total ⟶ Q) (hc : c ≫ (Q ↘ Spec (.of K)) = P.toBase)
    [IsClosedImmersion c]
    (M : InvertibleSheaf Q) (hM : IsVeryAmple K Q M)
    (hiso : Nonempty ((InvertibleSheaf.pullback c).obj M ≅
      stableMapPolarization P f H))
    (v : Set P.total) (hv : v ∈ irreducibleComponents P.total)
    (hcontr : (⟨P, f, hf⟩ : PrestableMap (Y ↘ Spec (.of K)) n).IsContractedComponent v) :
    3 ≤ HodgeAtoms.specialPointCount P hv.1.genericPoint := by
  classical
  obtain ⟨eiso⟩ := hiso
  -- the normalization of the component `v`
  let g := P.total.fromSpecResidueField hv.1.genericPoint
  let ν := g.fromNormalization
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ P.toBase⟩
  haveI : AlgebraicGeometry.IsNoetherian P.total :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian P.toBase }
  -- degree of the polarization on the normalization is at least one
  have hPunit := subsingleton_cohomology_unit_of_genusZero P hgenus
  have ha : 1 ≤ InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback ν).obj (stableMapPolarization P f H)) := by
    have hdich := HodgeAtoms.veryAmple_componentMap_degree_dichotomy n P c hc M hM v hv
    dsimp only at hdich
    have hcnot : ¬ (⟨P, c, hc⟩ : PrestableMap (Q ↘ Spec (.of K)) n).IsContractedComponent v := by
      intro hcc
      have hinj : Function.Injective c :=
        (inferInstance : IsClosedImmersion c).isClosedEmbedding.injective
      have hvsub : v.Subsingleton := by
        intro x hx y hy
        apply hinj
        exact hcc.subsingleton_image (Set.mem_image_of_mem c hx) (Set.mem_image_of_mem c hy)
      have hinjν : Function.Injective ν ∧ Set.range ν = v :=
        HodgeAtoms.Stack.component_fromNormalization_injective_range K P.toBase hPunit hv
      have hdimN : topologicalKrullDim g.normalization = 1 := by
        obtain ⟨_, _, hNcurve, -, -, -, -⟩ :=
          HodgeAtoms.component_generic_normalization_is_modification K P.toBase hv
        haveI : Scheme.IsCurveOver (X := g.normalization) K := hNcurve
        exact Scheme.IsCurveOver.topologicalKrullDim_eq_one K
      haveI : Subsingleton g.normalization :=
        ⟨fun a b => hinjν.1 (hvsub (by
            have h1 : ν a ∈ Set.range ν := Set.mem_range_self a
            rwa [hinjν.2] at h1)
          (by
            have h1 : ν b ∈ Set.range ν := Set.mem_range_self b
            rwa [hinjν.2] at h1))⟩
      have hle : topologicalKrullDim g.normalization ≤ 0 :=
        topologicalKrullDim_zero_of_discreteTopology _
      rw [hdimN] at hle
      exact (by decide : ¬ ((1 : WithBot ℕ∞) ≤ 0)) hle
    have hge : 1 ≤ InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (ν ≫ c)).obj M) := by
      rcases hdich with ⟨hcc, -⟩ | ⟨-, hge⟩
      · exact absurd hcc hcnot
      · exact hge
    have e1 : ((InvertibleSheaf.pullback (ν ≫ c)).obj M) ≅
        (InvertibleSheaf.pullback ν).obj ((InvertibleSheaf.pullback c).obj M) :=
      ((InvertibleSheaf.pullbackComp ν c).app M).symm
    have e2 : ((InvertibleSheaf.pullback ν).obj ((InvertibleSheaf.pullback c).obj M)) ≅
        (InvertibleSheaf.pullback ν).obj (stableMapPolarization P f H) :=
      (InvertibleSheaf.pullback ν).mapIso eiso
    have hdeg := InvertibleSheaf.eulerDegree_congr K
      ((ObjectProperty.ι _).mapIso (e1 ≪≫ e2))
    rw [hdeg] at hge
    exact hge
  -- degree of `H` on the normalization is zero, since `f` contracts `v`
  have hd : InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback (ν ≫ f)).obj H) = 0 := by
    obtain ⟨p, hpclosed, hp⟩ := hcontr.exists_isClosed_singleton_image_eq
    have hνrange : ∀ x : g.normalization, ν x ∈ v := by
      have hrange := (HodgeAtoms.Stack.component_fromNormalization_injective_range
        K P.toBase hPunit hv).2
      intro x
      have h1 : ν x ∈ Set.range ν := Set.mem_range_self x
      rwa [hrange] at h1
    have hconst : ∀ x : g.normalization, (ν ≫ f) x = p := by
      intro x
      exact Set.mem_singleton_iff.mp (hp ▸ Set.mem_image_of_mem f (hνrange x))
    haveI : LocallyOfFiniteType (ν ≫ P.toBase) := by
      haveI : IsFinite ν :=
        HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K P.toBase _
      infer_instance
    exact HodgeAtoms.eulerDegree_pullback_eq_zero_of_constant (ν ≫ P.toBase)
      (Y ↘ Spec (.of K)) (ν ≫ f) (by rw [Category.assoc, hf]) p hpclosed hconst H
  have hform := HodgeAtoms.stableMapPolarization_componentDegree_formula n P f H hgenus v hv
  dsimp only at hform
  rw [hd] at hform
  have h3 : (3 : ℤ) ≤ (HodgeAtoms.specialPointCount P hv.1.genericPoint : ℤ) := by
    linarith
  exact_mod_cast h3

end HodgeAtoms.HilbertGraph
