module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps
public import Hironaka.AnalyticSpace.KSpace
public import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.FullyFaithful
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.StructureSheafMono
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_surjective.normalization_generic_points_dense_image
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child6.api

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

/-- The normalization unit followed by the branch difference is zero: both branch residues of a
pulled-back function equal its residue at the node. -/
private theorem unit_comp_branchDifference_eq_zero {X Y : Scheme.{0}} (f : X ⟶ Y)
    {ι : Type} [Finite ι] (q : ι → Y) (x : ι → Fin 2 → X)
    (hx : ∀ i j, f (x i j) = q i)
    (hbij : ∀ i j, Function.Bijective
      (((Y.residueFieldCongr (hx i j)).inv ≫ f.residueFieldMap (x i j)).hom))
    [HasBiproduct (fun i => Y.skyscraperResidueField (q i))] :
    let source : Y.Modules :=
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)
    let u : SheafOfModules.unit Y.ringCatSheaf ⟶ source :=
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
    let unitMod : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    (u ≫ branchDifference f q x hx hbij : unitMod ⟶ ⨁ fun i => Y.skyscraperResidueField (q i)) = 0 := by
  intro source u unitMod
  let uMod : unitMod ⟶ source := u
  let δ : source ⟶ ⨁ fun i => Y.skyscraperResidueField (q i) := branchDifference f q x hx hbij
  change uMod ≫ δ = 0
  refine biproduct.hom_ext _ _ fun i => ?_
  rw [Category.assoc, zero_comp]
  have hcomp : δ ≫ biproduct.π (fun i' => Y.skyscraperResidueField (q i')) i =
      nodalNormalizationBranchDifferenceComponent X Y f (q i) (x i 0) (x i 1)
        (hx i 0) (hx i 1) (hbij i 0) (hbij i 1) :=
    biproduct.lift_π _ i
  rw [hcomp]
  apply (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := Y)).map_injective
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <| LinearMap.ext fun a => ?_
  change (nodalNormalizationBranchDifferenceComponent X Y f (q i) (x i 0) (x i 1)
        (hx i 0) (hx i 1) (hbij i 0) (hbij i 1)).app U.unop (uMod.app U.unop a) = 0
  by_cases hqU : q i ∈ U.unop
  · apply (Y.skyscraperResidueFieldEquiv (q i) hqU).injective
    rw [map_zero, nodalNormalizationBranchDifferenceComponent_app X Y f (q i) (x i 0) (x i 1)
      (hx i 0) (hx i 1) (hbij i 0) (hbij i 1) hqU (uMod.app U.unop a)]
    dsimp only [nodalNormalizationBranchDifferenceValue]
    have heval : ∀ (j : Fin 2),
        let e_j : Y.residueField (q i) ≃+* X.residueField (x i j) :=
          RingEquiv.ofBijective (((Y.residueFieldCongr (hx i j)).inv ≫
            f.residueFieldMap (x i j)).hom) (hbij i j)
        e_j.symm (X.evaluation (f ⁻¹ᵁ U.unop) (x i j)
          (by change f (x i j) ∈ U.unop; rw [hx i j]; exact hqU)
          (uMod.app U.unop a)) = Y.evaluation U.unop (q i) hqU a := by
      intro j e_j
      apply e_j.injective
      rw [RingEquiv.apply_symm_apply]
      have hb : f (x i j) = q i := hx i j
      change X.evaluation (f ⁻¹ᵁ U.unop) (x i j) _ (f.app U.unop a) =
        (f.residueFieldMap (x i j)).hom
          ((Y.residueFieldCongr hb).inv.hom (Y.evaluation U.unop (q i) hqU a))
      have hnat := Scheme.evaluation_naturality_apply f (x i j)
        (by change f (x i j) ∈ U.unop; rw [hb]; exact hqU) a
      rw [← hnat]
      congr 1
      have hcongr : ∀ (y : Y) (hy : f (x i j) = y) (hyU : y ∈ U.unop),
          (Y.residueFieldCongr hy).inv.hom (Y.evaluation U.unop y hyU a) =
            Y.evaluation U.unop (f (x i j)) (hy.symm ▸ hyU) a := by
        rintro _ rfl _; simp
      exact (hcongr (q i) hb hqU).symm
    rw [heval 0, heval 1, sub_self]
  · exact (Y.subsingleton_skyscraperResidueField (q i) hqU).elim _ _

/-- Sectionwise form of `unit_comp_branchDifference_eq_zero`. -/
private theorem unit_branchDifference_app_eq_zero {X Y : Scheme.{0}} (f : X ⟶ Y)
    {ι : Type} {_ : Finite ι} (q : ι → Y) (x : ι → Fin 2 → X)
    (hx : ∀ i j, f (x i j) = q i)
    (hbij : ∀ i j, Function.Bijective
      (((Y.residueFieldCongr (hx i j)).inv ≫ f.residueFieldMap (x i j)).hom))
    {_ : HasBiproduct (fun i => Y.skyscraperResidueField (q i))}
    (V : Y.Opens) (g : Y.presheaf.obj (op V)) :
    ((branchDifference f q x hx hbij).val.app (op V))
      ((SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom).val.app (op V) g) = 0 := by
  have h := unit_comp_branchDifference_eq_zero f q x hx hbij
  have h' := congrArg (fun φ => φ.val.app (op V) g) h
  refine h'.trans ?_
  first
  | rfl
  | simp

/-- For a reduced scheme of finite type over a field, the normalization along the generic
points is scheme-theoretically dominant, so its unit is injective on every open. -/
private theorem fromNormalization_unit_app_injective (k : Type) [Field k] (D : Scheme.{0})
    (rho : D ⟶ Spec (.of k)) [AlgebraicGeometry.IsReduced D] [LocallyOfFiniteType rho] [QuasiCompact rho] :
    let g := Limits.Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)
    letI : QuasiCompact g := generic_residue_field_coproduct_quasi_compact k D rho
    letI : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated k D rho
    ∀ V : D.Opens, Function.Injective
      ((SheafOfModules.unitToPushforwardObjUnit
        (Scheme.Hom.fromNormalization g).toRingCatSheafHom).val.app (op V)) := by
  intro g V
  have : QuasiCompact g := generic_residue_field_coproduct_quasi_compact k D rho
  have : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated k D rho
  have hg : IsDominant g :=
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_generic_points_dense_image
      k D rho inferInstance inferInstance inferInstance
  have hcomp : IsDominant (g.toNormalization ≫ g.fromNormalization) := by
    rw [g.toNormalization_fromNormalization]; exact hg
  have : IsDominant g.fromNormalization :=
    IsDominant.of_comp (f := g.toNormalization) (g := g.fromNormalization)
  have : IsSchemeTheoreticallyDominant g.fromNormalization :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  exact g.fromNormalization.app_injective V

/-- Ordinary unit step: if the normalization unit `u` is sectionwise injective,
`u ≫ δ = 0`, and on every affine target chart the kernel of `δ` on the preimage
chart is exactly the image of pullback from the target chart (with pullback
sectionwise injective), then the ordinary unit `𝒪 ⟶ ρ_*𝒪` is an isomorphism. -/
private theorem ordinaryUnitIsIso_of_chartKernel
    {Cs Cp : Scheme.{0}} (ρs : Cp ⟶ Cs)
    {source Qsh : Cp.Modules}
    (u : SheafOfModules.unit Cp.ringCatSheaf ⟶ source)
    (δ : source ⟶ Qsh)
    (huinj : ∀ V : Cp.Opens, Function.Injective (u.val.app (op V)))
    (huδ : ∀ (V : Cp.Opens) (g : Cp.presheaf.obj (op V)),
      (δ.val.app (op V)) ((u.val.app (op V)) g) = 0)
    (hchart : ∀ U : Cs.Opens, IsAffineOpen U →
      let V : Cp.Opens := ρs ⁻¹ᵁ U
      let pullU : Cs.presheaf.obj (op U) → source.val.obj (op V) :=
        fun f => (u.val.app (op V)) (ρs.app U f)
      Function.Injective pullU ∧
      (∀ g : source.val.obj (op V), (δ.val.app (op V)) g = 0 ↔ ∃ f, pullU f = g)) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit ρs.toRingCatSheafHom) := by
  refine Stacks.AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_app_affineOpens _ (fun U => ?_)
  obtain ⟨hinjU, hker⟩ := hchart U.val U.property
  have happ : ∀ a : Cs.presheaf.obj (op U.val),
      ((SheafOfModules.toSheaf Cs.ringCatSheaf).map
          (SheafOfModules.unitToPushforwardObjUnit ρs.toRingCatSheafHom)).hom.app
            (op U.val) a
        = (ρs.app U.val) a :=
    fun a => Stacks.AlgebraicGeometry.Scheme.Hom.app_unitToPushforwardObjUnit ρs U.val a
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    rw [happ a, happ b] at hab
    apply hinjU
    show (u.val.app (op (ρs ⁻¹ᵁ U.val))) ((ρs.app U.val) a)
        = (u.val.app (op (ρs ⁻¹ᵁ U.val))) ((ρs.app U.val) b)
    rw [hab]
  · intro g
    have hg0 : (δ.val.app (op (ρs ⁻¹ᵁ U.val)))
        ((u.val.app (op (ρs ⁻¹ᵁ U.val))) g) = 0 := huδ (ρs ⁻¹ᵁ U.val) g
    obtain ⟨f, hf⟩ := (hker _).mp hg0
    refine ⟨f, ?_⟩
    rw [happ f]
    apply huinj (ρs ⁻¹ᵁ U.val)
    show (u.val.app (op (ρs ⁻¹ᵁ U.val))) ((ρs.app U.val) f)
        = (u.val.app (op (ρs ⁻¹ᵁ U.val))) g
    exact hf

/-- Ordinary-unit step of `stabilization_fiber_unit.child3`: from the chart calculation, the
ordinary structure-sheaf unit `𝒪 ⟶ ρ_* 𝒪` is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child3.ordinary"]
theorem stabilization_fiber_unit_ordinary_iso
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (hβ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      Y.scheme Y.structureMap n S ξ.obj β)
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (hβ' : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      Y.scheme Y.structureMap (n - 1) S ζ.obj β)
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (hmarks : ∀ i : Fin (n - 1),
      ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ =
        ζ.obj.of.obj.curve.marking i)
    (K : Type) [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ S.left)
    (hcontract :
      let Fₛ := ξ.obj.of.obj.pullback s
      let Gₛ := ζ.obj.of.obj.pullback s
      let ρₛ : Fₛ.curve.total ⟶ Gₛ.curve.total :=
        pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
          (by simpa using hbase.symm) (by simp)
      ∃ (Z : Set Gₛ.curve.total) (hZ : IsClosed Z),
        let U : Gₛ.curve.total.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
        Z.Finite ∧
        IsIso (pullback.snd ρₛ U.ι))
    (hchart :
    let Fₛ := ξ.obj.of.obj.pullback s
    let Gₛ := ζ.obj.of.obj.pullback s
    let C'ₛ : Scheme.{0} := Fₛ.curve.total
    let Cₛ : Scheme.{0} := Gₛ.curve.total
    let π' : C'ₛ ⟶ Spec (.of K) := Fₛ.curve.toBase
    let ρₛ : C'ₛ ⟶ Cₛ :=
      pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)
    (∃ (_hRed : AlgebraicGeometry.IsReduced C'ₛ),
      let g' := Limits.Sigma.desc (fun Z : irreducibleComponents C'ₛ =>
        C'ₛ.fromSpecResidueField Z.property.1.genericPoint)
      letI : QuasiCompact g' := generic_residue_field_coproduct_quasi_compact K C'ₛ π'
      letI : QuasiSeparated g' := generic_residue_field_coproduct_quasi_separated K C'ₛ π'
      letI : IsLocallyNoetherian (Spec (.of K)) := inferInstance
      letI : IsLocallyNoetherian C'ₛ := LocallyOfFiniteType.isLocallyNoetherian π'
      letI : CompactSpace C'ₛ := QuasiCompact.compactSpace_of_compactSpace π'
      letI : AlgebraicGeometry.IsNoetherian C'ₛ := {}
      let N' := Scheme.Hom.normalization g'
      let ν' : N' ⟶ C'ₛ := Scheme.Hom.fromNormalization g'
      letI : IsFinite ν' := normalization_finite_at_generic_residue_field_coproduct K C'ₛ π'
      letI : IsLocallyNoetherian N' := LocallyOfFiniteType.isLocallyNoetherian ν'
      letI : CompactSpace N' := QuasiCompact.compactSpace_of_compactSpace ν'
      letI : AlgebraicGeometry.IsNoetherian N' := {}
      let Q' := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K C'ₛ π'
      ∃ (_hFinQ : Finite Q')
        (e : ∀ q : Q', Fin 2 ≃
          «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g' q.1),
        letI : Fintype Q' := Fintype.ofFinite Q'
        letI : HasFiniteBiproducts C'ₛ.Modules := Abelian.hasFiniteBiproducts
        letI : HasBiproduct (fun q : Q' => C'ₛ.skyscraperResidueField q.1) :=
          HasBiproduct.of_hasProduct _
        let source : C'ₛ.Modules :=
          (Scheme.Modules.pushforward ν').obj (SheafOfModules.unit N'.ringCatSheaf)
        let u : SheafOfModules.unit C'ₛ.ringCatSheaf ⟶ source :=
          SheafOfModules.unitToPushforwardObjUnit ν'.toRingCatSheafHom
        let Qsh : C'ₛ.Modules := ⨁ fun q : Q' => C'ₛ.skyscraperResidueField q.1
        let δ : source ⟶ Qsh :=
          branchDifference ν' (fun q => q.1) (fun q j => (e q j).val) (fun q j => (e q j).property)
            (fun q j => by
              let b := e q j
              let hbranches := two_branches_and_residue_maps K C'ₛ π' q
              exact (Function.Bijective.of_comp_iff
                (((C'ₛ.residueFieldCongr b.property).inv ≫ ν'.residueFieldMap b.val).hom) hbranches.1).mp
                (hbranches.2.2 b).2.1)
        (∀ (U : Cₛ.Opens), IsAffineOpen U →
          let V : C'ₛ.Opens := ρₛ ⁻¹ᵁ U
          let pullU : Cₛ.presheaf.obj (op U) → source.val.obj (op V) :=
            fun f => (u.val.app (op V)) (ρₛ.app U f)
          Function.Injective pullU ∧
          Function.Surjective (δ.val.app (op V)) ∧
          (∀ g : source.val.obj (op V), (δ.val.app (op V)) g = 0 ↔ ∃ f, pullU f = g) ∧
          Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit V.toScheme.ringCatSheaf) 1)) ∧
        (∀ (Z : Set N'), Z ∈ irreducibleComponents N' →
          Subsingleton (Scheme.Modules.Cohomology
            (SheafOfModules.unit (N'.irreducibleComponentOpen Z).toScheme.ringCatSheaf) 1)))) :
    let Fₛ := ξ.obj.of.obj.pullback s
    let Gₛ := ζ.obj.of.obj.pullback s
    let C'ₛ : Scheme.{0} := Fₛ.curve.total
    let Cₛ : Scheme.{0} := Gₛ.curve.total
    let ρₛ : C'ₛ ⟶ Cₛ :=
      pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)
    IsIso (SheafOfModules.unitToPushforwardObjUnit ρₛ.toRingCatSheafHom) := by
  intro Fₛ Gₛ C'ₛ Cₛ ρₛ
  obtain ⟨hRed, hFinQ, e, hcharts, -⟩ := hchart
  refine ordinaryUnitIsIso_of_chartKernel ρₛ _ _ ?_ ?_
    (fun U hU => ⟨(hcharts U hU).1, (hcharts U hU).2.2.1⟩)
  · haveI := hRed
    exact fromNormalization_unit_app_injective K C'ₛ Fₛ.curve.toBase
  · intro V g
    exact unit_branchDifference_app_eq_zero _ _ _ _ _ V g

end HodgeAtoms
