module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map

public section
open TauCeti.AlgebraicGeometry.Spaces

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The coarse degree of a map is the degree of its induced extension of function fields. -/
@[blueprint "coarse_degree_function_field_finrank"]
theorem coarseDegree_functionField_finrank {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (d : ℕ) (hCoarse : HasCoarseDegree W V factor d)
    (ψ : substackFunctionField Y V →+* substackFunctionField X W)
    (hψ : SubstackFunctionFieldPullback Y X V W factor ψ) :
    (letI : Algebra (substackFunctionField Y V) (substackFunctionField X W) := ψ.toAlgebra
     Module.finrank (substackFunctionField Y V) (substackFunctionField X W)) = d := by
  let cW := selectedCoarseDenseAffineOpen X W
  let cV := selectedCoarseDenseAffineOpen Y V
  have hOriginal := hCoarse
  obtain ⟨A, B, g, hA, hB, hg, c, jA, jB, hcDense, hmod,
    hAAff, hANe, hBAff, hBNe, hjAOpen, hjADense, hjBOpen, hjBDense, hsq, hdeg⟩ := hCoarse
  obtain ⟨c', U, i, j, hmod', hsq', hi, hiDense, hU, hiDom, hjDom, hfield⟩ :=
    (substackFunctionFieldPullback_def Y X V W factor ψ).mp hψ
  have hmaps : c.left = c'.left := by
    rcases cW.2.2.2.2.2.2.2.1.1 cV.1.left (factor.left.vcomp cV.2.1.left) with ⟨c₀, _, huniq⟩
    exact (huniq c.left hmod).trans (huniq c'.left hmod').symm
  have schemePoint_surj : ∀ (T : Scheme.{u}) (p : Points (yoneda.obj T)),
      ∃ x : T, schemePoint T x = p := by
    intro T p
    refine Points.ind (fun fp => ?_) p
    obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let e : fp.S ≅ Spec (CommRingCat.of K) := e
    let s0 : fp.S := e.inv default
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  let VW : Scheme.{u} := cW.2.2.1
  let VV : Scheme.{u} := cV.2.2.1
  let bW : yoneda.obj VW ⟶ cW.1.left.obj := cW.2.2.2.1
  let bV : yoneda.obj VV ⟶ cV.1.left.obj := cV.2.2.2.1
  have hVW : AlgebraicGeometry.IsIntegral VW :=
    (selectedCoarseDenseAffineOpen_properties X W).2.2
  have hv := selectedCoarseDenseAffineOpen_properties Y V
  have hVV : AlgebraicGeometry.IsIntegral VV := hv.2.2
  have hT : ∃ (T : Scheme.{u}) (ℓ : T ⟶ U),
      IsAffine T ∧ Nonempty T ∧ IsOpenImmersion ℓ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty U)
    obtain ⟨_, ⟨O, hO, rfl⟩, hx, -⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨(O : Scheme.{u}), Scheme.Opens.ι O, hO, ⟨⟨x, hx⟩⟩, inferInstance⟩
  obtain ⟨T, ℓ, hTaff, hTne, hℓ⟩ := hT
  have ht : AlgebraicGeometry.IsIntegral T := isIntegral_of_isOpenImmersion ℓ
  have hdom : IsDominant ℓ := AlgebraicGeometry.isDominant_of_isOpenImmersion ℓ
  let u : T ⟶ VW := ℓ ≫ i
  let v : T ⟶ VV := ℓ ≫ j
  have hu : IsOpenImmersion u := by unfold u; infer_instance
  have huD : IsDominant u := by unfold u; infer_instance
  have hvD : IsDominant v := by unfold v; infer_instance
  let jT := yoneda.map u ≫ bW
  have hopen : (@IsOpenImmersion).presheaf jT := by
    have h : (@IsOpenImmersion).presheaf (yoneda.map u) :=
      MorphismProperty.relative_map_iff.mpr hu
    exact MorphismProperty.comp_mem _ _ _ h cW.2.2.2.2.2.2.2.2.2.1
  have hdense : DenseRange (Points.map jT) := by
    have hdW : DenseRange (Points.map bW) := cW.2.2.2.2.2.2.2.2.2.2
    have hdu : DenseRange u := u.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty u)
    rw [DenseRange, dense_iff_inter_open]
    intro O hO hne
    obtain ⟨p, hp⟩ := hdW.exists_mem_open hO hne
    obtain ⟨w, rfl⟩ := schemePoint_surj VW p
    have hcont : Continuous (fun y : VW => Points.map bW (schemePoint VW y)) :=
      continuous_iSup_rng (i := VW) (continuous_iSup_rng (i := bW) continuous_coinduced_rng)
    obtain ⟨x, hx⟩ := hdu.exists_mem_open (hO.preimage hcont) ⟨w, hp⟩
    refine ⟨Points.map jT (schemePoint T x), ?_, ⟨schemePoint T x, rfl⟩⟩
    unfold jT
    rw [pointsMap_comp, schemePoint_map]
    exact hx
  let : Algebra VV.functionField T.functionField := (Scheme.Hom.functionFieldMap v).hom.toAlgebra
  let : Algebra VV.functionField VW.functionField := ψ.toAlgebra
  have hNew : HasCoarseDegree W V factor (Module.finrank VV.functionField T.functionField) := by
    refine ⟨T, VV, v, ht, hVV, hvD, c', jT, bV, ?_, hmod', hTaff, hTne,
      hv.1, hv.2.1, hopen, hdense, cV.2.2.2.2.2.2.2.2.2.1, cV.2.2.2.2.2.2.2.2.2.2, ?_, rfl⟩
    · rw [← hmaps]
      exact hcDense
    · simpa only [jT, u, v, Functor.map_comp, Category.assoc] using
        (congrArg (fun z => yoneda.map ℓ ≫ z) hsq'.symm)
  let σ : VW.functionField ≃+* T.functionField :=
    (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap u)).commRingCatIsoToRingEquiv
  have hc : ∀ x : VV.functionField, σ (ψ x) =
      AlgebraicGeometry.Scheme.Hom.functionFieldMap v x := by
    intro x
    change AlgebraicGeometry.Scheme.Hom.functionFieldMap (ℓ ≫ i) (ψ x) =
      AlgebraicGeometry.Scheme.Hom.functionFieldMap (ℓ ≫ j) x
    rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp]
    exact congrArg (fun z => AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ z) (hfield x)
  let e : VW.functionField ≃ₗ[VV.functionField] T.functionField :=
    { toFun := σ
      invFun := σ.symm
      left_inv := σ.left_inv
      right_inv := σ.right_inv
      map_add' := σ.map_add
      map_smul' := fun r x => by
        change σ ((show VW.functionField from ψ r) * x) = AlgebraicGeometry.Scheme.Hom.functionFieldMap v r * σ x
        exact (map_mul σ _ _).trans (congrArg (fun z => z * σ x) (hc r)) }
  exact e.finrank_eq.trans (HasCoarseDegree.unique ⟨Iso.refl _⟩ hNew hOriginal)

end HodgeAtoms.Stack
