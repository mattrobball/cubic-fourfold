module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring.api
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
public import StacksFrontier.RingTheory.GeometricallyIntegral.GenericPointIrreducible
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
public import TauCeti.Geometry.Toric.Algebraic.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
public import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
public import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Normal
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Isomorphism
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.TorusAction
public import TauCeti.Geometry.Toric.Algebraic.Fan.TorusAction.Action
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import TauCeti.RingTheory.Spectrum.Prime.Topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.toric_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.source_chart_fields
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism.to_over_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.dense_torus_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.fan_scheme
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

/-!
# A toroidal chart on the source of a realization

For `f` realizing a subdivision Δ of the boundary complex of a nonsingular toroidal embedding
`U ⊆ W`, every closed point `x` of the source `W'` has a toroidal chart for `f⁻¹(U)`: the
second projection of the local pullback model of `f` over a realization chart at `f(x)`.
Hence `f⁻¹(U) ⊆ W'` is a toroidal embedding.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti.Toric

open scoped CategoryTheory.MonObj TensorProduct

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

section FanToricVariety

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable (Φ : TauCeti.Toric.Fan i) (hΦ : Nonempty Φ.cones) {idx : Type} [Finite idx]
variable (L : (N →+ ℤ) ≃+ (idx →₀ ℤ))

/-- The Hopf algebra structure on the dense torus coordinate ring of `Φ`, transported from the
group algebra of `idx →₀ ℤ` along `L`. -/
private noncomputable def fanHopfAux (L : (N →+ ℤ) ≃+ (idx →₀ ℤ)) :
    HopfAlgebra ℂ (affineCoordinateRing Φ.lattice (⊥ : PointedCone ℝ V)) := by
  let eB : affineCoordinateRing Φ.lattice (⊥ : PointedCone ℝ V) ≃ₐc[ℂ]
      MonoidAlgebra ℂ (Multiplicative (idx →₀ ℤ)) :=
    (MonoidAlgebra.domCongrBialgEquiv ℂ ℂ
      (denseTorusDualEquiv Φ.lattice).toMultiplicative).trans
      (MonoidAlgebra.domCongrBialgEquiv ℂ ℂ L.toMultiplicative)
  refine { (inferInstance : Bialgebra ℂ
      (affineCoordinateRing Φ.lattice (⊥ : PointedCone ℝ V))) with
    antipode := (eB.symm.toAlgEquiv.toAlgHom.toLinearMap).comp
      ((HopfAlgebra.antipode ℂ).comp eB.toAlgEquiv.toAlgHom.toLinearMap)
    mul_antipode_rTensor_comul := ?_
    mul_antipode_lTensor_comul := ?_ }
  · ext a b : 2
    simp [CoalgHomClass.map_comp_comul_apply]
    have hChar : (HopfAlgebra.antipode ℂ) (eB (MonoidAlgebra.single a 1)) *
        eB (MonoidAlgebra.single a 1) = MonoidAlgebra.single 1 1 := by
      have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℂ)
        (A := MonoidAlgebra ℂ (Multiplicative (idx →₀ ℤ))) (eB (MonoidAlgebra.single a 1))
      simpa [CoalgHomClass.map_comp_comul_apply] using h
    conv_lhs =>
      congr
      · skip
      · rw [← eB.symm_apply_apply (MonoidAlgebra.single a 1)]
    rw [← map_mul, hChar]
    simp [← MonoidAlgebra.one_def]
  · ext a b : 2
    simp [CoalgHomClass.map_comp_comul_apply]
    have hChar : eB (MonoidAlgebra.single a 1) *
        (HopfAlgebra.antipode ℂ) (eB (MonoidAlgebra.single a 1)) =
        MonoidAlgebra.single 1 1 := by
      have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := ℂ)
        (A := MonoidAlgebra ℂ (Multiplicative (idx →₀ ℤ))) (eB (MonoidAlgebra.single a 1))
      simpa [CoalgHomClass.map_comp_comul_apply] using h
    conv_lhs =>
      congr
      · rw [← eB.symm_apply_apply (MonoidAlgebra.single a 1)]
      · skip
    rw [← map_mul, hChar]
    simp [← MonoidAlgebra.one_def]

set_option backward.isDefEq.respectTransparency false in
/-- The identification of the split torus over `idx` with the dense torus group object of `Φ`. -/
private noncomputable def fanDenseTorusGrpIsoAux (L : (N →+ ℤ) ≃+ (idx →₀ ℤ)) :
    TauCeti.SplitTorus.groupScheme ℂ idx ≅
      (AlgebraicGeometry.hopfSpec (CommRingCat.of ℂ)).obj (Opposite.op
        (@CommHopfAlgCat.of ℂ _ (affineCoordinateRing Φ.lattice (⊥ : PointedCone ℝ V)) _ (fanHopfAux Φ L))) := by
  haveI : HopfAlgebra ℂ (affineCoordinateRing Φ.lattice (⊥ : PointedCone ℝ V)) :=
    fanHopfAux Φ L
  exact eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def ℂ
      (TauCeti.SplitTorus.characterGroup idx)) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of ℂ)).mapIso
      (@CommHopfAlgCat.isoMk ℂ _ (affineCoordinateRing Φ.lattice (⊥ : PointedCone ℝ V))
        (MonoidAlgebra ℂ (Multiplicative (idx →₀ ℤ))) _ _ (fanHopfAux Φ L)
        MonoidAlgebra.instHopfAlgebra
        ((MonoidAlgebra.domCongrBialgEquiv ℂ ℂ
          (denseTorusDualEquiv Φ.lattice).toMultiplicative).trans
          (MonoidAlgebra.domCongrBialgEquiv ℂ ℂ L.toMultiplicative))).op

/-- Reindexing the split torus from `Fin (Nat.card idx)` to `idx`. -/
private noncomputable def fanReindexGrpIsoAux :
    TauCeti.SplitTorus.groupScheme ℂ (Fin (Nat.card idx)) ≅
      TauCeti.SplitTorus.groupScheme ℂ idx := by
  classical
  letI : Fintype idx := Fintype.ofFinite idx
  let eFin : Fin (Nat.card idx) ≃ idx :=
    (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let f : (idx → ℤ) ≃ₗ[ℤ] (Fin (Nat.card idx) → ℤ) :=
    LinearEquiv.funCongrLeft ℤ ℤ eFin
  exact
    { hom := TauCeti.SplitTorus.ofLinearMap ℂ f.toLinearMap
      inv := TauCeti.SplitTorus.ofLinearMap ℂ f.symm.toLinearMap
      hom_inv_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
          TauCeti.SplitTorus.ofLinearMap_id]
      inv_hom_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
          TauCeti.SplitTorus.ofLinearMap_id] }

/-- The embedding of the split torus over `Fin (Nat.card idx)` into the dense torus of `Φ`,
as a morphism of group objects. -/
private noncomputable def fanDenseTorusIsoAux (L : (N →+ ℤ) ≃+ (idx →₀ ℤ)) :
    (TauCeti.SplitTorus.groupScheme ℂ (Fin (Nat.card idx))).X ≅
      (affineToricScheme Φ.lattice (⊥ : PointedCone ℝ V)).asOver 𝐒 :=
  (Grp.forget (Over 𝐒)).mapIso (fanReindexGrpIsoAux (idx := idx) ≪≫ fanDenseTorusGrpIsoAux Φ L)

private lemma isMonHom_fanDenseTorusIsoAux_hom :
    IsMonHom (fanDenseTorusIsoAux Φ L).hom :=
  show IsMonHom (fanReindexGrpIsoAux (idx := idx) ≪≫ fanDenseTorusGrpIsoAux Φ L).hom.hom.hom from
    inferInstance

/-- The toric variety over `Spec ℂ` associated to a fan, with torus index type `idx` identified
with the character lattice by `L`. -/
private noncomputable def fanToricVarietyAux : HodgeAtoms.ToricVariety := by
  classical
  have hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones := Φ.bot_mem hΦ.some.property
  let eC := fanDenseTorusIsoAux Φ L
  haveI : IsMonHom eC.hom := isMonHom_fanDenseTorusIsoAux_hom Φ L
  have hExt : (((affineToricScheme Φ.lattice (⊥ : PointedCone ℝ V)).asOver 𝐒) ◁
        (Scheme.Hom.asOver (Φ.affineToricChartι ⟨⊥, hbot⟩) 𝐒)) ≫
      Φ.algebraicRealizationActionOver =
    μ[(affineToricScheme Φ.lattice (⊥ : PointedCone ℝ V)).asOver 𝐒] ≫
      (Scheme.Hom.asOver (Φ.affineToricChartι ⟨⊥, hbot⟩) 𝐒) := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left,
      TauCeti.Toric.Fan.whiskerLeft_affineToricChartι_asOver_left,
      TauCeti.Toric.Fan.algebraicRealizationModObj_smul,
      TauCeti.Toric.Fan.algebraicRealizationActionOver_left]
    exact Φ.algebraicRealizationActionChartMap_comp_algebraicRealizationAction_bot hbot
  refine
    { rank := Nat.card idx
      X := Φ.algebraicRealization.asOver 𝐒
      integral := isIntegral_algebraicRealization Φ hΦ
      separated := isSeparated_algebraicRealizationStructureMap Φ
      locallyOfFiniteType := locallyOfFiniteType_algebraicRealizationStructureMap Φ
      quasiCompact := quasiCompact_algebraicRealizationStructureMap Φ
      normal_local_ring := fun x => (TauCeti.Toric.Fan.isNormalScheme_algebraicRealization Φ).isIntegrallyClosed_stalk x
      embedding := eC.hom ≫ Scheme.Hom.asOver (Φ.affineToricChartι ⟨⊥, hbot⟩) 𝐒
      embedding_isOpenImmersion := ?_
      embedding_dense := ?_
      action := Mod.scalarRestriction eC.hom (Φ.algebraicRealization.asOver 𝐒)
      action_extends_multiplication := ?_ }
  · haveI : IsIso eC.hom.left := ((Over.forget _).mapIso eC).isIso_hom
    haveI hchart : IsOpenImmersion (Φ.affineToricChartι ⟨⊥, hbot⟩) := inferInstance
    change IsOpenImmersion (eC.hom.left ≫ Φ.affineToricChartι ⟨⊥, hbot⟩)
    exact @IsOpenImmersion.comp _ _ _ eC.hom.left (Φ.affineToricChartι ⟨⊥, hbot⟩) inferInstance
      hchart
  · have hsurj : Function.Surjective eC.hom.left.base := by
      intro y
      refine ⟨eC.inv.left.base y, ?_⟩
      have h : eC.inv.left ≫ eC.hom.left = 𝟙 _ := by simp
      exact congrArg (fun k : Scheme.Hom _ _ => k.base y) h
    have h1 : DenseRange (Φ.affineToricChartι ⟨⊥, hbot⟩).base := by
      rw [← Φ.denseTorusι_eq_affineToricChartι hΦ hbot]
      exact denseRange_denseTorusι Φ hΦ
    change DenseRange ((Φ.affineToricChartι ⟨⊥, hbot⟩).base ∘ eC.hom.left.base)
    exact h1.comp hsurj.denseRange (Φ.affineToricChartι ⟨⊥, hbot⟩).base.hom.continuous
  · change (((TauCeti.SplitTorus.groupScheme ℂ (Fin (Nat.card idx))).X ◁
        (eC.hom ≫ Scheme.Hom.asOver (Φ.affineToricChartι ⟨⊥, hbot⟩) 𝐒)) ≫
        (eC.hom ▷ Φ.algebraicRealization.asOver 𝐒) ≫
          Φ.algebraicRealizationActionOver) =
      μ[(TauCeti.SplitTorus.groupScheme ℂ (Fin (Nat.card idx))).X] ≫
        eC.hom ≫ Scheme.Hom.asOver (Φ.affineToricChartι ⟨⊥, hbot⟩) 𝐒
    rw [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc, hExt,
      ← Category.assoc, ← tensorHom_def', IsMonHom.mul_hom_assoc]

end FanToricVariety

private lemma specMap_comp_eqToHom_eqToHom_comp {X Y : Scheme} {R S T : CommRingCat}
    (a : X = Spec R) (u : S ⟶ R) (p : Spec S = Y) (q : Y = Spec S) (v : T ⟶ S) (w : T ⟶ R)
    (h : v ≫ u = w) :
    (eqToHom a ≫ Spec.map u ≫ eqToHom p) ≫ eqToHom q ≫ Spec.map v = eqToHom a ≫ Spec.map w := by
  subst p h
  simp [Spec.map_comp]

private lemma exists_fanReindexGrpIsoAux_hom (idx : Type) [Finite idx] :
    ∃ σ : Fin (Nat.card idx) ≃ idx, (fanReindexGrpIsoAux (idx := idx)).hom =
      TauCeti.SplitTorus.ofLinearMap ℂ (LinearEquiv.funCongrLeft ℤ ℤ σ).toLinearMap :=
  ⟨_, rfl⟩

private lemma fanDenseTorusIsoAux_hom_left {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : TauCeti.Toric.Fan i) {idx : Type} [Finite idx]
    (L : (N →+ ℤ) ≃+ (idx →₀ ℤ)) (σ : Fin (Nat.card idx) ≃ idx)
    (hσ : (fanReindexGrpIsoAux (idx := idx)).hom =
      TauCeti.SplitTorus.ofLinearMap ℂ (LinearEquiv.funCongrLeft ℤ ℤ σ).toLinearMap) :
    (fanDenseTorusIsoAux Φ L).hom.left =
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin (Nat.card idx)))) ≫
        Spec.map (CommRingCat.ofHom (MonoidAlgebra.domCongr ℂ ℂ
          ((denseTorusDualEquiv Φ.lattice).trans
            (L.trans (Finsupp.domCongr σ.symm))).toMultiplicative).toRingHom) := by
  change (fanReindexGrpIsoAux (idx := idx)).hom.hom.hom.left ≫
    (fanDenseTorusGrpIsoAux Φ L).hom.hom.hom.left = _
  rw [hσ, TauCeti.SplitTorus.ofLinearMap_def, TauCeti.DiagonalizableGroup.groupSchemeMap_def]
  simp only [fanDenseTorusGrpIsoAux, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
    Grp.comp_hom_hom, Over.comp_left, TauCeti.DiagonalizableGroup.eqToHom_hom_hom_left,
    TauCeti.hopfSpec_map_hom_hom_left]
  erw [TauCeti.hopfSpec_map_hom_hom_left, TauCeti.hopfSpec_map_hom_hom_left]
  refine specMap_comp_eqToHom_eqToHom_comp _ _ _ _ _ _ ?_
  refine CommRingCat.hom_ext (MonoidAlgebra.ringHom_ext (fun r => ?_) (fun x => ?_))
  · change TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom (TauCeti.DiagonalizableGroup.coordinateMap ℂ
        (TauCeti.SplitTorus.characterGroupMapOfLinearMap
          (LinearEquiv.funCongrLeft ℤ ℤ σ).toLinearMap))
        (MonoidAlgebra.domCongr ℂ ℂ L.toMultiplicative (MonoidAlgebra.domCongr ℂ ℂ
          (denseTorusDualEquiv Φ.lattice).toMultiplicative (MonoidAlgebra.single 1 r))) =
      MonoidAlgebra.domCongr ℂ ℂ ((denseTorusDualEquiv Φ.lattice).trans
        (L.trans (Finsupp.domCongr σ.symm))).toMultiplicative (MonoidAlgebra.single 1 r)
    erw [MonoidAlgebra.domCongr_single, MonoidAlgebra.domCongr_single,
      TauCeti.DiagonalizableGroup.coordinateMap_single, MonoidAlgebra.domCongr_single]
    simp only [map_one]
  · obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
    change TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom (TauCeti.DiagonalizableGroup.coordinateMap ℂ
        (TauCeti.SplitTorus.characterGroupMapOfLinearMap
          (LinearEquiv.funCongrLeft ℤ ℤ σ).toLinearMap))
        (MonoidAlgebra.domCongr ℂ ℂ L.toMultiplicative (MonoidAlgebra.domCongr ℂ ℂ
          (denseTorusDualEquiv Φ.lattice).toMultiplicative
          (MonoidAlgebra.single (Multiplicative.ofAdd y) 1))) =
      MonoidAlgebra.domCongr ℂ ℂ ((denseTorusDualEquiv Φ.lattice).trans
        (L.trans (Finsupp.domCongr σ.symm))).toMultiplicative
        (MonoidAlgebra.single (Multiplicative.ofAdd y) 1)
    erw [MonoidAlgebra.domCongr_single, MonoidAlgebra.domCongr_single,
      TauCeti.DiagonalizableGroup.coordinateMap_single, MonoidAlgebra.domCongr_single]
    refine congrArg (fun g => MonoidAlgebra.single g (1 : ℂ)) ?_
    erw [TauCeti.SplitTorus.hom_hom_characterGroupMapOfLinearMap,
      TauCeti.SplitTorus.characterMapOfLinearMap_ofAdd]
    refine congrArg Multiplicative.ofAdd (Finsupp.ext fun j => ?_)
    rfl

/-- The toric variety of a fan with at least one cone, for a basis of the character lattice:
it is the toric scheme of the fan over `Spec ℂ`, and its torus embeds as the dense torus
through the chart of the zero cone. -/
theorem exists_toricVariety_fan {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Φ : TauCeti.Toric.Fan i) (hΦ : Nonempty Φ.cones) {m : ℕ}
    (L : (N →+ ℤ) ≃+ (Fin m →₀ ℤ)) (hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones) :
    ∃ X : HodgeAtoms.ToricVariety, ∃ hrank : X.rank = m,
      ∃ e : X.X ≅ Φ.algebraicRealization.asOver 𝐒,
        X.embedding.left ≫ e.hom.left =
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin X.rank))) ≫
            Spec.map (CommRingCat.ofHom (MonoidAlgebra.domCongr ℂ ℂ
              ((denseTorusDualEquiv Φ.lattice).trans
                (L.trans (Finsupp.domCongr (finCongr hrank.symm)))).toMultiplicative).toRingHom) ≫
            Φ.affineToricChartι ⟨⊥, hbot⟩ := by
  obtain ⟨σ, hσ⟩ := exists_fanReindexGrpIsoAux_hom (Fin m)
  have hm : Nat.card (Fin m) = m := Nat.card_fin m
  let L' := L.trans (Finsupp.domCongr ((finCongr hm.symm).trans σ))
  have hL : L'.trans (Finsupp.domCongr σ.symm) = L.trans (Finsupp.domCongr (finCongr hm.symm)) := by
    refine AddEquiv.ext fun x => ?_
    ext j
    simp [L']
  refine ⟨fanToricVarietyAux Φ hΦ L', hm, Iso.refl _, ?_⟩
  refine (Category.comp_id _).trans ?_
  change (fanDenseTorusIsoAux Φ L').hom.left ≫ Φ.affineToricChartι ⟨⊥, hbot⟩ = _
  rw [fanDenseTorusIsoAux_hom_left Φ L' σ hσ, hL]
  exact Category.assoc _ _ _

section PullbackChartData

/-- The double-dual equivalence for a finite index type. -/
private def dualEquivAux (idx : Type) [Finite idx] : ((idx → ℤ) →+ ℤ) ≃+ (idx →₀ ℤ) := by
  classical
  letI : Fintype idx := Fintype.ofFinite idx
  exact
  { toFun := fun φ => Finsupp.ofSupportFinite (fun i => φ (Pi.single i 1))
      (Set.finite_univ.subset (Set.subset_univ _))
    invFun := fun f =>
      { toFun := fun w => ∑ i, f i * w i
        map_zero' := by simp
        map_add' := by intro x y; simp [Finset.sum_add_distrib, mul_add] }
    left_inv := by
      intro φ
      apply AddMonoidHom.ext
      intro w
      show (∑ i, φ (Pi.single i (1 : ℤ) : idx → ℤ) * w i) = φ w
      have hw : w = ∑ i, Pi.single i (w i) := (Finset.univ_sum_single w).symm
      conv_rhs => rw [hw]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        have h1 : (Pi.single i (w i) : idx → ℤ) = w i • (Pi.single i (1 : ℤ) : idx → ℤ) := by
          ext j
          by_cases h : j = i <;> simp [Pi.single_apply, h]
        rw [h1, map_zsmul, smul_eq_mul, mul_comm]
    right_inv := by
      intro f
      ext i
      show (∑ j, f j * (Pi.single i (1 : ℤ) : idx → ℤ) j) = f i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_apply, hji]
      · simp
    map_add' := by
      intro φ ψ
      ext i
      rfl }

/-- The character equivalence for a product lattice, first step. -/
private def prodCharL1Aux (rays : Type) [Finite rays] (m : ℕ) :
    (((rays → ℤ) × (Fin m → ℤ)) →+ ℤ) ≃+ (((rays → ℤ) →+ ℤ) × ((Fin m → ℤ) →+ ℤ)) :=
  { toFun := fun φ => (φ.comp (AddMonoidHom.inl ..), φ.comp (AddMonoidHom.inr ..))
    invFun := fun p => p.1.comp (AddMonoidHom.fst ..) + p.2.comp (AddMonoidHom.snd ..)
    left_inv := by
      intro φ
      apply AddMonoidHom.ext
      rintro ⟨x, y⟩
      show φ (x, 0) + φ (0, y) = φ (x, y)
      rw [← map_add]
      congr 1
      ext <;> simp
    right_inv := by
      rintro ⟨φ, ψ⟩
      ext x <;> simp
    map_add' := by
      intro φ ψ
      ext <;> simp [AddMonoidHom.add_comp, Prod.ext_iff] }

/-- The character equivalence for a product lattice, third step. -/
private def prodCharL3Aux (rays : Type) [Finite rays] (m : ℕ) :
    ((rays →₀ ℤ) × (Fin m →₀ ℤ)) ≃+ (((rays ⊕ Fin m)) →₀ ℤ) :=
  { toEquiv := Finsupp.sumFinsuppEquivProdFinsupp.symm
    map_add' := by
      intro f g
      ext x
      cases x <;> simp [Finsupp.sumFinsuppEquivProdFinsupp] }

/-- The character equivalence for a product lattice, fourth step. -/
private noncomputable def prodCharL4Aux (rays : Type) [Fintype rays] (m : ℕ) :
    (((rays ⊕ Fin m)) →₀ ℤ) ≃+ ((ULift.{0} (Fin (Nat.card rays + m))) →₀ ℤ) :=
  (Finsupp.domLCongr (R := ℤ)
    (show (ULift.{0} (Fin (Nat.card rays + m))) ≃ (rays ⊕ Fin m) from
      (Equiv.ulift.trans finSumFinEquiv.symm).trans
        (Equiv.sumCongr
          (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card).symm).symm
          (Equiv.refl _))).symm).toAddEquiv

/-- The character equivalence for the product lattice of a fan and a torus factor. -/
private noncomputable def prodCharacterEquivAux (rays : Type) [Fintype rays] (m : ℕ) :
    (((rays → ℤ) × (Fin m → ℤ)) →+ ℤ) ≃+
      ((ULift.{0} (Fin (Nat.card rays + m))) →₀ ℤ) :=
  (prodCharL1Aux rays m).trans
    (((dualEquivAux rays).prodCongr (dualEquivAux (Fin m))).trans
      ((prodCharL3Aux rays m).trans (prodCharL4Aux rays m)))

/-- The zero-cone fan on `Fin m → ℤ`. -/
private def prodZeroFanAux (m : ℕ) :=
  TauCeti.Toric.Fan.ofCone (TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin m))
    (TauCeti.Toric.isToricCone_bot _)

/-- The product of a fan with the zero-cone fan on `Fin m → ℤ`. -/
private def prodFanAux {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Sf : TauCeti.Toric.Fan i) (m : ℕ) :=
  Sf.prod (prodZeroFanAux m)

end PullbackChartData

section DenseTorusChar

/-- The split torus scheme over `Spec ℂ` on `Fin m` is the toric scheme of the zero-cone fan
on `Fin m → ℤ`, over `Spec ℂ`. -/
private noncomputable def torusIsoZeroFanAux (m : ℕ) :
    (splitTorusOver 𝐒 (Fin m)).X.left ≅ (prodZeroFanAux m).algebraicRealization :=
  (Over.forget 𝐒).mapIso ((Grp.forget (Over 𝐒)).mapIso
      (splitTorusOverSpecIso ℂ (Fin m) ≪≫
        eqToIso (congrArg (fun n => TauCeti.SplitTorus.groupScheme ℂ (Fin n))
          (show m = Nat.card (Fin m) by rw [Nat.card_eq_fintype_card, Fintype.card_fin])))) ≪≫
    (Over.forget 𝐒).mapIso (fanDenseTorusIsoAux (prodZeroFanAux m) (dualEquivAux (Fin m))) ≪≫
    @asIso _ _ _ _ ((prodZeroFanAux m).affineToricChartι ⟨⊥,
      (TauCeti.Toric.Fan.mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl ⊥)⟩)
      (TauCeti.Toric.Fan.isIso_affineToricChartι_ofCone _ _)

set_option backward.isDefEq.respectTransparency false in
private lemma torusIsoZeroFanAux_hom_over (m : ℕ) :
    (torusIsoZeroFanAux m).hom ≫ (prodZeroFanAux m).algebraicRealizationStructureMap =
      (splitTorusOver 𝐒 (Fin m)).X.hom := by
  have hbot : (⊥ : PointedCone ℝ (Fin m → ℝ)) ∈ (prodZeroFanAux m).cones :=
    (TauCeti.Toric.Fan.mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl ⊥)
  have hchart : (prodZeroFanAux m).affineToricChartι ⟨⊥, hbot⟩ ≫
        (prodZeroFanAux m).algebraicRealizationStructureMap =
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (affineCoordinateRing (prodZeroFanAux m).lattice ⊥))) :=
    TauCeti.Toric.Fan.affineToricChartι_comp_algebraicRealizationStructureMap
      (Φ := prodZeroFanAux m) ⟨⊥, hbot⟩
  have hfan : (fanDenseTorusIsoAux (prodZeroFanAux m) (dualEquivAux (Fin m))).hom.left ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (affineCoordinateRing (prodZeroFanAux m).lattice ⊥))) =
      (TauCeti.SplitTorus.groupScheme ℂ (Fin (Nat.card (Fin m)))).X.hom :=
    (fanDenseTorusIsoAux (prodZeroFanAux m) (dualEquivAux (Fin m))).hom.w
  have hgrp := (splitTorusOverSpecIso ℂ (Fin m) ≪≫
    eqToIso (congrArg (fun n => TauCeti.SplitTorus.groupScheme ℂ (Fin n))
      (show m = Nat.card (Fin m) by rw [Nat.card_eq_fintype_card, Fintype.card_fin]))).hom.hom.hom.w
  have hhom : (torusIsoZeroFanAux m).hom =
      (splitTorusOverSpecIso ℂ (Fin m) ≪≫
        eqToIso (congrArg (fun n => TauCeti.SplitTorus.groupScheme ℂ (Fin n))
          (show m = Nat.card (Fin m) by
            rw [Nat.card_eq_fintype_card, Fintype.card_fin]))).hom.hom.hom.left ≫
      (fanDenseTorusIsoAux (prodZeroFanAux m) (dualEquivAux (Fin m))).hom.left ≫
      (prodZeroFanAux m).affineToricChartι ⟨⊥, hbot⟩ := rfl
  calc (torusIsoZeroFanAux m).hom ≫ (prodZeroFanAux m).algebraicRealizationStructureMap
      = ((splitTorusOverSpecIso ℂ (Fin m) ≪≫
          eqToIso (congrArg (fun n => TauCeti.SplitTorus.groupScheme ℂ (Fin n))
            (show m = Nat.card (Fin m) by
              rw [Nat.card_eq_fintype_card, Fintype.card_fin]))).hom.hom.hom.left ≫
        (fanDenseTorusIsoAux (prodZeroFanAux m) (dualEquivAux (Fin m))).hom.left ≫
        eqToHom (rfl : (((affineToricScheme (prodZeroFanAux m).lattice ⊥).asOver 𝐒).left =
          (prodZeroFanAux m).affineToricChart ⟨⊥, hbot⟩)) ≫
        (prodZeroFanAux m).affineToricChartι ⟨⊥, hbot⟩) ≫
        (prodZeroFanAux m).algebraicRealizationStructureMap := by
        congr 1
    _ = (splitTorusOverSpecIso ℂ (Fin m) ≪≫
          eqToIso (congrArg (fun n => TauCeti.SplitTorus.groupScheme ℂ (Fin n))
            (show m = Nat.card (Fin m) by
              rw [Nat.card_eq_fintype_card, Fintype.card_fin]))).hom.hom.hom.left ≫
        (fanDenseTorusIsoAux (prodZeroFanAux m) (dualEquivAux (Fin m))).hom.left ≫
        eqToHom (rfl : (((affineToricScheme (prodZeroFanAux m).lattice ⊥).asOver 𝐒).left =
          (prodZeroFanAux m).affineToricChart ⟨⊥, hbot⟩)) ≫
        (prodZeroFanAux m).affineToricChartι ⟨⊥, hbot⟩ ≫
        (prodZeroFanAux m).algebraicRealizationStructureMap := by
        rw [Category.assoc, Category.assoc, Category.assoc]
    _ = (splitTorusOverSpecIso ℂ (Fin m) ≪≫
          eqToIso (congrArg (fun n => TauCeti.SplitTorus.groupScheme ℂ (Fin n))
            (show m = Nat.card (Fin m) by
              rw [Nat.card_eq_fintype_card, Fintype.card_fin]))).hom.hom.hom.left ≫
        (fanDenseTorusIsoAux (prodZeroFanAux m) (dualEquivAux (Fin m))).hom.left ≫
        eqToHom (rfl : (((affineToricScheme (prodZeroFanAux m).lattice ⊥).asOver 𝐒).left =
          (prodZeroFanAux m).affineToricChart ⟨⊥, hbot⟩)) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (affineCoordinateRing (prodZeroFanAux m).lattice ⊥))) := by
        rw [hchart]
    _ = (splitTorusOverSpecIso ℂ (Fin m) ≪≫
          eqToIso (congrArg (fun n => TauCeti.SplitTorus.groupScheme ℂ (Fin n))
            (show m = Nat.card (Fin m) by
              rw [Nat.card_eq_fintype_card, Fintype.card_fin]))).hom.hom.hom.left ≫
        (fanDenseTorusIsoAux (prodZeroFanAux m) (dualEquivAux (Fin m))).hom.left ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (affineCoordinateRing (prodZeroFanAux m).lattice ⊥))) := by
        simp
    _ = (splitTorusOverSpecIso ℂ (Fin m) ≪≫
          eqToIso (congrArg (fun n => TauCeti.SplitTorus.groupScheme ℂ (Fin n))
            (show m = Nat.card (Fin m) by
              rw [Nat.card_eq_fintype_card, Fintype.card_fin]))).hom.hom.hom.left ≫
        (TauCeti.SplitTorus.groupScheme ℂ (Fin (Nat.card (Fin m)))).X.hom :=
        congrArg (fun φ =>
          (splitTorusOverSpecIso ℂ (Fin m) ≪≫
            eqToIso (congrArg (fun n => TauCeti.SplitTorus.groupScheme ℂ (Fin n))
              (show m = Nat.card (Fin m) by
                rw [Nat.card_eq_fintype_card, Fintype.card_fin]))).hom.hom.hom.left ≫ φ) hfan
    _ = (splitTorusOver 𝐒 (Fin m)).X.hom := hgrp

end DenseTorusChar

section ToricModel

/-- The subdivision morphism of the toric varieties of two fans is a toric morphism. -/
private lemma isToricMorphism_fanToricVarietyAux {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ Ψ : TauCeti.Toric.Fan i} (h : Φ.IsSubdivision Ψ)
    (hΦ : Nonempty Φ.cones) (hΨ : Nonempty Ψ.cones) {idx : Type} [Finite idx]
    (L : (N →+ ℤ) ≃+ (idx →₀ ℤ)) :
    @IsToricMorphism (fanToricVarietyAux Φ hΦ L) (fanToricVarietyAux Ψ hΨ L)
      (h.toFanHom.algebraicMap.asOver 𝐒) := by
  have hbΦ : (⊥ : PointedCone ℝ V) ∈ Φ.cones := Φ.bot_mem hΦ.some.property
  have hbΨ : (⊥ : PointedCone ℝ V) ∈ Ψ.cones := Ψ.bot_mem hΨ.some.property
  have h1 : Φ.affineToricChartι ⟨⊥, hbΦ⟩ ≫ h.toFanHom.algebraicMap =
      Ψ.affineToricChartι ⟨⊥, hbΨ⟩ := by
    have := denseTorusι_comp_toFanHom h hΦ hΨ
    rw [Φ.denseTorusι_eq_affineToricChartι hΦ hbΦ, Ψ.denseTorusι_eq_affineToricChartι hΨ hbΨ] at this
    exact this
  have h2 := isModHom_toFanHom Φ.lattice h
  refine ⟨𝟙 _, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    show ((fanDenseTorusIsoAux Φ L).hom.left ≫ Φ.affineToricChartι ⟨⊥, hbΦ⟩) ≫
      h.toFanHom.algebraicMap = 𝟙 _ ≫ (fanDenseTorusIsoAux Ψ L).hom.left ≫
        Ψ.affineToricChartι ⟨⊥, hbΨ⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg ((fanDenseTorusIsoAux Φ L).hom.left ≫ ·) h1).trans (Category.id_comp _).symm)
  · have h3 := h2.smul_hom
    show (𝟙 _ ⊗ₘ h.toFanHom.algebraicMap.asOver 𝐒) ≫ ((fanDenseTorusIsoAux Ψ L).hom ▷ _) ≫
      Ψ.algebraicRealizationActionOver = (((fanDenseTorusIsoAux Φ L).hom ▷ _) ≫
        Φ.algebraicRealizationActionOver) ≫ h.toFanHom.algebraicMap.asOver 𝐒
    refine Eq.trans ?_ ((congrArg (((fanDenseTorusIsoAux Φ L).hom ▷ _) ≫ ·) h3.symm).trans
      (Category.assoc _ _ _).symm)
    rw [id_tensorHom, whisker_exchange_assoc]
    rfl

/-- The toric scheme of the product fan is the product of the toric schemes over `Spec ℂ`. -/
private noncomputable def prodFanOverIsoAux {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Sf : TauCeti.Toric.Fan i) (m : ℕ) :
    (prodFanAux Sf m).algebraicRealization.asOver 𝐒 ≅
      Sf.algebraicRealization.asOver 𝐒 ⊗ (prodZeroFanAux m).algebraicRealization.asOver 𝐒 :=
  Over.isoMk (Sf.algebraicProdIso (prodZeroFanAux m)) (by
    show (Sf.algebraicProdIso (prodZeroFanAux m)).hom ≫ pullback.fst _ _ ≫
      Sf.algebraicRealizationStructureMap =
        (Sf.prod (prodZeroFanAux m)).algebraicRealizationStructureMap
    rw [TauCeti.Toric.Fan.algebraicProdIso_hom,
      TauCeti.Toric.Fan.algebraicProdComparison_fst_assoc,
      TauCeti.Toric.FanHom.algebraicMap_comp_algebraicRealizationStructureMap])

/-- The split torus is the toric scheme of the zero-cone fan, over `Spec ℂ`. -/
private noncomputable def zeroFanOverIsoAux (m : ℕ) :
    (prodZeroFanAux m).algebraicRealization.asOver 𝐒 ≅ (splitTorusOver 𝐒 (Fin m)).X :=
  (Over.isoMk (torusIsoZeroFanAux m) (torusIsoZeroFanAux_hom_over m)).symm

/-- The toric scheme of the product fan is the product with the split torus. -/
private noncomputable def prodFanIsoAux {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Sf : TauCeti.Toric.Fan i) (m : ℕ) :
    (prodFanAux Sf m).algebraicRealization.asOver 𝐒 ≅
      Sf.algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X :=
  prodFanOverIsoAux Sf m ≪≫ whiskerLeftIso _ (zeroFanOverIsoAux m)

private lemma prodFanIsoAux_fst {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Sf : TauCeti.Toric.Fan i) (m : ℕ) :
    (prodFanIsoAux Sf m).hom ≫ fst _ _ =
      (TauCeti.Toric.FanHom.fst Sf (prodZeroFanAux m)).algebraicMap.asOver 𝐒 := by
  have h1 : (prodFanIsoAux Sf m).hom ≫ fst _ _ = (prodFanOverIsoAux Sf m).hom ≫ fst _ _ := by
    rw [prodFanIsoAux, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_fst]
  rw [h1]
  apply Over.OverMorphism.ext
  exact (congrArg (· ≫ pullback.fst _ _) (Sf.algebraicProdIso_hom (prodZeroFanAux m))).trans
    (Sf.algebraicProdComparison_fst (prodZeroFanAux m))

private lemma prodFanIsoAux_snd {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Sf : TauCeti.Toric.Fan i) (m : ℕ) :
    (prodFanIsoAux Sf m).hom ≫ snd _ _ =
      (TauCeti.Toric.FanHom.snd Sf (prodZeroFanAux m)).algebraicMap.asOver 𝐒 ≫
        (zeroFanOverIsoAux m).hom := by
  have h1 : (prodFanIsoAux Sf m).hom ≫ snd _ _ =
      ((prodFanOverIsoAux Sf m).hom ≫ snd _ _) ≫ (zeroFanOverIsoAux m).hom := by
    rw [prodFanIsoAux, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_snd,
      Category.assoc]
  rw [h1]
  congr 1
  apply Over.OverMorphism.ext
  exact (congrArg (· ≫ pullback.snd _ _) (Sf.algebraicProdIso_hom (prodZeroFanAux m))).trans
    (Sf.algebraicProdComparison_snd (prodZeroFanAux m))

/-- The product identification is natural for subdivisions of the first fan. -/
private lemma prodFanIsoAux_naturality {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ Ψ : TauCeti.Toric.Fan i} (h : Φ.IsSubdivision Ψ) (m : ℕ) :
    ((h.prod (TauCeti.Toric.Fan.IsSubdivision.refl (prodZeroFanAux m))).toFanHom.algebraicMap.asOver
        𝐒) ≫ (prodFanIsoAux Ψ m).hom =
      (prodFanIsoAux Φ m).hom ≫ (h.toFanHom.algebraicMap.asOver 𝐒 ▷ _) := by
  have key := TauCeti.Toric.FanHom.algebraicMap_prodMap_comp_algebraicProdComparison h.toFanHom
    (TauCeti.Toric.Fan.IsSubdivision.refl (prodZeroFanAux m)).toFanHom
  rw [← TauCeti.Toric.Fan.IsSubdivision.toFanHom_prod] at key
  have k1 : (h.prod (TauCeti.Toric.Fan.IsSubdivision.refl
        (prodZeroFanAux m))).toFanHom.algebraicMap ≫
        (TauCeti.Toric.FanHom.fst Ψ (prodZeroFanAux m)).algebraicMap =
      (TauCeti.Toric.FanHom.fst Φ (prodZeroFanAux m)).algebraicMap ≫ h.toFanHom.algebraicMap := by
    have := congrArg (· ≫ pullback.fst _ _) key
    simpa only [Category.assoc, TauCeti.Toric.Fan.algebraicProdComparison_fst, pullback.map,
      pullback.lift_fst, TauCeti.Toric.Fan.algebraicProdComparison_fst_assoc] using this
  have k2 : (h.prod (TauCeti.Toric.Fan.IsSubdivision.refl
        (prodZeroFanAux m))).toFanHom.algebraicMap ≫
        (TauCeti.Toric.FanHom.snd Ψ (prodZeroFanAux m)).algebraicMap =
      (TauCeti.Toric.FanHom.snd Φ (prodZeroFanAux m)).algebraicMap := by
    have := congrArg (· ≫ pullback.snd _ _) key
    simpa only [Category.assoc, TauCeti.Toric.Fan.algebraicProdComparison_snd, pullback.map,
      pullback.lift_snd, TauCeti.Toric.Fan.algebraicProdComparison_snd_assoc,
      TauCeti.Toric.Fan.IsSubdivision.toFanHom_refl, TauCeti.Toric.FanHom.algebraicMap_id,
      Category.comp_id] using this
  apply CartesianMonoidalCategory.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prodFanIsoAux_fst Ψ m)).trans ?_)
    refine Eq.trans (show _ = (TauCeti.Toric.FanHom.fst Φ (prodZeroFanAux m)).algebraicMap.asOver 𝐒 ≫
      h.toFanHom.algebraicMap.asOver 𝐒 from Over.OverMorphism.ext k1) (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg ((prodFanIsoAux Φ m).hom ≫ ·) (whiskerRight_fst _ _)).symm
    exact (congrArg (· ≫ h.toFanHom.algebraicMap.asOver 𝐒) (prodFanIsoAux_fst Φ m)).symm.trans
      (Category.assoc _ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prodFanIsoAux_snd Ψ m)).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((prodFanIsoAux Φ m).hom ≫ ·) (whiskerRight_snd _ _)).symm
    refine Eq.trans ?_ (prodFanIsoAux_snd Φ m).symm
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (zeroFanOverIsoAux m).hom) (Over.OverMorphism.ext k2))

/-- An isomorphism of schemes is bijective on points. -/
private lemma bijective_of_isIso {X Y : Scheme} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective f.base := (asIso f).hom.homeomorph.bijective

/-- A point of the toric scheme of the product fan lies in the dense torus exactly when its first
component does. -/
private lemma mem_range_denseTorusι_prodFanAux {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Sf : TauCeti.Toric.Fan i) (m : ℕ) (hS : Nonempty Sf.cones)
    (hP : Nonempty (prodFanAux Sf m).cones) (y : (prodFanAux Sf m).algebraicRealization) :
    y ∈ Set.range ((prodFanAux Sf m).denseTorusι hP).base ↔
      (TauCeti.Toric.FanHom.fst Sf (prodZeroFanAux m)).algebraicMap.base y ∈
        Set.range (Sf.denseTorusι hS).base := by
  have h0 : Nonempty (prodZeroFanAux m).cones := ⟨⟨⊥,
    (TauCeti.Toric.Fan.mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl ⊥)⟩⟩
  have : IsIso ((prodZeroFanAux m).denseTorusι h0) :=
    TauCeti.Toric.Fan.isIso_denseTorusι_ofCone_bot _ _
  have hiso : IsIso (Sf.algebraicProdComparison (prodZeroFanAux m)) := by
    rw [← TauCeti.Toric.Fan.algebraicProdIso_hom]
    infer_instance
  have hdt := TauCeti.Toric.Fan.denseTorusι_prod_comp_algebraicProdComparison Sf
    (prodZeroFanAux m) hS h0
  have hfst : (pullback.fst Sf.algebraicRealizationStructureMap
      (prodZeroFanAux m).algebraicRealizationStructureMap).base
        ((Sf.algebraicProdComparison (prodZeroFanAux m)).base y) =
      (TauCeti.Toric.FanHom.fst Sf (prodZeroFanAux m)).algebraicMap.base y := by
    rw [← TauCeti.Toric.Fan.algebraicProdComparison_fst]
    rfl
  have h1 : y ∈ Set.range ((prodFanAux Sf m).denseTorusι hP).base ↔
      (Sf.algebraicProdComparison (prodZeroFanAux m)).base y ∈
        Set.range ((Sf.prod (prodZeroFanAux m)).denseTorusι hP ≫
          Sf.algebraicProdComparison (prodZeroFanAux m)).base := by
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, (bijective_of_isIso (Sf.algebraicProdComparison (prodZeroFanAux m))).1 ht⟩
  rw [h1, hdt]
  have h2 : ∀ {A B C : Scheme} (f : A ⟶ B) [IsIso f] (g : B ⟶ C),
      Set.range (f ≫ g).base = Set.range g.base := by
    intro A B C f _ g
    exact (bijective_of_isIso f).2.range_comp g.base
  rw [h2, Scheme.Pullback.range_map, ← hfst]
  exact ⟨fun h => h.1, fun h => ⟨h, (bijective_of_isIso _).2 _⟩⟩

/-- The torus embedding of the toric variety of a fan has the range of the dense torus. -/
private lemma range_embedding_fanToricVarietyAux {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : TauCeti.Toric.Fan i) (hΦ : Nonempty Φ.cones) {idx : Type}
    [Finite idx] (L : (N →+ ℤ) ≃+ (idx →₀ ℤ)) :
    Set.range (fanToricVarietyAux Φ hΦ L).embedding.left = Set.range (Φ.denseTorusι hΦ).base := by
  have hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones := Φ.bot_mem hΦ.some.property
  have : IsIso (fanDenseTorusIsoAux Φ L).hom.left :=
    ((Over.forget 𝐒).mapIso (fanDenseTorusIsoAux Φ L)).isIso_hom
  rw [Φ.denseTorusι_eq_affineToricChartι hΦ hbot]
  exact (bijective_of_isIso (fanDenseTorusIsoAux Φ L).hom.left).2.range_comp
    (Φ.affineToricChartι ⟨⊥, hbot⟩).base

/-- Let the fan `Φ` subdivide the fan `Ψ`. The two toric schemes are toric varieties over `Spec ℂ`
whose tori are the dense tori, and the subdivision morphism is a toric morphism between them. -/
theorem exists_toricVarieties_of_isSubdivision {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ Ψ : TauCeti.Toric.Fan i} (h : Φ.IsSubdivision Ψ)
    (hΦ : Nonempty Φ.cones) (hΨ : Nonempty Ψ.cones) {idx : Type} [Finite idx]
    (L : (N →+ ℤ) ≃+ (idx →₀ ℤ)) :
    ∃ (Y₁ Y₂ : ToricVarietyOver 𝐒) (θ₁ : Y₁.X ≅ Φ.algebraicRealization.asOver 𝐒)
      (θ₂ : Y₂.X ≅ Ψ.algebraicRealization.asOver 𝐒) (τ : Y₁.X ⟶ Y₂.X),
      (∀ y : Y₁.X.left, y ∈ Set.range Y₁.embedding.left ↔
        θ₁.hom.left y ∈ Set.range (Φ.denseTorusι hΦ)) ∧
      (∀ y : Y₂.X.left, y ∈ Set.range Y₂.embedding.left ↔
        θ₂.hom.left y ∈ Set.range (Ψ.denseTorusι hΨ)) ∧
      @IsToricMorphism Y₁.toComplex Y₂.toComplex τ ∧
      τ ≫ θ₂.hom = θ₁.hom ≫ h.toFanHom.algebraicMap.asOver 𝐒 := by
  have hrange : ∀ (Θ : TauCeti.Toric.Fan i) (hΘ : Nonempty Θ.cones) (y : Θ.algebraicRealization),
      y ∈ Set.range (fanToricVarietyAux Θ hΘ L).toToricVarietyOver.embedding.left ↔
        y ∈ Set.range (Θ.denseTorusι hΘ) := fun Θ hΘ y =>
    iff_of_eq (congrArg (y ∈ ·) ((range_embedding_toToricVarietyOver _).trans
      (range_embedding_fanToricVarietyAux Θ hΘ L)))
  exact ⟨(fanToricVarietyAux Φ hΦ L).toToricVarietyOver,
    (fanToricVarietyAux Ψ hΨ L).toToricVarietyOver, Iso.refl _, Iso.refl _,
    h.toFanHom.algebraicMap.asOver 𝐒, hrange Φ hΦ, hrange Ψ hΨ,
    (isToricMorphism_fanToricVarietyAux h hΦ hΨ L).toToricVarietyOver,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- The fan of a subdivision at a cell is nonempty. -/
private lemma nonempty_fan_cones {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell) :
    Nonempty (Δ.fan c).cones := by
  have h0 : (0 : K.rays c → ℝ) ∈ (Δ.fan c).support := by
    rw [Δ.support_eq]
    exact Submodule.zero_mem _
  obtain ⟨σ, hσ, -⟩ := (TauCeti.Toric.Fan.mem_support _).mp h0
  exact ⟨⟨σ, hσ⟩⟩

/-- Let the fan of `Δ₁` at `c` subdivide the fan of `Δ₂` at `c`. The products of the two toric
schemes with the split torus of rank `m` are toric varieties whose dense tori are the loci where
all affine coordinates are nonzero, and the subdivision morphism times the torus is a toric
morphism between them. -/
theorem exists_toricModel {K : ConeComplex.{0}} (Δ₁ Δ₂ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] (href : (Δ₁.fan c).IsSubdivision (Δ₂.fan c)) (m : ℕ) :
    ∃ (Y₁ Y₂ : ToricVarietyOver 𝐒)
      (θ₁ : Y₁.X ≅ (Δ₁.fan c).algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X)
      (θ₂ : Y₂.X ≅ (Δ₂.fan c).algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X)
      (τ : Y₁.X ⟶ Y₂.X),
      (∀ y : Y₁.X.left, y ∈ Set.range Y₁.embedding.left ↔
        ∀ r, (Δ₁.toricMap c).left ((θ₁.hom ≫ fst _ _).left y) ∉
          (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
      (∀ y : Y₂.X.left, y ∈ Set.range Y₂.embedding.left ↔
        ∀ r, (Δ₂.toricMap c).left ((θ₂.hom ≫ fst _ _).left y) ∉
          (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
      @IsToricMorphism Y₁.toComplex Y₂.toComplex τ ∧
      τ ≫ θ₂.hom = θ₁.hom ≫ (href.toFanHom.algebraicMap.asOver 𝐒 ▷ _) := by
  have hprod : ∀ Δ : K.Subdivision, Nonempty (prodFanAux (Δ.fan c) m).cones := fun Δ =>
    ⟨(Δ.fan c).prodCone (prodZeroFanAux m) (nonempty_fan_cones Δ c).some ⟨⊥,
      (TauCeti.Toric.Fan.mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl ⊥)⟩⟩
  let L := prodCharacterEquivAux (K.rays c) m
  have hrange : ∀ (Δ : K.Subdivision) (y : (prodFanAux (Δ.fan c) m).algebraicRealization),
      y ∈ Set.range (fanToricVarietyAux _ (hprod Δ) L).toToricVarietyOver.embedding.left ↔
        ∀ r, (Δ.toricMap c).left (((prodFanIsoAux (Δ.fan c) m).hom ≫ fst _ _).left y) ∉
          (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
    intro Δ y
    have e1 := (range_embedding_toToricVarietyOver _).trans
      (range_embedding_fanToricVarietyAux _ (hprod Δ) L)
    have e2 := congrArg (fun g => g.left) (prodFanIsoAux_fst (Δ.fan c) m)
    refine (iff_of_eq (congrArg (y ∈ ·) e1)).trans
      ((mem_range_denseTorusι_prodFanAux _ m (nonempty_fan_cones Δ c) (hprod Δ) y).trans
        ((toricMap_denseTorus_iff Δ c (nonempty_fan_cones Δ c) _).trans ?_))
    exact forall_congr' fun r => iff_of_eq (congrArg (fun g : (prodFanAux (Δ.fan c)
      m).algebraicRealization ⟶ (Δ.fan c).algebraicRealization => (Δ.toricMap c).left (g y) ∉
        (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) e2.symm)
  exact ⟨(fanToricVarietyAux _ (hprod Δ₁) L).toToricVarietyOver,
    (fanToricVarietyAux _ (hprod Δ₂) L).toToricVarietyOver, prodFanIsoAux _ m, prodFanIsoAux _ m,
    (href.prod (TauCeti.Toric.Fan.IsSubdivision.refl (prodZeroFanAux m))).toFanHom.algebraicMap.asOver
      𝐒, hrange Δ₁, hrange Δ₂,
    (isToricMorphism_fanToricVarietyAux _ (hprod Δ₁) (hprod Δ₂) L).toToricVarietyOver,
    prodFanIsoAux_naturality href m⟩

end ToricModel

/-- Every closed point of the source of a realization admits a toroidal chart for the pulled
back open. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart"]
theorem realizationUnique_sourceChart {W W' : Over 𝐒}
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [AlgebraicGeometry.IsIntegral W'.left] [IsSeparated W'.hom] [LocallyOfFiniteType W'.hom] [QuasiCompact W'.hom]
    {U : W.left.Opens}
    {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : W' ⟶ W}
    (hf : RealizesSubdivision W W' U hK Δ f)
    (x : W'.left) (hx : IsClosed ({x} : Set W'.left)) :
    Nonempty (ToroidalChartAtPoint W' (f.left ⁻¹ᵁ U) x) := by
  have := hf.isProper
  have := hK.finite_ray
  have hp : IsClosed ({f.left.base x} : Set W.left) := by
    simpa using (Scheme.Hom.isClosedMap f.left) _ hx
  obtain ⟨c, hc⟩ := toroidalBoundaryComplex.exists_mem_carrier (f.left.base x)
  let : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
  obtain ⟨ch, m, -, e, htorus, -, ⟨iso⟩⟩ := hf.exists_chart (f.left.base x) hp c hc
  obtain ⟨Y, -, θ, -, -, hY, -, -, -⟩ :=
    exists_toricModel Δ Δ c (TauCeti.Toric.Fan.IsSubdivision.refl _) m
  have := ch.chart.eta_etale
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  have he : Etale (ch.chart.eta ≫ e.hom.left) := inferInstance
  obtain ⟨h1, h2, h3⟩ := sourceChart_fields (U := U)
    (by rw [Category.assoc, Over.w e.hom, ch.chart.eta_over_base])
    (fun z => (ch.torus_preimage z).trans (htorus _))
    (isPullback_of_overMk_iso _ _ _ iso) θ hY
  exact ⟨⟨⟨f.left ⁻¹ᵁ ch.chart.V, ch.chart.p_mem_V, Y, _, h1, h2⟩, h3⟩⟩

end HodgeAtoms
end
