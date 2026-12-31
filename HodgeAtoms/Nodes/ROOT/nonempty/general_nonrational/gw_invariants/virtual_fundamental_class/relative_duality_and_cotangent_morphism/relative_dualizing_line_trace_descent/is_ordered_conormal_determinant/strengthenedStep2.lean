module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.Regular.RegularSequence
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.AffineChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_conormal_iso_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_conormal_ideal_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_conormal_basis
import HodgeAtoms.Nodes.def.koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import StacksFrontier.AlgebraicGeometry.Duality.FunnyMapDeterminantLine
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.AffineRegular
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import StacksFrontier.CategoryTheory.Sites.Modules.NaiveCotangentSections

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- If a regular immersion has conormal module locally free of rank `c` near `x`, then any
weakly regular sequence cutting out an affine chart through `x` has length `c`. -/
@[blueprint "HodgeAtoms.IsRegularClosedImmersion.length_eq_of_weaklyRegular_generators"]
theorem IsRegularClosedImmersion.length_eq_of_weaklyRegular_generators
    {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i] {c : ℕ}
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    {U : P.affineOpens} {n : ℕ} (f : Fin n → Γ(P, U.val))
    (x : C) (hxU : i x ∈ U.val)
    (hwr : RingTheory.Sequence.IsWeaklyRegular Γ(P, U.val) (List.ofFn f))
    (hker : RingHom.ker (i.app U.val).hom = Ideal.span (Set.range f)) :
    n = c := by
  classical
  have hQC : QuasiCompact i := inferInstance
  let A : CommRingCat.{u} := Γ(P, U.val)
  let J : Ideal A := Ideal.ofList (List.ofFn f)
  have hJ : J = i.ker.ideal U := by
    have hlist : Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) :=
      congrArg Ideal.span (Set.ext fun a => List.mem_ofFn)
    change Ideal.ofList (List.ofFn f) = i.ker.ideal U
    rw [Scheme.Hom.ker_apply i U, hker, hlist]
  let B : Type u := A ⧸ J
  let ext : Algebra.Extension.{u} A B :=
    { Ring := A
      commRing := inferInstance
      algebra₁ := inferInstance
      algebra₂ := inferInstance
      isScalarTower := inferInstance
      σ := fun b => (Ideal.Quotient.mk_surjective (I := J) b).choose
      algebraMap_σ := fun b => (Ideal.Quotient.mk_surjective (I := J) b).choose_spec }
  let q : Spec (CommRingCat.of B) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap ext.Ring B))
  let a : Spec A ⟶ P := U.property.fromSpec
  have : IsOpenImmersion a := by
    dsimp [a]
    exact AlgebraicGeometry.IsAffineOpen.isOpenImmersion_fromSpec U.property
  let eRing : (A ⧸ J) ≃+* (A ⧸ i.ker.ideal U) := Ideal.quotEquivOfEq hJ
  let eSpec : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of (A ⧸ i.ker.ideal U)) :=
    { hom := Spec.map (CommRingCat.ofHom eRing.symm.toRingHom)
      inv := Spec.map (CommRingCat.ofHom eRing.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp]
        have hcomp : (CommRingCat.ofHom eRing.toRingHom) ≫
            (CommRingCat.ofHom eRing.symm.toRingHom) = 𝟙 _ := by
          ext x
          exact eRing.symm_apply_apply x
        rw [hcomp, Spec.map_id]
      inv_hom_id := by
        rw [← Spec.map_comp]
        have hcomp : (CommRingCat.ofHom eRing.symm.toRingHom) ≫
            (CommRingCat.ofHom eRing.toRingHom) = 𝟙 _ := by
          ext x
          exact eRing.apply_symm_apply x
        rw [hcomp, Spec.map_id] }
  let k : Spec (CommRingCat.of B) ⟶ C := eSpec.hom ≫ i.affineChart U
  have : IsIso eSpec.hom := eSpec.isIso_hom
  have hkopen : IsOpenImmersion k := by
    dsimp [k]
    infer_instance
  have hkflat : Flat k := inferInstance
  let sq : IsPullback k q i a := by
    have hcomp : k ≫ i = q ≫ a := by
      have hchart : i.affineChart U ≫ i =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U))) ≫ a := by
        simpa [a] using Scheme.Hom.affineChart_comp i U
      have he : eSpec.hom ≫
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U))) = q := by
        have hmap : q = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
          dsimp only [q, ext]
        rw [hmap]
        dsimp only [eSpec, eRing]
        rw [← Spec.map_comp]
        congr 1
      calc
        k ≫ i = (eSpec.hom ≫ i.affineChart U) ≫ i := rfl
        _ = eSpec.hom ≫ (i.affineChart U ≫ i) := Category.assoc _ _ _
        _ = eSpec.hom ≫
              (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U))) ≫ a) := by
            rw [hchart]
        _ = (eSpec.hom ≫
              Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U)))) ≫ a :=
            (Category.assoc _ _ _).symm
        _ = q ≫ a := by rw [he]
    have hrange : i ⁻¹ᵁ a.opensRange = k.opensRange := by
      have ha : a.opensRange = U.val := by
        dsimp [a]
        exact IsAffineOpen.opensRange_fromSpec U.property
      have hk : k.opensRange = (i.affineChart U).opensRange := by
        dsimp only [k]
        exact Scheme.Hom.opensRange_comp_of_isIso eSpec.hom (i.affineChart U)
      rw [ha, hk, Scheme.Hom.opensRange_affineChart]
    exact (IsOpenImmersion.isPullback q k a i hcomp hrange).flip
  have hA_sq : IsPullback k (Spec.map (CommRingCat.ofHom (algebraMap ext.Ring B))) i a := sq
  have hmap_id : Spec.map (CommRingCat.ofHom (algebraMap A ext.Ring)) = 𝟙 (Spec A) := by
    have h1 : (algebraMap A ext.Ring : A →+* ext.Ring) = RingHom.id A := by
      ext x
      rfl
    rw [h1, CommRingCat.ofHom_id, Spec.map_id]
    rfl
  have hIsec := HodgeAtoms.affineChartCotangentConormalIdealSection
    (R := A) (B := B) (S := P) (W := C) (P := P) (i := i)
    (𝟙 P) a ext a k (by
      rw [hmap_id]
      exact (Category.comp_id a).trans (Category.id_comp a).symm) hA_sq
  obtain ⟨e₁, he₁⟩ := HodgeAtoms.affineChartCotangentConormalIsoExists
    (R := A) (B := B) (S := P) (W := C) (P := P) (i := i)
    (𝟙 P) a ext a k (by
      rw [hmap_id]
      exact (Category.comp_id a).trans (Category.id_comp a).symm) hA_sq hIsec
  have hCR : FlagModuli.HasConstantRank i.conormal.obj c :=
    HodgeAtoms.hasConstantRank_of_free_cover i.conormal.obj c rank
  obtain ⟨hflf, hconst⟩ := hCR
  let E0 : FiniteLocallyFreeSheaf C := ⟨i.conormal.obj, hflf⟩
  let E : FiniteLocallyFreeSheaf (Spec (CommRingCat.of B)) :=
    (FiniteLocallyFreeSheaf.pullback k).obj E0
  have hE_rank : ∀ y : Spec (CommRingCat.of B), E.rank y = c := by
    intro y
    have h1 : E.rank y = E0.rank (k y) :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply k E0 y
    rw [h1]
    exact (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff E0 c).mp hconst (k y)
  have hE_iso : E.obj ≅ tilde (ModuleCat.of (CommRingCat.of B) ext.Cotangent) :=
    eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj k E0) ≪≫ e₁
  let Et : FiniteLocallyFreeSheaf (Spec (CommRingCat.of B)) :=
    ⟨tilde (ModuleCat.of (CommRingCat.of B) ext.Cotangent),
      (Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of B))).prop_of_iso hE_iso E.property⟩
  have hrankAt : ∀ y : Spec (CommRingCat.of B),
      Module.rankAtStalk (R := B) ext.Cotangent y = c := by
    intro y
    have h1 : Et.rank y = E.rank y := by
      rw [FiniteLocallyFreeSheaf.rank_eq_of_iso (E := E) (F := Et) hE_iso]
    rw [hE_rank y] at h1
    have h2 : Et.rank y =
        Module.rankAtStalk (R := B)
          (AlgebraicGeometry.moduleSpecΓFunctor.obj
            (tilde (ModuleCat.of (CommRingCat.of B) ext.Cotangent))) y :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk Et y
    rw [h2] at h1
    have h3 := congrFun (Module.rankAtStalk_eq_of_equiv
      ((tilde.toTildeΓNatIso (R := CommRingCat.of B)).app
        (ModuleCat.of (CommRingCat.of B) ext.Cotangent)).toLinearEquiv) y
    exact h3.trans h1
  have hker_ext : ext.ker = J := by
    dsimp only [ext, Algebra.Extension.ker]
    rw [Ideal.Quotient.algebraMap_eq J, Ideal.mk_ker]
  let eCotA : ext.Cotangent ≃ₗ[A] J.Cotangent :=
    (Algebra.Extension.cotangentEquivCotangentKer (P := ext)).trans
      (Ideal.Cotangent.equivOfEq ext.ker J hker_ext)
  let eCot : ext.Cotangent ≃ₗ[B] J.Cotangent :=
    { toFun := eCotA.toFun
      invFun := eCotA.invFun
      left_inv := eCotA.left_inv
      right_inv := eCotA.right_inv
      map_add' := eCotA.map_add
      map_smul' := by
        intro b x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) b
        have hsmul_left : ((Ideal.Quotient.mk J r : B) • x) = r • x := by
          rw [Ideal.Quotient.algebraMap_eq J] at *
          rfl
        have hsmul_right :
            (Ideal.Quotient.mk J r : B) • eCotA x = r • eCotA x :=
          Stacks.Sites.Conormal.quotient_mk_smul_cotangent J r (eCotA x)
        calc
          eCotA ((Ideal.Quotient.mk J r : B) • x)
              = eCotA (r • x) := by rw [hsmul_left]
          _ = r • eCotA x := eCotA.map_smul r x
          _ = (Ideal.Quotient.mk J r : B) • eCotA x := hsmul_right.symm }
  obtain ⟨bJ, hbJ⟩ := HodgeAtoms.weaklyRegularConormalBasis f hwr
  let b : Module.Basis (Fin n) B ext.Cotangent := bJ.map eCot.symm
  have hmem : x ∈ Set.range (i.affineChart U) := by
    rw [Scheme.Hom.mem_range_affineChart_iff]
    exact hxU
  obtain ⟨z, hz⟩ := hmem
  let y : Spec (CommRingCat.of B) := eSpec.inv z
  have hrank_n : Module.rankAtStalk (R := B) ext.Cotangent y = n :=
    Stacks.DeRham.rankAtStalk_eq_of_basis b y
  exact hrank_n.symm.trans (hrankAt y)

end HodgeAtoms
