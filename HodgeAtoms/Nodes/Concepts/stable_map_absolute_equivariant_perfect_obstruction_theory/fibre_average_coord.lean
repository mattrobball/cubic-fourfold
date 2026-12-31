module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.splitTorusAverage_invariant
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data.characters.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.homology_coefficient
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derived_cofan
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cohomology_comparisons
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor flatCochainLocalization

/-- Small-Hom derived quasi-coherence is closed under binary biproducts. -/
theorem isDmSmallQcoh_biprod {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {K E : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (hK : IsDmSmallQcoh hX K) (hE : IsDmSmallQcoh hX E) :
    IsDmSmallQcoh hX (K ⊞ E) := by
  rw [isDmSmallQcoh_iff] at hK hE ⊢
  have hWS := HodgeAtoms.Stack.isWeakSerreClass_isQuasicoherent_smallRing hX
  have := hWS.toIsClosedUnderExtensions
  intro n
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules X) n
  let Z := K ⊞ E
  let S : ShortComplex (DifferentialStackModules X) :=
    ShortComplex.mk (H.map (biprod.inl : K ⟶ Z)) (H.map (biprod.snd : Z ⟶ E))
      (by rw [← H.map_comp, biprod.inl_snd, H.map_zero])
  let spl : S.Splitting :=
    { r := H.map (biprod.fst : Z ⟶ K)
      s := H.map (biprod.inr : E ⟶ Z)
      f_r := by
        dsimp only [S]
        rw [← H.map_comp, biprod.inl_fst, H.map_id]
      s_g := by
        dsimp only [S]
        rw [← H.map_comp, biprod.inr_snd, H.map_id]
      id := by
        dsimp only [S]
        rw [← H.map_comp, ← H.map_comp, ← H.map_add, biprod.total, H.map_id] }
  exact ObjectProperty.IsClosedUnderExtensions.prop_X₂_of_shortExact
    spl.shortExact (hK n) (hE n)

/-- For a coordinate split torus acting on a Deligne–Mumford stack coming from an fppf slice
stack, if a morphism `β : p^* K ⟶ p^* E` induces the same map on degree-`j` cohomology as
`p^* f`, then its weight-zero projection induces the same map on degree-`j` cohomology as `f`. -/
theorem splitTorusZeroRet_homology_eq {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {K E : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    (hK : IsDmSmallQcoh hX K) (hE : IsDmSmallQcoh hX E)
    (f : K ⟶ E) :
    let X := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let hU := groupSchemeActionProduct_isDeligneMumford T X hX
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X X.X :=
      groupSchemeActionProjectionPseudofunctor T.X X
    let P := dmStackDerivedPullback p hX hU
    let adj := (Sheaf.derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism p hX hU)).derivedAdj
    ∀ (β : P.obj K ⟶ P.obj E) (j : ℤ),
      (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct T.X X).X) j).map β =
        (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct T.X X).X) j).map (P.map f) →
      (DerivedCategory.homologyFunctor (DifferentialStackModules X.X) j).map
        (adj.homEquiv K (P.obj E) β ≫ splitTorusZeroRet r X hX E hE) =
      (DerivedCategory.homologyFunctor (DifferentialStackModules X.X) j).map f := by
  classical
  intro X T hU p P adj β j hβ
  let Z := K ⊞ E
  have hZ : IsDmSmallQcoh hX Z := isDmSmallQcoh_biprod hX hK hE
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules X.X) j
  let G := DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct T.X X).X) j
  let φp := inducedEtaleRingedToposMorphism p hX hU
  let R := unboundedTotalDirectImage φp
  let retK := splitTorusZeroRet r X hX K hK
  let retE := splitTorusZeroRet r X hX E hE
  let retZ := splitTorusZeroRet r X hX Z hZ
  let pFst : Z ⟶ K := biprod.fst
  let pInr : E ⟶ Z := biprod.inr
  let pInl : K ⟶ Z := biprod.inl
  let pSnd : Z ⟶ E := biprod.snd
  have hblock : ∀ (g : P.obj K ⟶ P.obj E),
      adj.homEquiv Z (P.obj Z) (P.map pFst ≫ g ≫ P.map pInr) ≫ retZ =
        pFst ≫ adj.homEquiv K (P.obj E) g ≫ retE ≫ pInr := by
    intro g
    have h1 : adj.homEquiv Z (P.obj Z) (P.map pFst ≫ g ≫ P.map pInr) =
        pFst ≫ adj.homEquiv K (P.obj E) g ≫ R.map (P.map pInr) := by
      have h1a : adj.homEquiv Z (P.obj E) (P.map pFst ≫ g) =
          pFst ≫ adj.homEquiv K (P.obj E) g :=
        adj.homEquiv_naturality_left pFst g
      have h1b : adj.homEquiv Z (P.obj Z) ((P.map pFst ≫ g) ≫ P.map pInr) =
          adj.homEquiv Z (P.obj E) (P.map pFst ≫ g) ≫ R.map (P.map pInr) :=
        adj.homEquiv_naturality_right (P.map pFst ≫ g) (P.map pInr)
      rw [← Category.assoc, h1b, h1a, Category.assoc]
    rw [h1, Category.assoc, Category.assoc]
    have hnat : R.map (P.map pInr) ≫ retZ = retE ≫ pInr :=
      splitTorusZeroRet_natural r X hX hE hZ pInr
    rw [hnat]
  have hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) (H.obj Z) :=
    (isDmSmallQcoh_iff hX Z).mp hZ j
  let c := projectionComparisonIso r Y hX j
  have hcoeff : ∀ (g : P.obj Z ⟶ P.obj Z),
      H.map (adj.homEquiv Z (P.obj Z) g ≫ retZ) =
        dmModuleWeightProjectorOfProjFormula r p hX hU (splitTorusProjectionFormula r X hX)
          (H.obj Z) hH (c.hom.app Z ≫ G.map g ≫ c.inv.app Z) 1 := by
    intro g
    exact (splitTorusStackProjectionFormula_matches r X hX).homology_coefficient
      (splitTorusStackProjectionFormula_eq r X hX) Z j 1 retZ
      (derivedMonomialCofan r Y hX Z hZ)
      (splitTorusZeroRet_monomial r X hX Z hZ) hH c g
  have hG : G.map (P.map pFst ≫ β ≫ P.map pInr) =
      G.map (P.map pFst ≫ P.map f ≫ P.map pInr) := by
    rw [G.map_comp, G.map_comp, G.map_comp, G.map_comp, hβ]
  have hZeq : H.map (adj.homEquiv Z (P.obj Z) (P.map pFst ≫ β ≫ P.map pInr) ≫ retZ) =
      H.map (adj.homEquiv Z (P.obj Z) (P.map pFst ≫ P.map f ≫ P.map pInr) ≫ retZ) := by
    rw [hcoeff, hcoeff, hG]
  rw [hblock β, hblock (P.map f)] at hZeq
  have hproj := congrArg (fun g => H.map pInl ≫ g ≫ H.map pSnd) hZeq
  have hsimp : ∀ (g : P.obj K ⟶ P.obj E),
      H.map pInl ≫ H.map (pFst ≫ adj.homEquiv K (P.obj E) g ≫ retE ≫ pInr) ≫
          H.map pSnd =
        H.map (adj.homEquiv K (P.obj E) g ≫ retE) := by
    intro g
    rw [← H.map_comp, ← H.map_comp]
    congr 1
    dsimp only [pInl, pFst, pInr, pSnd]
    simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_snd, Category.comp_id]
  rw [hsimp β, hsimp (P.map f)] at hproj
  have hunit : adj.homEquiv K (P.obj E) (P.map f) ≫ retE = f := by
    have h1 : adj.homEquiv K (P.obj E) (P.map f) = adj.unit.app K ≫ R.map (P.map f) :=
      adj.homEquiv_unit K (P.obj E) (P.map f)
    rw [h1, Category.assoc]
    have hnat : R.map (P.map f) ≫ retE = retK ≫ f :=
      splitTorusZeroRet_natural r X hX hK hE f
    rw [hnat, ← Category.assoc]
    have hu : adj.unit.app K ≫ retK = 𝟙 K := splitTorusZeroRet_unit r X hX K hK
    rw [hu, Category.id_comp]
  rw [hunit] at hproj
  exact hproj

/-- Coordinate split-torus case of `stableMapFibreAverage`: for a rank-`r` coordinate split torus
acting on a Deligne–Mumford stack arising from an fppf slice stack with standard group
multiplication, two maps into an equivariant span with equal composites that intertwine the
descent isomorphisms on cohomology can be averaged to equivariant replacements preserving their
common composite and all maps on cohomology. -/
theorem splitTorusFibreAverage_coord {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let X := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let U := groupSchemeActionProduct T.X X
    let Z := tripDom (G := T.X) X.toBase
    let t := trivialDmStackGroupAction T Y
    let p : StackInGroupoids.Hom U.X X.X := groupSchemeActionProjectionPseudofunctor T.X X
    ∀ (a : DmStackGroupAction (G := T.X) X.X X.toBase)
      (hX : IsDeligneMumford X.X) (hU : IsDeligneMumford U.X) (hZ : IsDeligneMumford Z),
      a.mulStack = t.mulStack →
      ∀ (K E L B : DerivedCategory.{u + 1} (DifferentialStackModules X.X))
        (dK : EquivariantActionGroupoidDescent S T.X hX a K hU inferInstance hZ inferInstance)
        (dE : EquivariantActionGroupoidDescent S T.X hX a E hU inferInstance hZ inferInstance)
        (dL : EquivariantActionGroupoidDescent S T.X hX a L hU inferInstance hZ inferInstance)
        (dB : EquivariantActionGroupoidDescent S T.X hX a B hU inferInstance hZ inferInstance)
        (i : K ⟶ E) (u : K ⟶ L) (φ : E ⟶ B) (r_mor : L ⟶ B),
        IsEquivariantDerivedHom hX a dE dB φ →
        IsEquivariantDerivedHom hX a dL dB r_mor →
        i ≫ φ = u ≫ r_mor →
        (∀ j : ℤ, (DerivedCategory.homologyFunctor _ j).map
          ((dmStackDerivedPullback p hX hU).map i ≫ dE.descentIso.hom) =
          (DerivedCategory.homologyFunctor _ j).map
            (dK.descentIso.hom ≫ (dmStackDerivedPullback a.smul hX hU).map i)) →
        (∀ j : ℤ, (DerivedCategory.homologyFunctor _ j).map
          ((dmStackDerivedPullback p hX hU).map u ≫ dL.descentIso.hom) =
          (DerivedCategory.homologyFunctor _ j).map
            (dK.descentIso.hom ≫ (dmStackDerivedPullback a.smul hX hU).map u)) →
        ∃ (i' : K ⟶ E) (u' : K ⟶ L), i' ≫ φ = u' ≫ r_mor ∧
          (∀ j, (DerivedCategory.homologyFunctor _ j).map i' =
            (DerivedCategory.homologyFunctor _ j).map i) ∧
          (∀ j, (DerivedCategory.homologyFunctor _ j).map u' =
            (DerivedCategory.homologyFunctor _ j).map u) ∧
          IsEquivariantDerivedHom hX a dK dE i' ∧ IsEquivariantDerivedHom hX a dK dL u' := by
  intro T X U Z t p a hX hU hZ hmul K E L B dK dE dL dB i u φ r_mor hφ hr hs hi hu
  let P := dmStackDerivedPullback p hX hU
  let A := dmStackDerivedPullback a.smul hX hU
  let adj := (Sheaf.derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism p hX hU)).derivedAdj
  let βi : P.obj K ⟶ P.obj E := dK.descentIso.hom ≫ A.map i ≫ dE.descentIso.inv
  let βu : P.obj K ⟶ P.obj L := dK.descentIso.hom ≫ A.map u ≫ dL.descentIso.inv
  let i' : K ⟶ E := adj.homEquiv K (P.obj E) βi ≫ splitTorusZeroRet r X hX E dE.quasicoherent
  let u' : K ⟶ L := adj.homEquiv K (P.obj L) βu ≫ splitTorusZeroRet r X hX L dL.quasicoherent
  have hcomp : i' ≫ φ = u' ≫ r_mor := by
    have hφ' : dE.descentIso.inv ≫ P.map φ = A.map φ ≫ dB.descentIso.inv := by
      have h := (isEquivariantDerivedHom_iff hX a dE dB φ).mp hφ
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact h
    have hr' : dL.descentIso.inv ≫ P.map r_mor = A.map r_mor ≫ dB.descentIso.inv := by
      have h := (isEquivariantDerivedHom_iff hX a dL dB r_mor).mp hr
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact h
    have hβ : βi ≫ P.map φ = βu ≫ P.map r_mor := by
      dsimp only [βi, βu]
      rw [Category.assoc, Category.assoc, hφ', Category.assoc, Category.assoc, hr',
        ← Category.assoc (A.map i), ← Category.assoc (A.map u),
        ← A.map_comp, ← A.map_comp, hs]
    dsimp only [i', u']
    rw [Category.assoc, Category.assoc,
      ← splitTorusZeroRet_natural r X hX dE.quasicoherent dB.quasicoherent φ,
      ← splitTorusZeroRet_natural r X hX dL.quasicoherent dB.quasicoherent r_mor,
      ← Category.assoc, ← Category.assoc,
      ← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_right, hβ]
  have hHi : ∀ j : ℤ,
      (DerivedCategory.homologyFunctor (DifferentialStackModules X.X) j).map i' =
        (DerivedCategory.homologyFunctor (DifferentialStackModules X.X) j).map i := by
    intro j
    apply splitTorusZeroRet_homology_eq r Y hX dK.quasicoherent dE.quasicoherent i βi j
    let G := DerivedCategory.homologyFunctor (DifferentialStackModules U.X) j
    have h1 : G.map βi = G.map (dK.descentIso.hom ≫ A.map i) ≫ G.map dE.descentIso.inv := by
      dsimp only [βi]
      rw [← Category.assoc, G.map_comp]
    rw [h1, ← hi j, ← G.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hHu : ∀ j : ℤ,
      (DerivedCategory.homologyFunctor (DifferentialStackModules X.X) j).map u' =
        (DerivedCategory.homologyFunctor (DifferentialStackModules X.X) j).map u := by
    intro j
    apply splitTorusZeroRet_homology_eq r Y hX dK.quasicoherent dL.quasicoherent u βu j
    let G := DerivedCategory.homologyFunctor (DifferentialStackModules U.X) j
    have h1 : G.map βu = G.map (dK.descentIso.hom ≫ A.map u) ≫ G.map dL.descentIso.inv := by
      dsimp only [βu]
      rw [← Category.assoc, G.map_comp]
    rw [h1, ← hu j, ← G.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨i', u', hcomp, hHi, hHu,
    splitTorusAverage_invariant r Y a hX hU hZ hmul K E dK dE i,
    splitTorusAverage_invariant r Y a hX hU hZ hmul K L dK dL u⟩

end HodgeAtoms
