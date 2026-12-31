module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.torusBorelPadVec.api
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.source_serre
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.source_fibres
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

variable {ι κ Y Z : Type} [Finite ι] [Finite κ]
  [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
  [TopologicalSpace Z] [MulAction (κ → ℂˣ) Z] [ContinuousSMul (κ → ℂˣ) Z]

/-- The inclusion of common covers, padding both vector families. -/
@[blueprint "torus_borel_roof_inclusion"]
def torusBorelRoofInclusion (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (Y : Type) [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] {n m : ℕ} (h : n ≤ m) :
    torusBorelRoof φ Y n ⟶ torusBorelRoof φ Y m :=
  letI := torusRoofAction (Y := Y) φ n
  letI := torusRoofAction (Y := Y) φ m
  TopCat.ofHom
    { toFun := Quotient.lift
        (fun p : TorusVectors ι n × (TorusVectors κ n × Y) =>
          TauCeti.BalancedProduct.mk (ι → ℂˣ) (torusBorelPadVec ι h p.1)
            (torusBorelPadVec κ h p.2.1, p.2.2)) (by
          rintro ⟨a, w, y⟩ ⟨b, w', y'⟩ ⟨t, ht⟩
          obtain rfl : t • b = a := congrArg Prod.fst ht
          obtain rfl : φ t • w' = w := congrArg (fun p => p.2.1) ht
          obtain rfl : t • y' = y := congrArg (fun p => p.2.2) ht
          change TauCeti.BalancedProduct.mk (ι → ℂˣ) (torusBorelPadVec ι h (t • b))
              (torusBorelPadVec κ h (φ t • w'), t • y') =
            TauCeti.BalancedProduct.mk (ι → ℂˣ) (torusBorelPadVec ι h b) (torusBorelPadVec κ h w', y')
          rw [torusBorelPadVec_smul, torusBorelPadVec_smul, TauCeti.BalancedProduct.mk_smul_left]
          congr 1
          change (φ t⁻¹ • φ t • torusBorelPadVec κ h w', t⁻¹ • t • y') = _
          rw [map_inv, inv_smul_smul, inv_smul_smul])
      continuous_toFun := Continuous.quotient_lift
        (continuous_quotient_mk'.comp ((((torusBorelPadVec ι h).continuous.comp continuous_fst).prodMk
          (((torusBorelPadVec κ h).continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)))) _ }

/-- The roof inclusion commutes with the source projection. -/
@[blueprint "torus_borel_roof_inclusion_source_sq"]
theorem torusBorelRoofInclusion_source_sq (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (Y : Type)
    [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] {n m : ℕ} (h : n ≤ m) :
    torusBorelRoofInclusion φ Y h ≫ torusBorelRoofSource φ Y m =
      torusBorelRoofSource φ Y n ≫ torusBorelInclusion ι Y h := by
  let := torusRoofAction (Y := Y) φ n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofSource φ Y m).hom ((torusBorelRoofInclusion φ Y h).hom p) =
      (torusBorelInclusion ι Y h).hom ((torusBorelRoofSource φ Y n).hom p)) (fun v w => ?_) p
  let := torusRoofAction (Y := Y) φ m
  change TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι m)
      (Prod.snd : TorusVectors κ m × Y → Y) (fun _ _ => rfl)
      (TauCeti.BalancedProduct.mk (ι → ℂˣ) (torusBorelPadVec ι h v) (torusBorelPadVec κ h w.1, w.2)) =
    (torusBorelInclusion ι Y h).hom (TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ)
      (E := TorusVectors ι n) (Prod.snd : TorusVectors κ n × Y → Y) (fun _ _ => rfl)
      (TauCeti.BalancedProduct.mk (ι → ℂˣ) v w))
  rw [TauCeti.BalancedProduct.mapRight_mk, TauCeti.BalancedProduct.mapRight_mk]
  rw [torusBorelPadVec_apply, torusBorelPadVec_apply]
  exact (torusBorelInclusion_mk h v w.2).symm

/-- The roof inclusion commutes with the target projection. -/
@[blueprint "torus_borel_roof_inclusion_target_sq"]
theorem torusBorelRoofInclusion_target_sq (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (Y : Type)
    [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) {n m : ℕ} (h : n ≤ m) :
    torusBorelRoofInclusion φ Y h ≫ torusBorelRoofTarget φ f hf m =
      torusBorelRoofTarget φ f hf n ≫ torusBorelInclusion κ Z h := by
  let := torusRoofAction (Y := Y) φ n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofTarget φ f hf m).hom ((torusBorelRoofInclusion φ Y h).hom p) =
      (torusBorelInclusion κ Z h).hom ((torusBorelRoofTarget φ f hf n).hom p)) (fun v w => ?_) p
  change TauCeti.BalancedProduct.mk (κ → ℂˣ) (torusBorelPadVec κ h w.1) (f w.2) =
    (torusBorelInclusion κ Z h).hom
      (TauCeti.BalancedProduct.mk (κ → ℂˣ) w.1 (f w.2))
  rw [torusBorelPadVec_apply, torusBorelInclusion_mk]

/-- The source projection of a common cover is `(2n+1)`-connected. -/
@[blueprint "torus_borel_roof_source_connected"]
theorem torusBorelRoofSource_isNConnected [Finite ι] [Finite κ] [ContinuousSMul (ι → ℂˣ) Y]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (n : ℕ) :
    (torusBorelRoofSource φ Y n).hom.IsNConnected (2 * n + 1) :=
  (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations
    (torusBorelRoofSource_mem_serreFibrations φ hφ n) (2 * n + 1)).2
    (torusBorelRoofSource_fiber_connected φ hφ n)

/-- Pullback along a `(2n+1)`-connected map is injective on classes supported in degrees
at most `2n`. -/
@[blueprint "torus_borel_conn_inj_stage"]
theorem ordinaryCohomologyPullback_inj_of_isNConnected {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (g : C(A, B)) (n : ℕ) (hg : g.IsNConnected (2 * n + 1))
    (b b' : OrdinaryCohomologyRing B ℂ) (hb : ∀ k, 2 * n < k → b k = 0)
    (hb' : ∀ k, 2 * n < k → b' k = 0)
    (h : ordinaryCohomologyPullback ℂ g b = ordinaryCohomologyPullback ℂ g b') : b = b' := by
  ext k
  by_cases hk : 2 * n < k
  · rw [hb k hk, hb' k hk]
  · have hm := hg.mono_singularCohomologyMap (R := ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (m := k) (by omega)
    have hinj := (ModuleCat.mono_iff_injective _).1 hm
    apply hinj
    have := congrArg (fun z => z k) h
    simp only at this
    erw [Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom g),
      Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom g)] at this
    exact this


/-- Ordinary cohomology pullbacks compose. -/
@[blueprint "ordinary_cohomology_pullback_comp_stage"]
theorem ordinaryCohomologyPullback_comp_stage {A B C : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (x : OrdinaryCohomologyRing C ℂ) :
    ordinaryCohomologyPullback ℂ (f ≫ g).hom x =
      ordinaryCohomologyPullback ℂ f.hom (ordinaryCohomologyPullback ℂ g.hom x) := by
  ext r
  rw [Stack.ordinaryCohomologyPullback_apply, Stack.ordinaryCohomologyPullback_apply,
    Stack.ordinaryCohomologyPullback_apply, TopCat.singularCohomologyMap_comp]
  rfl

/-- Pullback preserves a degree bound. -/
@[blueprint "ordinary_cohomology_pullback_bound"]
theorem ordinaryCohomologyPullback_bound_stage {A B : TopCat.{0}} (f : A ⟶ B)
    (x : OrdinaryCohomologyRing B ℂ) (N : ℕ) (hx : ∀ k, N < k → x k = 0) (k : ℕ) (hk : N < k) :
    (ordinaryCohomologyPullback ℂ f.hom x) k = 0 := by
  rw [Stack.ordinaryCohomologyPullback_apply, hx k hk, map_zero]


/-- The diagonal of a finite Borel model into its common cover for the identity. -/
@[blueprint "torus_borel_roof_diagonal"]
def torusBorelRoofDiagonal (Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] (n : ℕ) :
    torusBorelApproximation ι Y n ⟶ torusBorelRoof (MonoidHom.id (ι → ℂˣ)) Y n :=
  letI := torusRoofAction (Y := Y) (MonoidHom.id (ι → ℂˣ)) n
  TopCat.ofHom
    { toFun := Quotient.lift
        (fun p : TorusVectors ι n × Y =>
          TauCeti.BalancedProduct.mk (ι → ℂˣ) p.1 (p.1, p.2)) (by
          rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨t, ht⟩
          obtain rfl : t • b = a := congrArg Prod.fst ht
          obtain rfl : t • y' = y := congrArg Prod.snd ht
          change TauCeti.BalancedProduct.mk (ι → ℂˣ) (t • b) ((t • b), t • y') =
            TauCeti.BalancedProduct.mk (ι → ℂˣ) b (b, y')
          rw [TauCeti.BalancedProduct.mk_smul_left]
          congr 1
          change (t⁻¹ • (t • b), t⁻¹ • t • y') = _
          rw [inv_smul_smul, inv_smul_smul])
      continuous_toFun := Continuous.quotient_lift
        (continuous_quotient_mk'.comp (continuous_fst.prodMk
          (continuous_fst.prodMk continuous_snd))) _ }

/-- Swapping the two vector families of a common cover for the identity. -/
@[blueprint "torus_borel_roof_swap"]
def torusBorelRoofSwap (Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] (n : ℕ) :
    torusBorelRoof (MonoidHom.id (ι → ℂˣ)) Y n ⟶
      torusBorelRoof (MonoidHom.id (ι → ℂˣ)) Y n :=
  letI := torusRoofAction (Y := Y) (MonoidHom.id (ι → ℂˣ)) n
  TopCat.ofHom
    { toFun := Quotient.lift
        (fun p : TorusVectors ι n × (TorusVectors ι n × Y) =>
          TauCeti.BalancedProduct.mk (ι → ℂˣ) p.2.1 (p.1, p.2.2)) (by
          rintro ⟨a, w, y⟩ ⟨b, w', y'⟩ ⟨t, ht⟩
          obtain rfl : t • b = a := congrArg Prod.fst ht
          obtain rfl : t • w' = w := congrArg (fun p => p.2.1) ht
          obtain rfl : t • y' = y := congrArg (fun p => p.2.2) ht
          change TauCeti.BalancedProduct.mk (ι → ℂˣ) (t • w') ((t • b), t • y') =
            TauCeti.BalancedProduct.mk (ι → ℂˣ) w' (b, y')
          rw [TauCeti.BalancedProduct.mk_smul_left]
          congr 1
          change (t⁻¹ • (t • b), t⁻¹ • t • y') = _
          rw [inv_smul_smul, inv_smul_smul])
      continuous_toFun := Continuous.quotient_lift
        (continuous_quotient_mk'.comp (continuous_snd.fst.prodMk
          (continuous_fst.prodMk continuous_snd.snd))) _ }

/-- The diagonal followed by the source projection is the identity. -/
@[blueprint "torus_borel_roof_diagonal_source"]
theorem torusBorelRoofDiagonal_source (Y : Type) [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] (n : ℕ) :
    torusBorelRoofDiagonal (ι := ι) Y n ≫
        torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n = 𝟙 _ := by
  let := torusRoofAction (Y := Y) (MonoidHom.id (ι → ℂˣ)) n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n).hom
        ((torusBorelRoofDiagonal (ι := ι) Y n).hom p) = p) (fun v y => ?_) p
  change TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
      (Prod.snd : TorusVectors ι n × Y → Y) (fun _ _ => rfl)
      (TauCeti.BalancedProduct.mk (ι → ℂˣ) v (v, y)) =
    TauCeti.BalancedProduct.mk (ι → ℂˣ) v y
  rw [TauCeti.BalancedProduct.mapRight_mk]

/-- The diagonal followed by the target projection is the identity. -/
@[blueprint "torus_borel_roof_diagonal_target"]
theorem torusBorelRoofDiagonal_target (Y : Type) [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] (n : ℕ) :
    torusBorelRoofDiagonal (ι := ι) Y n ≫
        torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n =
      𝟙 _ := by
  let := torusRoofAction (Y := Y) (MonoidHom.id (ι → ℂˣ)) n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n).hom
        ((torusBorelRoofDiagonal (ι := ι) Y n).hom p) = p) (fun v y => ?_) p
  rfl

/-- Swapping twice is the identity. -/
@[blueprint "torus_borel_roof_swap_sq"]
theorem torusBorelRoofSwap_sq (Y : Type) [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] (n : ℕ) :
    torusBorelRoofSwap (ι := ι) Y n ≫ torusBorelRoofSwap (ι := ι) Y n = 𝟙 _ := by
  let := torusRoofAction (Y := Y) (MonoidHom.id (ι → ℂˣ)) n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofSwap (ι := ι) Y n).hom ((torusBorelRoofSwap (ι := ι) Y n).hom p) = p)
    (fun v w => ?_) p
  rfl

/-- The target projection for the identity is the source projection after swapping. -/
@[blueprint "torus_borel_roof_target_id_eq"]
theorem torusBorelRoofTarget_id_eq (Y : Type) [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] (n : ℕ) :
    torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n =
      torusBorelRoofSwap (ι := ι) Y n ≫
        torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n := by
  let := torusRoofAction (Y := Y) (MonoidHom.id (ι → ℂˣ)) n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n).hom p =
      (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n).hom
        ((torusBorelRoofSwap (ι := ι) Y n).hom p)) (fun v w => ?_) p
  change (TauCeti.BalancedProduct.mk (ι → ℂˣ) w.1 w.2) =
    TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
      (Prod.snd : TorusVectors ι n × Y → Y) (fun _ _ => rfl)
      (TauCeti.BalancedProduct.mk (ι → ℂˣ) w.1 (v, w.2))
  rw [TauCeti.BalancedProduct.mapRight_mk]

/-- The source and target projections for the identity induce equal pullbacks in degrees
at most `2n`. -/
@[blueprint "torus_borel_roof_id_pullback_eq_of_le"]
theorem torusBorelRoof_id_pullback_eq_of_le {n : ℕ}
    (x : OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ) {k : ℕ} (hk : k ≤ 2 * n) :
    (ordinaryCohomologyPullback ℂ
        (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n).hom x) k =
      (ordinaryCohomologyPullback ℂ
        (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n).hom
          x) k := by
  rw [Stack.ordinaryCohomologyPullback_apply, Stack.ordinaryCohomologyPullback_apply]
  have hSiso : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n) k) :=
    (torusBorelRoofSource_isNConnected (MonoidHom.id (ι → ℂˣ)) continuous_id n).isIso_singularCohomologyMap (R := ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (m := k) (by omega)
  haveI := hSiso
  have hswapiso : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSwap (ι := ι) Y n) k) := by
    have h : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSwap (ι := ι) Y n) k ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSwap (ι := ι) Y n) k = 𝟙 _ := by
      rw [← TopCat.singularCohomologyMap_comp, torusBorelRoofSwap_sq,
        TopCat.singularCohomologyMap_id]
    exact ⟨⟨_, h, h⟩⟩
  haveI := hswapiso
  have hTiso : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n) k) := by
    rw [torusBorelRoofTarget_id_eq, TopCat.singularCohomologyMap_comp]
    infer_instance
  haveI := hTiso
  have hDS : ∀ z, (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofDiagonal (ι := ι) Y n) k).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n) k).hom z) = z := by
    intro z
    have hcomp : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofDiagonal (ι := ι) Y n) k).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n) k).hom z) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofDiagonal (ι := ι) Y n ≫
          torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n) k).hom z := by
      rw [TopCat.singularCohomologyMap_comp]
      rfl
    rw [hcomp, torusBorelRoofDiagonal_source, TopCat.singularCohomologyMap_id]
    rfl
  have hDT : ∀ z, (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofDiagonal (ι := ι) Y n) k).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n)
        k).hom z) = z := by
    intro z
    have hcomp : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofDiagonal (ι := ι) Y n) k).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n)
          k).hom z) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofDiagonal (ι := ι) Y n ≫
          torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n)
          k).hom z := by
      rw [TopCat.singularCohomologyMap_comp]
      rfl
    rw [hcomp, torusBorelRoofDiagonal_target, TopCat.singularCohomologyMap_id]
    rfl
  have hsurjS : Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n) k).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hinjD : Function.Injective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofDiagonal (ι := ι) Y n) k).hom := by
    intro u v huv
    obtain ⟨a, rfl⟩ := hsurjS u
    obtain ⟨b, rfl⟩ := hsurjS v
    have hab : a = b := by rw [← hDS a, ← hDS b, huv]
    rw [hab]
  apply hinjD
  rw [hDS, hDT]

/-- The source and target projections for the identity induce equal pullbacks on classes
coming from torus-equivariant Borel cohomology. -/
@[blueprint "torus_borel_roof_id_pullback_eq"]
theorem torusBorelRoof_id_pullback_eq (x : torusBorelCohomology ι Y) (n : ℕ) :
    ordinaryCohomologyPullback ℂ
        (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n).hom (x.val n) =
      ordinaryCohomologyPullback ℂ
        (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n).hom
          (x.val n) := by
  obtain ⟨hxcompat, N, hN⟩ := (mem_torusBorelCohomology_iff _).1 x.2
  ext k
  by_cases hk : k ≤ 2 * n
  · exact torusBorelRoof_id_pullback_eq_of_le (x.val n) hk
  · obtain ⟨m, hm1, hm2⟩ : ∃ m, n ≤ m ∧ k ≤ 2 * m :=
      ⟨max n k, le_max_left _ _, by have h1 : k ≤ max n k := le_max_right _ _; omega⟩
    have hkm := torusBorelRoof_id_pullback_eq_of_le (x.val m) hm2
    have e1 : ordinaryCohomologyPullback ℂ
          (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n).hom (x.val n) =
        ordinaryCohomologyPullback ℂ (torusBorelRoofInclusion (MonoidHom.id (ι → ℂˣ)) Y hm1).hom
          (ordinaryCohomologyPullback ℂ
            (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y m).hom (x.val m)) := by
      rw [← hxcompat n m hm1, ← ordinaryCohomologyPullback_comp_stage,
        ← torusBorelRoofInclusion_source_sq, ordinaryCohomologyPullback_comp_stage]
    have e2 : ordinaryCohomologyPullback ℂ
          (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n).hom
            (x.val n) =
        ordinaryCohomologyPullback ℂ (torusBorelRoofInclusion (MonoidHom.id (ι → ℂˣ)) Y hm1).hom
          (ordinaryCohomologyPullback ℂ
            (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) m).hom
              (x.val m)) := by
      rw [← hxcompat n m hm1, ← ordinaryCohomologyPullback_comp_stage,
        ← torusBorelRoofInclusion_target_sq (MonoidHom.id (ι → ℂˣ)) Y (ContinuousMap.id Y)
          (fun _ _ => rfl) hm1, ordinaryCohomologyPullback_comp_stage]
    calc (ordinaryCohomologyPullback ℂ
            (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n).hom (x.val n)) k
        = (ordinaryCohomologyPullback ℂ (torusBorelRoofInclusion (MonoidHom.id (ι → ℂˣ)) Y hm1).hom
            (ordinaryCohomologyPullback ℂ
              (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y m).hom (x.val m))) k :=
          congrArg (fun z => z k) e1
      _ = (ordinaryCohomologyPullback ℂ (torusBorelRoofInclusion (MonoidHom.id (ι → ℂˣ)) Y hm1).hom
            (ordinaryCohomologyPullback ℂ
              (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) m).hom
                (x.val m))) k := by
          have hkm2 : (TopCat.singularCohomologyMap
                (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y m) k).hom ((x.val m) k) =
              (TopCat.singularCohomologyMap
                (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) m)
                k).hom ((x.val m) k) := by
            simpa only [Stack.ordinaryCohomologyPullback_apply] using hkm
          simp only [Stack.ordinaryCohomologyPullback_apply]
          rw [hkm2]
      _ = (ordinaryCohomologyPullback ℂ
            (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n).hom
              (x.val n)) k := congrArg (fun z => z k) e2.symm

/-- The defining roof characterization of the torus Borel pullback. -/
@[blueprint "HodgeAtoms.torusBorelPullback_spec"]
theorem torusBorelPullback_spec (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ)
    (f : C(Y, Z)) (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y)
    (x : torusBorelCohomology κ Z) (n : ℕ) :
    ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom
        ((torusBorelPullback φ hφ f hf x).val n) =
      ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ f hf n).hom (x.val n) :=
  (torusBorelPullback_existsUnique φ hφ f hf).choose_spec.1 x n

/-- An algebra homomorphism with the roof characterization equals the pullback. -/
@[blueprint "HodgeAtoms.torusBorelPullback_eq_of_spec"]
theorem torusBorelPullback_eq_of_spec (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ)
    (f : C(Y, Z)) (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y)
    (F : torusBorelCohomology κ Z →ₐ[ℂ] torusBorelCohomology ι Y)
    (hF : ∀ (x : torusBorelCohomology κ Z) (n : ℕ),
      ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom ((F x).val n) =
        ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ f hf n).hom (x.val n)) :
    F = torusBorelPullback φ hφ f hf :=
  (torusBorelPullback_existsUnique φ hφ f hf).choose_spec.2 F hF

variable {μ : Type} [Finite μ] [TopologicalSpace W] [MulAction (μ → ℂˣ) W]
  [ContinuousSMul (μ → ℂˣ) W]

/-- Forgetting the middle vector family of an iterated common cover. -/
@[blueprint "torus_borel_roof_comp_left"]
def torusBorelRoofCompLeft (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ)) (n : ℕ) :
    letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
    torusBorelRoof φ₁ (TorusVectors μ n × Y) n ⟶ torusBorelRoof (φ₂.comp φ₁) Y n :=
  letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
  letI := torusRoofAction (Y := (TorusVectors μ n × Y)) φ₁ n
  TopCat.ofHom ⟨TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
      (Prod.snd : TorusVectors κ n × (TorusVectors μ n × Y) → TorusVectors μ n × Y)
      (fun _ _ => rfl),
    TauCeti.BalancedProduct.continuous_mapRight _ (fun _ _ => rfl) continuous_snd⟩

/-- Forgetting the last vector family of an iterated common cover. -/
@[blueprint "torus_borel_roof_comp_mid"]
def torusBorelRoofCompMid (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ)) (n : ℕ) :
    letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
    torusBorelRoof φ₁ (TorusVectors μ n × Y) n ⟶ torusBorelRoof φ₁ Y n :=
  letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
  letI := torusRoofAction (Y := (TorusVectors μ n × Y)) φ₁ n
  letI := torusRoofAction (Y := Y) φ₁ n
  TopCat.ofHom ⟨TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
      (fun p : TorusVectors κ n × (TorusVectors μ n × Y) => (p.1, p.2.2)) (fun _ _ => rfl),
    TauCeti.BalancedProduct.continuous_mapRight _ (fun _ _ => rfl)
      (continuous_fst.prodMk continuous_snd.snd)⟩

/-- The map of iterated common covers induced by the first map of spaces. -/
@[blueprint "torus_borel_roof_comp_right"]
def torusBorelRoofCompRight (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ))
    (f₁ : C(Y, Z)) (hf₁ : ∀ (t : ι → ℂˣ) (y : Y), f₁ (t • y) = φ₁ t • f₁ y) (n : ℕ) :
    letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
    torusBorelRoof φ₁ (TorusVectors μ n × Y) n ⟶ torusBorelRoof φ₂ Z n :=
  letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
  letI := torusRoofAction (Y := Z) φ₂ n
  TopCat.ofHom
    { toFun := Quotient.lift
        (fun p : TorusVectors ι n × (TorusVectors κ n × (TorusVectors μ n × Y)) =>
          TauCeti.BalancedProduct.mk (κ → ℂˣ) p.2.1 (p.2.2.1, f₁ p.2.2.2)) (by
          rintro ⟨v, u, w, y⟩ ⟨v', u', w', y'⟩ ⟨t, ht⟩
          obtain rfl : t • v' = v := congrArg Prod.fst ht
          obtain rfl : φ₁ t • u' = u := congrArg (fun p => p.2.1) ht
          obtain rfl : (φ₂.comp φ₁) t • w' = w := congrArg (fun p => p.2.2.1) ht
          obtain rfl : t • y' = y := congrArg (fun p => p.2.2.2) ht
          change TauCeti.BalancedProduct.mk (κ → ℂˣ) (φ₁ t • u')
              (((φ₂.comp φ₁) t • w'), f₁ (t • y')) =
            TauCeti.BalancedProduct.mk (κ → ℂˣ) u' (w', f₁ y')
          simp only [hf₁, TauCeti.BalancedProduct.mk_smul_left, Prod.smul_mk,
            MulAction.compHom_smul_def, MonoidHom.comp_apply, map_inv, inv_smul_smul])
      continuous_toFun := Continuous.quotient_lift
        (continuous_quotient_mk'.comp (continuous_snd.fst.prodMk
          ((continuous_fst.comp continuous_snd.snd).prodMk
            (f₁.continuous.comp continuous_snd.snd.snd)))) _ }


/-- The common-cover map induced by a continuous equivariant map on the label space, sending
`[e, p]` to `[e, f p]` and keeping the first vector family fixed. -/
@[blueprint "torus_borel_roof_map_right"]
def torusBorelRoofMapRight (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (n : ℕ) {Y Z : Type}
    [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] [TopologicalSpace Z] [MulAction (ι → ℂˣ) Z]
    (f : TorusVectors κ n × Y → TorusVectors κ n × Z)
    (hf : ∀ (t : ι → ℂˣ) (p : TorusVectors κ n × Y),
      letI := torusRoofAction (Y := Y) φ n
      letI := torusRoofAction (Y := Z) φ n
      f (t • p) = t • f p)
    (hfcont : Continuous f) :
    torusBorelRoof φ Y n ⟶ torusBorelRoof φ Z n :=
  letI := torusRoofAction (Y := Y) φ n
  letI := torusRoofAction (Y := Z) φ n
  TopCat.ofHom ⟨TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n) f hf,
    TauCeti.BalancedProduct.continuous_mapRight _ hf hfcont⟩

/-- The carrier of a common cover is the balanced product of the two vector families and
the base space. -/
@[blueprint "torus_borel_roof_carrier_eq"]
theorem torusBorelRoof_carrier_eq {Y : Type} [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (n : ℕ) :
    ↥(torusBorelRoof φ Y n) =
      letI := torusRoofAction (Y := Y) φ n
      TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) (TorusVectors κ n × Y) := by
  simp only [torusBorelRoof]

/-- Every point of a common cover is represented by a pair of vector families and a point. -/
@[blueprint "torus_borel_roof_exists_rep"]
theorem torusBorelRoof_exists_rep {Y : Type} [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (n : ℕ) (p : ↥(torusBorelRoof φ Y n)) :
    letI := torusRoofAction (Y := Y) φ n
    ∃ (e : TorusVectors ι n) (q : TorusVectors κ n × Y),
      p = cast (torusBorelRoof_carrier_eq φ n).symm (TauCeti.BalancedProduct.mk (ι → ℂˣ) e q) := by
  letI := torusRoofAction (Y := Y) φ n
  obtain ⟨⟨e, q⟩, rfl⟩ := Quotient.exists_rep
    (s := MulAction.orbitRel (ι → ℂˣ) (TorusVectors ι n × (TorusVectors κ n × Y))) p
  exact ⟨e, q, rfl⟩

/-- The map of common covers induced by an equivariant label map at a represented point. -/
@[blueprint "torus_borel_roof_map_right_cast_mk"]
theorem torusBorelRoofMapRight_cast_mk (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (n : ℕ) {Y Z : Type}
    [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] [TopologicalSpace Z] [MulAction (ι → ℂˣ) Z]
    (f : TorusVectors κ n × Y → TorusVectors κ n × Z)
    (hf : ∀ (t : ι → ℂˣ) (p : TorusVectors κ n × Y),
      letI := torusRoofAction (Y := Y) φ n
      letI := torusRoofAction (Y := Z) φ n
      f (t • p) = t • f p)
    (hfcont : Continuous f) (e : TorusVectors ι n) (p : TorusVectors κ n × Y) :
    letI := torusRoofAction (Y := Y) φ n
    letI := torusRoofAction (Y := Z) φ n
    (torusBorelRoofMapRight φ n f hf hfcont).hom
        (cast (torusBorelRoof_carrier_eq φ n).symm (TauCeti.BalancedProduct.mk (ι → ℂˣ) e p)) =
      cast (torusBorelRoof_carrier_eq φ n).symm (TauCeti.BalancedProduct.mk (ι → ℂˣ) e (f p)) := by
  letI := torusRoofAction (Y := Y) φ n
  letI := torusRoofAction (Y := Z) φ n
  erw [TopCat.hom_ofHom, ContinuousMap.coe_mk, TauCeti.BalancedProduct.mapRight_mk]
  rfl

/-- The source projection of a common cover at a represented point. -/
@[blueprint "torus_borel_roof_source_cast_mk"]
theorem torusBorelRoofSource_cast_mk (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (n : ℕ)
    (e : TorusVectors ι n) (p : TorusVectors κ n × Y) :
    letI := torusRoofAction (Y := Y) φ n
    (torusBorelRoofSource φ Y n).hom
        (cast (torusBorelRoof_carrier_eq φ n).symm (TauCeti.BalancedProduct.mk (ι → ℂˣ) e p)) =
      TauCeti.BalancedProduct.mk (ι → ℂˣ) e p.2 := by
  letI := torusRoofAction (Y := Y) φ n
  erw [TopCat.hom_ofHom, ContinuousMap.coe_mk, TauCeti.BalancedProduct.mapRight_mk]

/-- The target map of a common cover at a represented point. -/
@[blueprint "torus_borel_roof_target_cast_mk"]
theorem torusBorelRoofTarget_cast_mk (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) (n : ℕ)
    (e : TorusVectors ι n) (p : TorusVectors κ n × Y) :
    letI := torusRoofAction (Y := Y) φ n
    (torusBorelRoofTarget φ f hf n).hom
        (cast (torusBorelRoof_carrier_eq φ n).symm (TauCeti.BalancedProduct.mk (ι → ℂˣ) e p)) =
      TauCeti.BalancedProduct.mk (κ → ℂˣ) p.1 (f p.2) := by
  letI := torusRoofAction (Y := Y) φ n
  rfl

/-- The middle map of iterated covers at a represented point. -/
@[blueprint "torus_borel_roof_comp_mid_cast_mk"]
theorem torusBorelRoofCompMid_cast_mk (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ))
    (n : ℕ) (e : TorusVectors ι n) (p : TorusVectors κ n × (TorusVectors μ n × Y)) :
    letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
    letI := torusRoofAction (Y := (TorusVectors μ n × Y)) φ₁ n
    letI := torusRoofAction (Y := Y) φ₁ n
    (torusBorelRoofCompMid φ₁ φ₂ n).hom
        (cast (torusBorelRoof_carrier_eq φ₁ n).symm (TauCeti.BalancedProduct.mk (ι → ℂˣ) e p)) =
      cast (torusBorelRoof_carrier_eq φ₁ n).symm (TauCeti.BalancedProduct.mk (ι → ℂˣ) e (p.1, p.2.2)) := by
  letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
  letI := torusRoofAction (Y := (TorusVectors μ n × Y)) φ₁ n
  letI := torusRoofAction (Y := Y) φ₁ n
  erw [TopCat.hom_ofHom, ContinuousMap.coe_mk, TauCeti.BalancedProduct.mapRight_mk]
  rfl

/-- The right map of iterated covers at a represented point. -/
@[blueprint "torus_borel_roof_comp_right_cast_mk"]
theorem torusBorelRoofCompRight_cast_mk (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ))
    (f₁ : C(Y, Z)) (hf₁ : ∀ (t : ι → ℂˣ) (y : Y), f₁ (t • y) = φ₁ t • f₁ y) (n : ℕ)
    (e : TorusVectors ι n) (p : TorusVectors κ n × (TorusVectors μ n × Y)) :
    letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
    letI := torusRoofAction (Y := (TorusVectors μ n × Y)) φ₁ n
    letI := torusRoofAction (Y := Z) φ₂ n
    (torusBorelRoofCompRight φ₁ φ₂ f₁ hf₁ n).hom
        (cast (torusBorelRoof_carrier_eq φ₁ n).symm (TauCeti.BalancedProduct.mk (ι → ℂˣ) e p)) =
      cast (torusBorelRoof_carrier_eq φ₂ n).symm (TauCeti.BalancedProduct.mk (κ → ℂˣ) p.1 (p.2.1, f₁ p.2.2)) := by
  letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
  letI := torusRoofAction (Y := Z) φ₂ n
  rfl

/-- The coordinatewise torus action on vector families is continuous. -/
@[blueprint "torus_borel_continuous_smul_torus_vectors"]
theorem torusBorelContinuousSMul_torusVectors (ι : Type) (n : ℕ) :
    ContinuousSMul (ι → ℂˣ) (TorusVectors ι n) := by
  refine ⟨continuous_pi fun i => ?_⟩
  change Continuous fun p : (ι → ℂˣ) × (ι → Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) =>
    (⟨((p.1 i : ℂˣ) : ℂ) • (p.2 i).1, _⟩ : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ))
  exact Continuous.subtype_mk ((Units.continuous_val.comp
    ((continuous_apply (A := fun _ : ι => ℂˣ) i).comp continuous_fst)).smul
    (continuous_subtypeVal.comp ((continuous_apply
      (A := fun _ : ι => Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) i).comp
      continuous_snd))) _

/-- The left map of iterated covers is `(2n+1)`-connected. -/
@[blueprint "torus_borel_roof_comp_left_connected"]
theorem torusBorelRoofCompLeft_isNConnected (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ₁ : Continuous φ₁)
    (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ)) (hφ₂ : Continuous φ₂) (n : ℕ) :
    (torusBorelRoofCompLeft (Y := Y) φ₁ φ₂ n).hom.IsNConnected (2 * n + 1) := by
  letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
  haveI : ContinuousSMul (μ → ℂˣ) (TorusVectors μ n) := torusBorelContinuousSMul_torusVectors μ n
  letI : MulAction (ι → ℂˣ) (TorusVectors μ n) := MulAction.compHom _ (φ₂.comp φ₁)
  haveI : ContinuousSMul (ι → ℂˣ) (TorusVectors μ n) :=
    MulAction.continuousSMul_compHom (hφ₂.comp hφ₁)
  haveI : ContinuousSMul (ι → ℂˣ) (TorusVectors μ n × Y) := inferInstance
  exact torusBorelRoofSource_isNConnected (Y := TorusVectors μ n × Y) φ₁ hφ₁ n

/-- The first square of iterated covers. -/
@[blueprint "torus_borel_roof_comp_sq₁"]
theorem torusBorelRoofComp_sq₁ (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ))
    (n : ℕ) :
    letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
    torusBorelRoofCompLeft φ₁ φ₂ n ≫ torusBorelRoofSource (φ₂.comp φ₁) Y n =
      torusBorelRoofCompMid φ₁ φ₂ n ≫ torusBorelRoofSource φ₁ Y n := by
  letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
  letI := torusRoofAction (Y := (TorusVectors μ n × Y)) φ₁ n
  letI := torusRoofAction (Y := Y) φ₁ n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofSource (φ₂.comp φ₁) Y n).hom ((torusBorelRoofCompLeft φ₁ φ₂ n).hom p) =
      (torusBorelRoofSource φ₁ Y n).hom ((torusBorelRoofCompMid φ₁ φ₂ n).hom p))
    (fun v q => ?_) p
  simp only [torusBorelRoofCompLeft, torusBorelRoofCompMid, torusBorelRoofSource]
  erw [TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom]
  erw [ContinuousMap.coe_mk, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
    ContinuousMap.coe_mk, TauCeti.BalancedProduct.mapRight_mk,
    TauCeti.BalancedProduct.mapRight_mk, TauCeti.BalancedProduct.mapRight_mk,
    TauCeti.BalancedProduct.mapRight_mk]

/-- The second square of iterated covers. -/
@[blueprint "torus_borel_roof_comp_sq₂"]
theorem torusBorelRoofComp_sq₂ (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ))
    (f₁ : C(Y, Z)) (hf₁ : ∀ (t : ι → ℂˣ) (y : Y), f₁ (t • y) = φ₁ t • f₁ y) (n : ℕ) :
    letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
    torusBorelRoofCompMid φ₁ φ₂ n ≫ torusBorelRoofTarget φ₁ f₁ hf₁ n =
      torusBorelRoofCompRight φ₁ φ₂ f₁ hf₁ n ≫ torusBorelRoofSource φ₂ Z n := by
  letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
  letI := torusRoofAction (Y := (TorusVectors μ n × Y)) φ₁ n
  letI := torusRoofAction (Y := Y) φ₁ n
  letI := torusRoofAction (Y := Z) φ₂ n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofTarget φ₁ f₁ hf₁ n).hom ((torusBorelRoofCompMid φ₁ φ₂ n).hom p) =
      (torusBorelRoofSource φ₂ Z n).hom ((torusBorelRoofCompRight φ₁ φ₂ f₁ hf₁ n).hom p))
    (fun v q => ?_) p
  simp only [torusBorelRoofCompMid, torusBorelRoofCompRight, torusBorelRoofSource,
    torusBorelRoofTarget]
  erw [TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom]
  change Quotient.lift (fun p => TauCeti.BalancedProduct.mk (κ → ℂˣ) p.2.1 (f₁ p.2.2)) (by
      rintro ⟨a, w, y⟩ ⟨b, w', y'⟩ ⟨t, ht⟩
      obtain rfl : φ₁ t • w' = w := congrArg (fun p => p.2.1) ht
      obtain rfl : t • y' = y := congrArg (fun p => p.2.2) ht
      change TauCeti.BalancedProduct.mk (κ → ℂˣ) (φ₁ t • w') (f₁ (t • y')) =
        TauCeti.BalancedProduct.mk (κ → ℂˣ) w' (f₁ y')
      rw [hf₁, TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul])
      (TauCeti.BalancedProduct.mapRight (fun p => (p.1, p.2.2)) (fun _ _ => rfl)
        (TauCeti.BalancedProduct.mk (ι → ℂˣ) v q)) =
    TauCeti.BalancedProduct.mapRight Prod.snd (fun _ _ => rfl)
      (Quotient.lift (fun p => TauCeti.BalancedProduct.mk (κ → ℂˣ) p.2.1 (p.2.2.1, f₁ p.2.2.2)) (by
      rintro ⟨v, u, w, y⟩ ⟨v', u', w', y'⟩ ⟨t, ht⟩
      obtain rfl : t • v' = v := congrArg Prod.fst ht
      obtain rfl : φ₁ t • u' = u := congrArg (fun p => p.2.1) ht
      obtain rfl : (φ₂.comp φ₁) t • w' = w := congrArg (fun p => p.2.2.1) ht
      obtain rfl : t • y' = y := congrArg (fun p => p.2.2.2) ht
      change TauCeti.BalancedProduct.mk (κ → ℂˣ) (φ₁ t • u')
          (((φ₂.comp φ₁) t • w'), f₁ (t • y')) =
        TauCeti.BalancedProduct.mk (κ → ℂˣ) u' (w', f₁ y')
      simp only [hf₁, TauCeti.BalancedProduct.mk_smul_left, Prod.smul_mk,
        MulAction.compHom_smul_def, MonoidHom.comp_apply, map_inv, inv_smul_smul])
        (TauCeti.BalancedProduct.mk (ι → ℂˣ) v q))
  erw [TauCeti.BalancedProduct.mapRight_mk, Quotient.lift_mk, Quotient.lift_mk,
    TauCeti.BalancedProduct.mapRight_mk]

/-- The third square of iterated covers. -/
@[blueprint "torus_borel_roof_comp_sq₃"]
theorem torusBorelRoofComp_sq₃ (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ))
    (f₁ : C(Y, Z)) (hf₁ : ∀ (t : ι → ℂˣ) (y : Y), f₁ (t • y) = φ₁ t • f₁ y)
    (f₂ : C(Z, W)) (hf₂ : ∀ (t : κ → ℂˣ) (z : Z), f₂ (t • z) = φ₂ t • f₂ z)
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f₂ (f₁ (t • y)) = (φ₂.comp φ₁) t • f₂ (f₁ y)) (n : ℕ) :
    letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
    torusBorelRoofCompLeft φ₁ φ₂ n ≫ torusBorelRoofTarget (φ₂.comp φ₁) (f₂.comp f₁) hf n =
      torusBorelRoofCompRight φ₁ φ₂ f₁ hf₁ n ≫ torusBorelRoofTarget φ₂ f₂ hf₂ n := by
  letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) n
  letI := torusRoofAction (Y := (TorusVectors μ n × Y)) φ₁ n
  letI := torusRoofAction (Y := Z) φ₂ n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofTarget (φ₂.comp φ₁) (f₂.comp f₁) hf n).hom
        ((torusBorelRoofCompLeft φ₁ φ₂ n).hom p) =
      (torusBorelRoofTarget φ₂ f₂ hf₂ n).hom ((torusBorelRoofCompRight φ₁ φ₂ f₁ hf₁ n).hom p))
    (fun v q => ?_) p
  simp only [torusBorelRoofCompLeft, torusBorelRoofCompRight, torusBorelRoofTarget]
  erw [TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom]
  change Quotient.lift (fun p => TauCeti.BalancedProduct.mk (μ → ℂˣ) p.2.1 ((f₂.comp f₁) p.2.2)) (by
      rintro ⟨a, w, y⟩ ⟨b, w', y'⟩ ⟨t, ht⟩
      obtain rfl : (φ₂.comp φ₁) t • w' = w := congrArg (fun p => p.2.1) ht
      obtain rfl : t • y' = y := congrArg (fun p => p.2.2) ht
      change TauCeti.BalancedProduct.mk (μ → ℂˣ) ((φ₂.comp φ₁) t • w') (f₂ (f₁ (t • y'))) =
        TauCeti.BalancedProduct.mk (μ → ℂˣ) w' (f₂ (f₁ y'))
      rw [hf, TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul])
      (TauCeti.BalancedProduct.mapRight Prod.snd (fun _ _ => rfl)
        (TauCeti.BalancedProduct.mk (ι → ℂˣ) v q)) =
    Quotient.lift (fun p => TauCeti.BalancedProduct.mk (μ → ℂˣ) p.2.1 (f₂ p.2.2)) (by
      rintro ⟨a, w, y⟩ ⟨b, w', y'⟩ ⟨t, ht⟩
      obtain rfl : φ₂ t • w' = w := congrArg (fun p => p.2.1) ht
      obtain rfl : t • y' = y := congrArg (fun p => p.2.2) ht
      change TauCeti.BalancedProduct.mk (μ → ℂˣ) (φ₂ t • w') (f₂ (t • y')) =
        TauCeti.BalancedProduct.mk (μ → ℂˣ) w' (f₂ y')
      rw [hf₂, TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul])
      (Quotient.lift (fun p => TauCeti.BalancedProduct.mk (κ → ℂˣ) p.2.1 (p.2.2.1, f₁ p.2.2.2)) (by
      rintro ⟨v, u, w, y⟩ ⟨v', u', w', y'⟩ ⟨t, ht⟩
      obtain rfl : t • v' = v := congrArg Prod.fst ht
      obtain rfl : φ₁ t • u' = u := congrArg (fun p => p.2.1) ht
      obtain rfl : (φ₂.comp φ₁) t • w' = w := congrArg (fun p => p.2.2.1) ht
      obtain rfl : t • y' = y := congrArg (fun p => p.2.2.2) ht
      change TauCeti.BalancedProduct.mk (κ → ℂˣ) (φ₁ t • u')
          (((φ₂.comp φ₁) t • w'), f₁ (t • y')) =
        TauCeti.BalancedProduct.mk (κ → ℂˣ) u' (w', f₁ y')
      simp only [hf₁, TauCeti.BalancedProduct.mk_smul_left, Prod.smul_mk,
        MulAction.compHom_smul_def, MonoidHom.comp_apply, map_inv, inv_smul_smul])
        (TauCeti.BalancedProduct.mk (ι → ℂˣ) v q))
  erw [TauCeti.BalancedProduct.mapRight_mk, Quotient.lift_mk]

/-- The target projections induced by equivariantly homotopic maps are homotopic. -/
@[blueprint "torus_borel_roof_target_homotopy"]
def torusBorelRoofTarget_homotopy (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (f g : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y)
    (hg : ∀ (t : ι → ℂˣ) (y : Y), g (t • y) = φ t • g y)
    (H : C(unitInterval × Y, Z))
    (hH : ∀ (s : unitInterval) (t : ι → ℂˣ) (y : Y), H (s, t • y) = φ t • H (s, y))
    (h0 : ∀ y, H (⟨0, by simp [unitInterval]⟩, y) = f y)
    (h1 : ∀ y, H (⟨1, by simp [unitInterval]⟩, y) = g y) (n : ℕ) :
    ContinuousMap.Homotopy (torusBorelRoofTarget φ f hf n).hom
      (torusBorelRoofTarget φ g hg n).hom where
  toFun := fun p => Quotient.lift
    (fun q => TauCeti.BalancedProduct.mk (κ → ℂˣ) q.2.1 (H (p.1, q.2.2))) (by
      rintro ⟨a, w, y⟩ ⟨b, w', y'⟩ ⟨t, ht⟩
      obtain rfl : t • b = a := congrArg Prod.fst ht
      obtain rfl : φ t • w' = w := congrArg (fun p => p.2.1) ht
      obtain rfl : t • y' = y := congrArg (fun p => p.2.2) ht
      change TauCeti.BalancedProduct.mk (κ → ℂˣ) (φ t • w') (H (p.1, t • y')) =
        TauCeti.BalancedProduct.mk (κ → ℂˣ) w' (H (p.1, y'))
      rw [hH, TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul]) p.2
  continuous_toFun := by
    letI := torusRoofAction (Y := Y) φ n
    apply Topology.IsQuotientMap.continuous_lift_prod_right
      (f := fun q : TorusVectors ι n × (TorusVectors κ n × Y) =>
        TauCeti.BalancedProduct.mk (ι → ℂˣ) q.1 q.2)
    · exact isQuotientMap_quotient_mk'
    · exact continuous_quotient_mk'.comp
        ((continuous_snd.fst.comp continuous_snd).prodMk
          (H.continuous.comp (continuous_fst.prodMk (continuous_snd.snd.comp continuous_snd))))
  map_zero_left := by
    intro q
    induction q using TauCeti.BalancedProduct.ind with
    | h v w =>
      change TauCeti.BalancedProduct.mk (κ → ℂˣ) w.1
          (H (⟨0, by simp [unitInterval]⟩, w.2)) =
        TauCeti.BalancedProduct.mk (κ → ℂˣ) w.1 (f w.2)
      rw [h0]
  map_one_left := by
    intro q
    induction q using TauCeti.BalancedProduct.ind with
    | h v w =>
      change TauCeti.BalancedProduct.mk (κ → ℂˣ) w.1
          (H (⟨1, by simp [unitInterval]⟩, w.2)) =
        TauCeti.BalancedProduct.mk (κ → ℂˣ) w.1 (g w.2)
      rw [h1]

/-- The evaluation character at coordinate `i`, as a map from the `ι`-torus to the
one-coordinate torus. -/
def torusBorelEvalChar (i : ι) : (ι → ℂˣ) →* (Unit → ℂˣ) :=
  MonoidHom.pi (fun _ : Unit => Pi.evalMonoidHom (fun _ : ι => ℂˣ) i)

theorem torusBorelEvalChar_eq (i : ι) :
    torusBorelEvalChar i =
      MonoidHom.pi (fun _ : Unit => Pi.evalMonoidHom (fun _ : ι => ℂˣ) i) := by
  simp only [torusBorelEvalChar]

/-- The map from the identity common cover to the evaluation common cover, keeping
the first vector family and filtering the second at coordinate `i`. -/
def torusBorelEvalRoofMap (i : ι) (n : ℕ) :
    letI := torusRoofAction (Y := Y) (torusBorelEvalChar i) n
    torusBorelRoof (MonoidHom.id (ι → ℂˣ)) Y n ⟶
      torusBorelRoof (torusBorelEvalChar i) Y n :=
  letI := torusRoofAction (Y := Y) (torusBorelEvalChar i) n
  letI := torusRoofAction (Y := Y) (MonoidHom.id (ι → ℂˣ)) n
  TopCat.ofHom ⟨TauCeti.BalancedProduct.mapRight
      (fun p : TorusVectors ι n × Y => ((fun _ => p.1 i), p.2))
      (fun t p => rfl),
    TauCeti.BalancedProduct.continuous_mapRight _ _
      ((continuous_pi fun _ => (continuous_apply i).comp continuous_fst).prodMk
        continuous_snd)⟩

/-- The source square for the evaluation roof map. -/
theorem torusBorelEvalRoofMap_source_sq (i : ι) (n : ℕ) :
    letI := torusRoofAction (Y := Y) (torusBorelEvalChar i) n
    torusBorelEvalRoofMap i n ≫ torusBorelRoofSource (torusBorelEvalChar i) Y n =
      torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n := by
  letI := torusRoofAction (Y := Y) (torusBorelEvalChar i) n
  letI := torusRoofAction (Y := Y) (MonoidHom.id (ι → ℂˣ)) n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofSource (torusBorelEvalChar i) Y n).hom
        ((torusBorelEvalRoofMap i n).hom p) =
      (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n).hom p) (fun a w => ?_) p
  obtain ⟨a', y⟩ := w
  simp only [torusBorelEvalRoofMap, torusBorelRoofSource]
  erw [TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom,
    ContinuousMap.coe_mk, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
    TauCeti.BalancedProduct.mapRight_mk, TauCeti.BalancedProduct.mapRight_mk,
    TauCeti.BalancedProduct.mapRight_mk]

/-- The map of finite Borel models induced by evaluation at coordinate `i` and
the constant map to a point. -/
def torusBorelApproxEvalMap (i : ι) (n : ℕ) :
    letI : MulAction (Unit → ℂˣ) PUnit.{1} :=
      Action.instMulAction (Action.trivial (V := Type) (Unit → ℂˣ) PUnit.{1})
    torusBorelApproximation ι Y n ⟶ torusBorelApproximation Unit PUnit.{1} n :=
  letI : MulAction (Unit → ℂˣ) PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) (Unit → ℂˣ) PUnit.{1})
  TopCat.ofHom
    { toFun := Quotient.lift
        (fun p : TorusVectors ι n × Y =>
          TauCeti.BalancedProduct.mk (Unit → ℂˣ) (fun _ => p.1 i) PUnit.unit) (by
          rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨t, ht⟩
          obtain rfl : t • b = a := congrArg Prod.fst ht
          obtain rfl : t • y' = y := congrArg Prod.snd ht
          change TauCeti.BalancedProduct.mk (Unit → ℂˣ) (fun _ => (t • b) i) PUnit.unit =
            TauCeti.BalancedProduct.mk (Unit → ℂˣ) (fun _ => b i) PUnit.unit
          have hv : (fun _ : Unit => (t • b) i) =
              (fun _ : Unit => t i) • (fun _ : Unit => b i) :=
            funext fun _ => rfl
          exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
            ⟨fun _ => t i, hv.symm, Subsingleton.elim _ _⟩)
      continuous_toFun := by
          apply Continuous.quotient_lift
          refine continuous_quotient_mk'.comp ?_
          refine Continuous.prodMk ?_ continuous_const
          refine continuous_pi fun _ : Unit => ?_
          exact (continuous_apply i).comp continuous_fst }

theorem torusBorelApproxEvalMap_mk (i : ι) (n : ℕ) (a : TorusVectors ι n) (y : Y) :
    letI : MulAction (Unit → ℂˣ) PUnit.{1} :=
      Action.instMulAction (Action.trivial (V := Type) (Unit → ℂˣ) PUnit.{1})
    (torusBorelApproxEvalMap i n).hom (TauCeti.BalancedProduct.mk (ι → ℂˣ) a y) =
      TauCeti.BalancedProduct.mk (Unit → ℂˣ) (fun _ => a i) PUnit.unit := by
  simp only [torusBorelApproxEvalMap]
  erw [TopCat.hom_ofHom, ContinuousMap.coe_mk, Quotient.lift_mk]
  rfl

/-- The target square for the evaluation roof map. -/
theorem torusBorelEvalRoofMap_target_sq (i : ι) (n : ℕ) :
    letI : MulAction (Unit → ℂˣ) PUnit.{1} :=
      Action.instMulAction (Action.trivial (V := Type) (Unit → ℂˣ) PUnit.{1})
    letI := torusRoofAction (Y := Y) (torusBorelEvalChar i) n
    torusBorelEvalRoofMap i n ≫
        torusBorelRoofTarget (torusBorelEvalChar i) (ContinuousMap.const Y PUnit.unit)
          (fun _ _ => rfl) n =
      torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) n ≫
        torusBorelApproxEvalMap i n := by
  letI : MulAction (Unit → ℂˣ) PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) (Unit → ℂˣ) PUnit.{1})
  letI := torusRoofAction (Y := Y) (torusBorelEvalChar i) n
  letI := torusRoofAction (Y := Y) (MonoidHom.id (ι → ℂˣ)) n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofTarget (torusBorelEvalChar i) (ContinuousMap.const Y PUnit.unit)
        (fun _ _ => rfl) n).hom ((torusBorelEvalRoofMap i n).hom p) =
      (torusBorelApproxEvalMap i n).hom
        ((torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y)
          (fun _ _ => rfl) n).hom p)) (fun a w => ?_) p
  obtain ⟨a', y⟩ := w
  simp only [torusBorelEvalRoofMap, torusBorelRoofTarget, torusBorelApproxEvalMap]
  erw [TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom,
    ContinuousMap.coe_mk, ContinuousMap.coe_mk, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
    TauCeti.BalancedProduct.mapRight_mk, Quotient.lift_mk]

end HodgeAtoms
