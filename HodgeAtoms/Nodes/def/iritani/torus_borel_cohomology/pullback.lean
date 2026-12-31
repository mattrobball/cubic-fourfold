module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.source_serre
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.source_fibres
import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.torusBorelPadVec.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

variable {ι κ Y Z : Type} [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
  [TopologicalSpace Z] [MulAction (κ → ℂˣ) Z]

/-- The action of `(ℂˣ)^ι` on vector families indexed by `κ` and on `Y`, through a homomorphism of
tori on the first factor. -/
abbrev torusRoofAction (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (n : ℕ) :
    MulAction (ι → ℂˣ) (TorusVectors κ n × Y) :=
  @Prod.mulAction _ _ _ _ (MulAction.compHom _ φ) inferInstance

/-- The common cover of the finite Borel models of source and target along a homomorphism of tori:
`(E_ι × E_κ) ×_{(ℂˣ)^ι} Y`. -/
def torusBorelRoof (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (Y : Type) [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] (n : ℕ) : TopCat.{0} :=
  letI := torusRoofAction (Y := Y) φ n
  TopCat.of (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) (TorusVectors κ n × Y))

/-- The projection of the common cover to the finite Borel model of the source. -/
def torusBorelRoofSource (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (Y : Type) [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] (n : ℕ) :
    torusBorelRoof φ Y n ⟶ torusBorelApproximation ι Y n :=
  letI := torusRoofAction (Y := Y) φ n
  TopCat.ofHom
    { toFun := TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
        (Prod.snd : TorusVectors κ n × Y → Y) (fun _ _ => rfl)
      continuous_toFun := TauCeti.BalancedProduct.continuous_mapRight _ (fun _ _ => rfl)
        continuous_snd }

/-- The map of the common cover to the finite Borel model of the target. -/
def torusBorelRoofTarget (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) (n : ℕ) :
    torusBorelRoof φ Y n ⟶ torusBorelApproximation κ Z n :=
  letI := torusRoofAction (Y := Y) φ n
  TopCat.ofHom
    { toFun := Quotient.lift
        (fun p : TorusVectors ι n × (TorusVectors κ n × Y) =>
          TauCeti.BalancedProduct.mk (κ → ℂˣ) p.2.1 (f p.2.2)) (by
          rintro ⟨a, w, y⟩ ⟨b, w', y'⟩ ⟨t, ht⟩
          obtain rfl : φ t • w' = w := congrArg (fun p => p.2.1) ht
          obtain rfl : t • y' = y := congrArg (fun p => p.2.2) ht
          change TauCeti.BalancedProduct.mk (κ → ℂˣ) (φ t • w') (f (t • y')) =
            TauCeti.BalancedProduct.mk (κ → ℂˣ) w' (f y')
          rw [hf, TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul])
      continuous_toFun := Continuous.quotient_lift
        (continuous_quotient_mk'.comp
          (continuous_snd.fst.prodMk (f.continuous.comp continuous_snd.snd))) _ }

private theorem pb_comp {A B C : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (x : OrdinaryCohomologyRing C ℂ) :
    ordinaryCohomologyPullback ℂ (f ≫ g).hom x =
      ordinaryCohomologyPullback ℂ f.hom (ordinaryCohomologyPullback ℂ g.hom x) := by
  ext r
  rw [Stack.ordinaryCohomologyPullback_apply, Stack.ordinaryCohomologyPullback_apply,
    Stack.ordinaryCohomologyPullback_apply, TopCat.singularCohomologyMap_comp]
  rfl

private theorem pb_bound {A B : TopCat.{0}} (f : A ⟶ B) (x : OrdinaryCohomologyRing B ℂ)
    (N : ℕ) (hx : ∀ k, N < k → x k = 0) (k : ℕ) (hk : N < k) :
    (ordinaryCohomologyPullback ℂ f.hom x) k = 0 := by
  rw [Stack.ordinaryCohomologyPullback_apply, hx k hk, map_zero]

/-- The inclusion of common covers. -/
private def roofIncl (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (Y : Type) [TopologicalSpace Y]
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
            TauCeti.BalancedProduct.mk (ι → ℂˣ) (torusBorelPadVec ι h b)
              (torusBorelPadVec κ h w', y')
          rw [torusBorelPadVec_smul, torusBorelPadVec_smul, TauCeti.BalancedProduct.mk_smul_left]
          congr 1
          change (φ t⁻¹ • φ t • torusBorelPadVec κ h w', t⁻¹ • t • y') = _
          rw [map_inv, inv_smul_smul, inv_smul_smul])
      continuous_toFun := Continuous.quotient_lift
        (continuous_quotient_mk'.comp ((((torusBorelPadVec ι h).continuous.comp continuous_fst).prodMk
          (((torusBorelPadVec κ h).continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)))) _ }

private theorem roof_source_sq (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (Y : Type) [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] {n m : ℕ} (h : n ≤ m) :
    roofIncl φ Y h ≫ torusBorelRoofSource φ Y m =
      torusBorelRoofSource φ Y n ≫ torusBorelInclusion ι Y h := by
  let := torusRoofAction (Y := Y) φ n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofSource φ Y m).hom ((roofIncl φ Y h).hom p) =
      (torusBorelInclusion ι Y h).hom ((torusBorelRoofSource φ Y n).hom p)) (fun v w => ?_) p
  let := torusRoofAction (Y := Y) φ m
  change TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι m)
      (Prod.snd : TorusVectors κ m × Y → Y) (fun _ _ => rfl)
      (TauCeti.BalancedProduct.mk (ι → ℂˣ) (torusBorelPadVec ι h v)
        (torusBorelPadVec κ h w.1, w.2)) =
    (torusBorelInclusion ι Y h).hom (TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ)
      (E := TorusVectors ι n) (Prod.snd : TorusVectors κ n × Y → Y) (fun _ _ => rfl)
      (TauCeti.BalancedProduct.mk (ι → ℂˣ) v w))
  rw [TauCeti.BalancedProduct.mapRight_mk, TauCeti.BalancedProduct.mapRight_mk]
  rw [torusBorelPadVec_apply, torusBorelPadVec_apply]
  exact (torusBorelInclusion_mk h v w.2).symm

private theorem roof_target_sq (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) {n m : ℕ} (h : n ≤ m) :
    roofIncl φ Y h ≫ torusBorelRoofTarget φ f hf m =
      torusBorelRoofTarget φ f hf n ≫ torusBorelInclusion κ Z h := by
  let := torusRoofAction (Y := Y) φ n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (motive := fun p =>
    (torusBorelRoofTarget φ f hf m).hom ((roofIncl φ Y h).hom p) =
      (torusBorelInclusion κ Z h).hom ((torusBorelRoofTarget φ f hf n).hom p)) (fun v w => ?_) p
  change TauCeti.BalancedProduct.mk (κ → ℂˣ) (torusBorelPadVec κ h w.1) (f w.2) =
    (torusBorelInclusion κ Z h).hom
      (TauCeti.BalancedProduct.mk (κ → ℂˣ) w.1 (f w.2))
  rw [torusBorelPadVec_apply, torusBorelInclusion_mk]

private theorem conn_inj {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (g : C(A, B))
    (N n : ℕ) (hN : N ≤ n) (hg : g.IsNConnected n)
    (b b' : OrdinaryCohomologyRing B ℂ) (hb : ∀ k, N < k → b k = 0) (hb' : ∀ k, N < k → b' k = 0)
    (h : ordinaryCohomologyPullback ℂ g b = ordinaryCohomologyPullback ℂ g b') : b = b' := by
  ext k
  by_cases hk : N < k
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

private theorem conn_exists {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (g : C(A, B))
    (N n : ℕ) (hN : N < n) (hg : g.IsNConnected n)
    (c : OrdinaryCohomologyRing A ℂ) (hc : ∀ k, N < k → c k = 0) :
    ∃ b : OrdinaryCohomologyRing B ℂ, (∀ k, N < k → b k = 0) ∧
      ordinaryCohomologyPullback ℂ g b = c := by
  classical
  have hsurj : ∀ k, k ≤ N → Function.Surjective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom g) k).hom := fun k hk => by
    have := hg.isIso_singularCohomologyMap (R := ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (m := k) (by omega)
    exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  choose pre hpre using fun k (hk : k ≤ N) => hsurj k hk (c k)
  let b : OrdinaryCohomologyRing B ℂ :=
    DFinsupp.mk (Finset.range (N + 1)) fun k => pre k.1 (by have := k.2; simp at this; omega)
  have hbk : ∀ k (hk : k ≤ N), b k = pre k hk := fun k hk => by
    change DFinsupp.mk _ _ k = _
    rw [DFinsupp.mk_apply, dite_eq_left (by simp; omega)]
  have hbz : ∀ k, N < k → b k = 0 := fun k hk => by
    change DFinsupp.mk _ _ k = _
    rw [DFinsupp.mk_apply, dite_eq_right (by simp; omega)]
  refine ⟨b, hbz, ?_⟩
  ext k
  erw [Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom g)]
  by_cases hk : N < k
  · rw [hbz k hk, map_zero, hc k hk]
  · rw [hbk k (by omega), hpre]

private theorem src_conn [Finite ι] [Finite κ] [ContinuousSMul (ι → ℂˣ) Y]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (n : ℕ) :
    (torusBorelRoofSource φ Y n).hom.IsNConnected (2 * n + 1) :=
  (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations
    (torusBorelRoofSource_mem_serreFibrations φ hφ n) (2 * n + 1)).2
    (torusBorelRoofSource_fiber_connected φ hφ n)

private theorem src_exists [Finite ι] [Finite κ] [ContinuousSMul (ι → ℂˣ) Y]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (n N : ℕ) (hN : N ≤ 2 * n)
    (c : OrdinaryCohomologyRing (torusBorelRoof φ Y n) ℂ) (hc : ∀ k, N < k → c k = 0) :
    ∃ b : OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ, (∀ k, N < k → b k = 0) ∧
      ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom b = c :=
  conn_exists _ N (2 * n + 1) (by omega) (src_conn φ hφ n) c hc

private theorem src_inj [Finite ι] [Finite κ] [ContinuousSMul (ι → ℂˣ) Y]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (n N : ℕ) (hN : N ≤ 2 * n)
    (b b' : OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ)
    (hb : ∀ k, N < k → b k = 0) (hb' : ∀ k, N < k → b' k = 0)
    (h : ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom b =
      ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom b') : b = b' :=
  conn_inj _ N (2 * n + 1) (by omega) (src_conn φ hφ n) b b' hb hb' h

private theorem stage_exists [Finite ι] [Finite κ]
    [ContinuousSMul (ι → ℂˣ) Y] [ContinuousSMul (κ → ℂˣ) Z]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) (x : torusBorelCohomology κ Z) :
    ∃ y : torusBorelCohomology ι Y, ∀ n : ℕ,
      ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom (y.val n) =
        ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ f hf n).hom (x.val n) := by
  obtain ⟨hcx, N, hN⟩ := (mem_torusBorelCohomology_iff _).1 x.2
  have hc : ∀ m, ∀ k, N < k →
      (ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ f hf m).hom (x.val m)) k = 0 :=
    fun m => pb_bound _ _ N (hN m)
  choose B hBb hBs using fun m : ℕ => src_exists φ hφ (m + N) N (by omega) _ (hc (m + N))
  -- the stage-`m` lift restricted along a roof inclusion is again a lift
  have restr : ∀ {n m : ℕ} (h : n ≤ m) (b : OrdinaryCohomologyRing (torusBorelApproximation ι Y m) ℂ),
      ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y m).hom b =
        ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ f hf m).hom (x.val m) →
      ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom
          (ordinaryCohomologyPullback ℂ (torusBorelInclusion ι Y h).hom b) =
        ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ f hf n).hom (x.val n) := by
    intro n m h b hb
    rw [← pb_comp, ← roof_source_sq, pb_comp, hb, ← pb_comp, roof_target_sq, pb_comp, hcx]
  have indep : ∀ m m' (h : m + N ≤ m' + N),
      ordinaryCohomologyPullback ℂ (torusBorelInclusion ι Y h).hom (B m') = B m := fun m m' h =>
    src_inj φ hφ (m + N) N (by omega) _ _ (pb_bound _ _ N (hBb m')) (hBb m)
      ((restr h (B m') (hBs m')).trans (hBs m).symm)
  let y : ∀ n : ℕ, OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ := fun n =>
    ordinaryCohomologyPullback ℂ (torusBorelInclusion ι Y (Nat.le_add_right n N)).hom (B n)
  have hy : y ∈ torusBorelCohomology ι Y := by
    refine (mem_torusBorelCohomology_iff _).2 ⟨fun n m h => ?_, N, fun n => pb_bound _ _ N (hBb n)⟩
    change ordinaryCohomologyPullback ℂ (torusBorelInclusion ι Y h).hom
        (ordinaryCohomologyPullback ℂ (torusBorelInclusion ι Y (Nat.le_add_right m N)).hom (B m)) =
      ordinaryCohomologyPullback ℂ (torusBorelInclusion ι Y (Nat.le_add_right n N)).hom (B n)
    have h2 : n + N ≤ m + N := by omega
    rw [← pb_comp, torusBorelInclusion_comp, ← indep n m h2, ← pb_comp, torusBorelInclusion_comp]
  exact ⟨⟨y, hy⟩, fun n => restr _ (B n) (hBs n)⟩

private theorem stage_unique [Finite ι] [Finite κ] [ContinuousSMul (ι → ℂˣ) Y]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (y y' : torusBorelCohomology ι Y)
    (h : ∀ n : ℕ, ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom (y.val n) =
        ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom (y'.val n)) : y = y' := by
  obtain ⟨hcy, N, hN⟩ := (mem_torusBorelCohomology_iff _).1 y.2
  obtain ⟨hcy', N', hN'⟩ := (mem_torusBorelCohomology_iff _).1 y'.2
  apply Subtype.ext
  funext n
  have hle : n ≤ n + N + N' := by omega
  have hm : y.val (n + N + N') = y'.val (n + N + N') :=
    src_inj φ hφ (n + N + N') (N + N') (by omega) _ _
      (fun k hk => hN _ k (by omega)) (fun k hk => hN' _ k (by omega)) (h _)
  rw [← hcy n _ hle, ← hcy' n _ hle, hm]

/-- Functoriality of torus-equivariant Borel cohomology along a continuous homomorphism of tori:
there is a unique algebra homomorphism which agrees with the induced map of every common cover. -/
@[blueprint "torus_borel_pullback_exists_unique"]
theorem torusBorelPullback_existsUnique [Finite ι] [Finite κ]
    [ContinuousSMul (ι → ℂˣ) Y] [ContinuousSMul (κ → ℂˣ) Z]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) :
    ∃! F : torusBorelCohomology κ Z →ₐ[ℂ] torusBorelCohomology ι Y,
      ∀ (x : torusBorelCohomology κ Z) (n : ℕ),
        ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom ((F x).val n) =
          ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ f hf n).hom (x.val n) := by
  choose G hG using stage_exists φ hφ f hf
  let s := fun n => ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom
  let t := fun n => ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ f hf n).hom
  have key : ∀ (x : torusBorelCohomology κ Z) (y : torusBorelCohomology ι Y),
      (∀ n, s n (y.val n) = t n (x.val n)) → G x = y := fun x y hy =>
    stage_unique φ hφ _ _ fun n => (hG x n).trans (hy n).symm
  let F : torusBorelCohomology κ Z →ₐ[ℂ] torusBorelCohomology ι Y :=
    { toFun := G
      map_one' := key 1 1 fun n => by
        rw [OneMemClass.coe_one, OneMemClass.coe_one, Pi.one_apply, Pi.one_apply, map_one, map_one]
      map_mul' := fun a b => key (a * b) (G a * G b) fun n => by
        change s n ((G a).val n * (G b).val n) = t n (a.val n * b.val n)
        rw [map_mul, map_mul, hG a n, hG b n]
      map_zero' := key 0 0 fun n => by
        rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, Pi.zero_apply, Pi.zero_apply, map_zero,
          map_zero]
      map_add' := fun a b => key (a + b) (G a + G b) fun n => by
        change s n ((G a).val n + (G b).val n) = t n (a.val n + b.val n)
        rw [map_add, map_add, hG a n, hG b n]
      commutes' := fun c => key (algebraMap ℂ _ c) (algebraMap ℂ _ c) fun n => by
        change s n (algebraMap ℂ _ c) = t n (algebraMap ℂ _ c)
        rw [AlgHom.commutes, AlgHom.commutes] }
  refine ⟨F, hG, fun F' hF' => AlgHom.ext fun x => (key x (F' x) (hF' x)).symm⟩

/-- The pullback of torus-equivariant Borel cohomology along a continuous map equivariant for a
continuous homomorphism of tori. -/
@[blueprint "torus_borel_pullback"]
def torusBorelPullback [Finite ι] [Finite κ]
    [ContinuousSMul (ι → ℂˣ) Y] [ContinuousSMul (κ → ℂˣ) Z]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) :
    torusBorelCohomology κ Z →ₐ[ℂ] torusBorelCohomology ι Y :=
  (torusBorelPullback_existsUnique φ hφ f hf).choose

/-- Pullback of torus-equivariant Borel cohomology preserves pure cohomological degree. -/
@[blueprint "torus_borel_pullback_mem_degree"]
theorem torusBorelPullback_mem_torusBorelDegree [Finite ι] [Finite κ]
    [ContinuousSMul (ι → ℂˣ) Y] [ContinuousSMul (κ → ℂˣ) Z]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) {w : ℤ}
    {x : torusBorelCohomology κ Z} (hx : x ∈ torusBorelDegree κ Z w) :
    torusBorelPullback φ hφ f hf x ∈ torusBorelDegree ι Y w := by
  rw [torusBorelDegree_mem_iff] at hx ⊢
  intro n k hk
  have hspec : ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y (n + k + 1)).hom
        ((torusBorelPullback φ hφ f hf x).val (n + k + 1)) =
      ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ f hf (n + k + 1)).hom
        (x.val (n + k + 1)) :=
    (torusBorelPullback_existsUnique φ hφ f hf).choose_spec.1 x (n + k + 1)
  have hcomp : (ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y (n + k + 1)).hom
        ((torusBorelPullback φ hφ f hf x).val (n + k + 1))) k = 0 := by
    rw [hspec, Stack.ordinaryCohomologyPullback_apply, hx _ _ hk, map_zero]
  erw [Stack.ordinaryCohomologyPullback_apply] at hcomp
  have hmono := (src_conn (Y := Y) φ hφ (n + k + 1)).mono_singularCohomologyMap (R := ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (m := k) (by omega)
  have hinj := (ModuleCat.mono_iff_injective _).1 hmono
  have hyk : ((torusBorelPullback φ hφ f hf x).val (n + k + 1)) k = 0 := by
    apply hinj
    exact hcomp.trans (map_zero _).symm
  have hcompat := congrArg (fun c => c k)
    (torusBorelCohomology_pullback_inclusion (torusBorelPullback φ hφ f hf x)
      (by omega : n ≤ n + k + 1))
  erw [Stack.ordinaryCohomologyPullback_apply] at hcompat
  rw [hyk, map_zero] at hcompat
  exact hcompat.symm

/-- Equivariant right inverses on the spaces and the tori induce left inverses on cohomology. -/
theorem torusBorelPullback_leftInverse [Finite ι] [Finite κ]
    [ContinuousSMul (ι → ℂˣ) Y] [ContinuousSMul (κ → ℂˣ) Z]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y)
    (ψ : (κ → ℂˣ) →* (ι → ℂˣ)) (hψ : Continuous ψ) (g : C(Z, Y))
    (hg : ∀ (t : κ → ℂˣ) (z : Z), g (t • z) = ψ t • g z)
    (hφψ : Function.RightInverse ψ φ) (hfg : Function.RightInverse g f) :
    Function.LeftInverse (torusBorelPullback ψ hψ g hg) (torusBorelPullback φ hφ f hf) := by
  intro x
  refine stage_unique ψ hψ _ x fun n => ?_
  let := torusRoofAction (Y := Y) φ n
  let := torusRoofAction (Y := Z) ψ n
  -- Exchange the two vector families and apply the section to the space coordinate.
  let swap : torusBorelRoof ψ Z n ⟶ torusBorelRoof φ Y n :=
    TopCat.ofHom
      { toFun := Quotient.lift
          (fun p : TorusVectors κ n × (TorusVectors ι n × Z) =>
            TauCeti.BalancedProduct.mk (ι → ℂˣ) p.2.1 (p.1, g p.2.2)) (by
            rintro ⟨w, v, z⟩ ⟨w', v', z'⟩ ⟨t, ht⟩
            have hw : t • w' = w := congrArg Prod.fst ht
            have hv : ψ t • v' = v := congrArg (fun p => p.2.1) ht
            have hz : t • z' = z := congrArg (fun p => p.2.2) ht
            refine TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨ψ t, hv, ?_⟩
            change (φ (ψ t) • w', ψ t • g z') = (w, g z)
            rw [hφψ t, hw, ← hg, hz])
        continuous_toFun := Continuous.quotient_lift
          (continuous_quotient_mk'.comp (continuous_snd.fst.prodMk
            (continuous_fst.prodMk ((map_continuous g).comp continuous_snd.snd)))) _ }
  have hs : swap ≫ torusBorelRoofSource φ Y n = torusBorelRoofTarget ψ g hg n := by
    ext p
    refine TauCeti.BalancedProduct.ind (G := κ → ℂˣ) (motive := fun p =>
      (torusBorelRoofSource φ Y n).hom (swap.hom p) =
        (torusBorelRoofTarget ψ g hg n).hom p) (fun w v => ?_) p
    exact TauCeti.BalancedProduct.mapRight_mk (G := ι → ℂˣ)
      (Prod.snd : TorusVectors κ n × Y → Y) (fun _ _ => rfl) v.1 (w, g v.2)
  have ht : swap ≫ torusBorelRoofTarget φ f hf n = torusBorelRoofSource ψ Z n := by
    ext p
    refine TauCeti.BalancedProduct.ind (G := κ → ℂˣ) (motive := fun p =>
      (torusBorelRoofTarget φ f hf n).hom (swap.hom p) =
        (torusBorelRoofSource ψ Z n).hom p) (fun w v => ?_) p
    exact (congrArg (TauCeti.BalancedProduct.mk (κ → ℂˣ) w) (hfg v.2)).trans
      (TauCeti.BalancedProduct.mapRight_mk (G := κ → ℂˣ)
        (Prod.snd : TorusVectors ι n × Z → Z) (fun _ _ => rfl) w v).symm
  have hforward : ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom
      ((torusBorelPullback φ hφ f hf x).val n) =
        ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ f hf n).hom (x.val n) :=
    (torusBorelPullback_existsUnique φ hφ f hf).choose_spec.1 x n
  refine ((torusBorelPullback_existsUnique ψ hψ g hg).choose_spec.1
    (torusBorelPullback φ hφ f hf x) n).trans ?_
  rw [← hs, pb_comp, hforward, ← pb_comp, ht]

end HodgeAtoms
