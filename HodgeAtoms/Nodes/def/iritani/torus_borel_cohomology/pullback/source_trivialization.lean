module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Algebra.Group.Units

public section

open Set Topology

namespace HodgeAtoms

variable {G E F Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace Y]
  [MulAction G E] [MulAction G F] [MulAction G Y]
  [ContinuousSMul G E] [ContinuousSMul G F] [ContinuousSMul G Y]

local notation "P" => TauCeti.BalancedProduct.mapRight (G := G) (E := E)
  (Prod.snd : F × Y → Y) (fun _ _ => rfl)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace Y] [ContinuousSMul G E] [ContinuousSMul G F] [ContinuousSMul G Y] in
/-- Any chosen representative of a balanced-product class is a diagonal group translate of the
original pair. -/
theorem balancedProduct_out_rep {A : Type} [MulAction G A] (e : E) (a : A) :
    ∃ g : G, (TauCeti.BalancedProduct.mk G e a).out = (g • e, g • a) := by
  obtain ⟨g, hg⟩ := Quotient.mk_out (s := MulAction.orbitRel G (E × A)) (e, a)
  exact ⟨g, hg.symm⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace Y] [ContinuousSMul G E] [ContinuousSMul G F] [ContinuousSMul G Y] in
/-- Membership of the first component of a chosen representative of a balanced-product class in a
saturated set is independent of the representative. -/
theorem balancedProduct_mem_out_iff {A : Type} [MulAction G A] {U : Set E}
    (hUs : ∀ (g : G) e, e ∈ U → g • e ∈ U) (e : E) (a : A) :
    (TauCeti.BalancedProduct.mk G e a).out.1 ∈ U ↔ e ∈ U := by
  obtain ⟨g, hg⟩ := balancedProduct_out_rep (G := G) e a
  rw [hg]
  exact ⟨fun h => by simpa using hUs g⁻¹ _ h, hUs g e⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace Y] [ContinuousSMul G E] [ContinuousSMul G F] [ContinuousSMul G Y] in
private theorem fib_mk {U : Set E} (τ : E → G) (hτs : ∀ g : G, ∀ e ∈ U, τ (g • e) = g * τ e)
    {e : E} (he : e ∈ U) (w : F) (y : Y) :
    (τ (TauCeti.BalancedProduct.mk G e (w, y)).out.1)⁻¹ •
      (TauCeti.BalancedProduct.mk G e (w, y)).out.2.1 = (τ e)⁻¹ • w := by
  obtain ⟨g, hg⟩ := balancedProduct_out_rep (G := G) e (w, y)
  rw [hg]
  change (τ (g • e))⁻¹ • g • w = _
  rw [hτs g e he, mul_inv_rev, mul_smul, inv_smul_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace Y] [ContinuousSMul G E] [ContinuousSMul G F] [ContinuousSMul G Y] in
private theorem inv_mk {U : Set E} (τ : E → G) (hτs : ∀ g : G, ∀ e ∈ U, τ (g • e) = g * τ e)
    {e : E} (he : e ∈ U) (w : F) (y : Y) :
    TauCeti.BalancedProduct.mk G (TauCeti.BalancedProduct.mk G e y).out.1
      (τ (TauCeti.BalancedProduct.mk G e y).out.1 • w, (TauCeti.BalancedProduct.mk G e y).out.2) =
      TauCeti.BalancedProduct.mk G e (τ e • w, y) := by
  obtain ⟨g, hg⟩ := balancedProduct_out_rep (G := G) e y
  rw [hg]
  change TauCeti.BalancedProduct.mk G (g • e) (τ (g • e) • w, g • y) = _
  rw [hτs g e he, mul_smul]
  exact TauCeti.BalancedProduct.mk_eq_mk_iff.2 ⟨g, rfl, rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G E] [ContinuousSMul G Y] in
private theorem isOpen_base {U : Set E} (hU : IsOpen U) (hUs : ∀ (g : G) e, e ∈ U → g • e ∈ U) :
    IsOpen {b : TauCeti.BalancedProduct G E Y | b.out.1 ∈ U} := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have : (Quotient.mk (MulAction.orbitRel G (E × Y))) ⁻¹'
      {b | b.out.1 ∈ U} = U ×ˢ univ := by
    ext ⟨e, y⟩
    exact (balancedProduct_mem_out_iff hUs e y).trans ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  change IsOpen (Quotient.mk (MulAction.orbitRel G (E × Y)) ⁻¹' {b | b.out.1 ∈ U})
  rw [this]
  exact hU.prod isOpen_univ

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G E] [ContinuousSMul G F]
  [ContinuousSMul G Y] in
private theorem continuous_P : Continuous (P) :=
  TauCeti.BalancedProduct.continuous_mapRight _ (fun _ _ => rfl) continuous_snd

/-- Local trivialization of the projection forgetting `F`, over the classes with a representative
in a saturated open `U` carrying an equivariant `G`-valued gauge `τ`. -/
private noncomputable def gaugeTriv (U : Set E) (hU : IsOpen U)
    (hUs : ∀ (g : G) e, e ∈ U → g • e ∈ U) (τ : E → G) (hτ : ContinuousOn τ U)
    (hτs : ∀ g : G, ∀ e ∈ U, τ (g • e) = g * τ e) :
    Bundle.Trivialization F (P) where
  toFun z := (P z, (τ z.out.1)⁻¹ • z.out.2.1)
  invFun q := TauCeti.BalancedProduct.mk G q.1.out.1 (τ q.1.out.1 • q.2, q.1.out.2)
  source := P ⁻¹' {b | b.out.1 ∈ U}
  target := {b : TauCeti.BalancedProduct G E Y | b.out.1 ∈ U} ×ˢ univ
  map_source' _ hz := ⟨hz, mem_univ _⟩
  map_target' q hq := by
    change (P (TauCeti.BalancedProduct.mk G q.1.out.1 (τ q.1.out.1 • q.2, q.1.out.2))).out.1 ∈ U
    rw [TauCeti.BalancedProduct.mapRight_mk]
    have hq1 : TauCeti.BalancedProduct.mk G q.1.out.1 q.1.out.2 = q.1 := Quotient.out_eq q.1
    change (TauCeti.BalancedProduct.mk G q.1.out.1 q.1.out.2).out.1 ∈ U
    rw [hq1]
    exact hq.1
  left_inv' z hz := by
    induction z using TauCeti.BalancedProduct.ind with
    | h e a =>
      obtain ⟨w, y⟩ := a
      change (P (TauCeti.BalancedProduct.mk G e (w, y))).out.1 ∈ U at hz
      rw [TauCeti.BalancedProduct.mapRight_mk, balancedProduct_mem_out_iff hUs] at hz
      change TauCeti.BalancedProduct.mk G (P (TauCeti.BalancedProduct.mk G e (w, y))).out.1
        (τ (P (TauCeti.BalancedProduct.mk G e (w, y))).out.1 •
          (τ (TauCeti.BalancedProduct.mk G e (w, y)).out.1)⁻¹ •
            (TauCeti.BalancedProduct.mk G e (w, y)).out.2.1,
          (P (TauCeti.BalancedProduct.mk G e (w, y))).out.2) = _
      rw [fib_mk τ hτs hz, TauCeti.BalancedProduct.mapRight_mk, inv_mk τ hτs hz, smul_inv_smul]
  right_inv' q hq := by
    obtain ⟨b, w⟩ := q
    have hb : b.out.1 ∈ U := hq.1
    have hz : TauCeti.BalancedProduct.mk G b.out.1 (τ b.out.1 • w, b.out.2) =
        TauCeti.BalancedProduct.mk G b.out.1 (τ b.out.1 • w, b.out.2) := rfl
    change (P (TauCeti.BalancedProduct.mk G b.out.1 (τ b.out.1 • w, b.out.2)),
      (τ (TauCeti.BalancedProduct.mk G b.out.1 (τ b.out.1 • w, b.out.2)).out.1)⁻¹ •
        (TauCeti.BalancedProduct.mk G b.out.1 (τ b.out.1 • w, b.out.2)).out.2.1) = (b, w)
    rw [fib_mk τ hτs hb, TauCeti.BalancedProduct.mapRight_mk, inv_smul_smul]
    exact Prod.ext (Quotient.out_eq b) rfl
  open_source := (isOpen_base hU hUs).preimage continuous_P
  open_target := (isOpen_base hU hUs).prod isOpen_univ
  continuousOn_toFun := by
    refine continuous_P.continuousOn.prodMk ?_
    rw [isQuotientMap_quotient_mk'.continuousOn_isOpen_iff
      ((isOpen_base hU hUs).preimage continuous_P)]
    have hmaps : MapsTo (fun r : E × (F × Y) => r.1)
        ((Quotient.mk (MulAction.orbitRel G (E × (F × Y)))) ⁻¹'
          (P ⁻¹' {b | b.out.1 ∈ U})) U := by
      rintro ⟨e, w, y⟩ hr
      change (P (TauCeti.BalancedProduct.mk G e (w, y))).out.1 ∈ U at hr
      rwa [TauCeti.BalancedProduct.mapRight_mk, balancedProduct_mem_out_iff hUs] at hr
    refine (((hτ.comp continuous_fst.continuousOn hmaps).inv).smul
      (continuous_snd.fst.continuousOn)).congr fun r hr => ?_
    obtain ⟨e, w, y⟩ := r
    exact fib_mk τ hτs (hmaps hr) w y
  continuousOn_invFun := by
    have hq := (IsOpenQuotientMap.prodMap
      (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := E × Y))
      (IsOpenQuotientMap.id (X := F))).isQuotientMap
    rw [hq.continuousOn_isOpen_iff ((isOpen_base hU hUs).prod isOpen_univ)]
    have hmaps : MapsTo (fun r : (E × Y) × F => r.1.1)
        (Prod.map (Quotient.mk (MulAction.orbitRel G (E × Y))) id ⁻¹'
          ({b : TauCeti.BalancedProduct G E Y | b.out.1 ∈ U} ×ˢ univ)) U := by
      rintro ⟨⟨e, y⟩, w⟩ hr
      exact (balancedProduct_mem_out_iff hUs e y).1 hr.1
    refine (continuous_quot_mk.comp_continuousOn (continuous_fst.fst.continuousOn.prodMk
      (((hτ.comp continuous_fst.fst.continuousOn hmaps).smul continuous_snd.continuousOn).prodMk
        continuous_fst.snd.continuousOn))).congr fun r hr => ?_
    obtain ⟨⟨e, y⟩, w⟩ := r
    exact inv_mk τ hτs (hmaps hr) w y
  baseSet := {b | b.out.1 ∈ U}
  open_baseSet := isOpen_base hU hUs
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

private theorem continuousSMul_torusVectors (ι : Type) (n : ℕ) :
    ContinuousSMul (ι → ℂˣ) (TorusVectors ι n) := by
  refine ⟨continuous_pi fun i => ?_⟩
  change Continuous fun p : (ι → ℂˣ) × (ι → 𝔼[n]) =>
    (⟨((p.1 i : ℂˣ) : ℂ) • (p.2 i).1, _⟩ : 𝔼[n])
  exact Continuous.subtype_mk ((Units.continuous_val.comp
    ((continuous_apply (A := fun _ : ι => ℂˣ) i).comp continuous_fst)).smul
    (continuous_subtypeVal.comp ((continuous_apply (A := fun _ : ι => 𝔼[n]) i).comp
      continuous_snd))) _

/-- The coordinate gauge on the families whose `i`-th vector has nonzero `s i`-th entry. -/
private noncomputable def gauge {ι : Type} {n : ℕ} (s : ι → Fin (n + 1)) (v : TorusVectors ι n) :
    ι → ℂˣ := fun i =>
  letI := Classical.propDecidable ((v i).1 (s i) ≠ 0)
  if h : (v i).1 (s i) ≠ 0 then Units.mk0 _ h else 1

/-- Local trivializations of the projection of the common cover forgetting `E_κ`, with fibre
`E_κ`, around every point of the finite Borel model. -/
@[blueprint "torus_borel_roof_source_trivialization"]
theorem torusBorelRoofSource_exists_trivialization {ι κ Y : Type} [Finite ι]
    [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (n : ℕ) :
    letI : MulAction (ι → ℂˣ) (TorusVectors κ n) := MulAction.compHom _ φ
    ∀ b : TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) Y,
      ∃ e : Bundle.Trivialization (TorusVectors κ n)
        (TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
          (Prod.snd : TorusVectors κ n × Y → Y) (fun _ _ => rfl)), b ∈ e.baseSet := by
  let : MulAction (ι → ℂˣ) (TorusVectors κ n) := MulAction.compHom _ φ
  have := continuousSMul_torusVectors ι n
  have : ContinuousSMul (κ → ℂˣ) (TorusVectors κ n) := continuousSMul_torusVectors κ n
  have : ContinuousSMul (ι → ℂˣ) (TorusVectors κ n) := MulAction.continuousSMul_compHom hφ
  intro b
  have hne : ∀ i, ∃ j, (b.out.1 i).1 j ≠ 0 := fun i => by
    by_contra h
    push Not at h
    exact (b.out.1 i).2 (funext h)
  choose s hs using hne
  let U : Set (TorusVectors ι n) := {v | ∀ i, (v i).1 (s i) ≠ 0}
  have hval : ∀ (t : ι → ℂˣ) (v : TorusVectors ι n) i,
      ((t • v) i).1 (s i) = (t i : ℂ) * (v i).1 (s i) := fun _ _ _ => rfl
  have hU : IsOpen U := by
    have := Fintype.ofFinite ι
    have hUeq : U = ⋂ i, {v : TorusVectors ι n | (v i).1 (s i) ≠ 0} := by
      ext v
      simp only [U, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hUeq]
    refine isOpen_iInter_of_finite fun i => isOpen_ne_fun
      (f := fun v : TorusVectors ι n => (v i).1 (s i)) (g := fun _ => (0 : ℂ)) ?_ continuous_const
    exact (continuous_apply (A := fun _ : Fin (n + 1) => ℂ) (s i)).comp
      (continuous_subtypeVal.comp (continuous_apply (A := fun _ : ι => 𝔼[n]) i))
  have hUs : ∀ (g : ι → ℂˣ) v, v ∈ U → g • v ∈ U := fun g v hv i => by
    rw [hval]
    exact mul_ne_zero (g i).ne_zero (hv i)
  have hgv : ∀ v ∈ U, ∀ i, ((gauge s v i : ℂˣ) : ℂ) = (v i).1 (s i) := fun v hv i => by
    simp only [gauge, dite_eq_left (hv i), Units.val_mk0]
  have hτ : ContinuousOn (gauge s) U := by
    refine continuousOn_pi.2 fun i => ?_
    rw [Units.isEmbedding_val₀.continuousOn_iff]
    refine (((continuous_apply (A := fun _ : Fin (n + 1) => ℂ) (s i)).comp
      (continuous_subtypeVal.comp (continuous_apply (A := fun _ : ι => 𝔼[n]) i))).continuousOn).congr
        fun v hv => ?_
    exact hgv v hv i
  have hτs : ∀ g : ι → ℂˣ, ∀ v ∈ U, gauge s (g • v) = g * gauge s v := fun g v hv => by
    funext i
    apply Units.ext
    rw [hgv _ (hUs g v hv) i, hval, Pi.mul_apply, Units.val_mul, hgv v hv i]
  exact ⟨gaugeTriv U hU hUs (gauge s) hτ hτs, hs⟩

end HodgeAtoms
