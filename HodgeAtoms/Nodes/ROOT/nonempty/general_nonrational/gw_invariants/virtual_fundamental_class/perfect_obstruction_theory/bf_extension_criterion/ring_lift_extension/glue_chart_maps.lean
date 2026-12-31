module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.InheritedTopology.Stack
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import StacksFrontier.CategoryTheory.Sites.Stack.SquareCocone
import StacksFrontier.CategoryTheory.FiberedInGroupoids.CostructuredArrowTerminalPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.fibred_groupoid_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.glue_along_thickening

public section

open CategoryTheory Limits AlgebraicGeometry
open Stacks.CategoryTheory

namespace HodgeAtoms

universe u v₂ u₂

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {p : 𝒳 ⥤ Scheme.{u}}

/-- The base change of a monomorphism is a monomorphism, for a square given as cartesian. -/
private theorem mono_of_isPullback {A B C D : Scheme.{u}} {j : A ⟶ B} {b : A ⟶ C} {e : B ⟶ D}
    {i : C ⟶ D} (hsq : IsPullback j b e i) (hi : Mono i) : Mono j :=
  ⟨fun f g h => hsq.hom_ext h ((cancel_mono i).1 (by
    rw [Category.assoc, Category.assoc, ← hsq.w, ← Category.assoc, h, Category.assoc]))⟩

/-- Morphisms of a stack in groupoids with the same image in the base agree if they agree on an
étale cover. -/
private theorem hom_eq_of_cover
    (hp : Functor.IsStackInGroupoids.{u} p Scheme.fppfTopology) {I : Type u} {r x : 𝒳}
    {s : I → 𝒳} (m : ∀ k, s k ⟶ r)
    (hm : Sieve.ofArrows (fun k => p.obj (s k)) (fun k => p.map (m k)) ∈
      Scheme.fppfTopology (p.obj r)) (φ φ' : r ⟶ x) (h₀ : p.map φ = p.map φ')
    (h : ∀ k, m k ≫ φ = m k ≫ φ') : φ = φ' := by
  obtain ⟨ζ, -, hu⟩ := hp.existsUnique_hom_of_cover (fun k => p.map (m k)) hm
    (fun k l => pullback.fst (p.map (m k)) (p.map (m l)))
    (fun k l => pullback.snd (p.map (m k)) (p.map (m l)))
    (fun k l => IsPullback.of_hasPullback _ _) (p.map φ) (x := r) (z := x) rfl m rfl
    (fun k => m k ≫ φ) (by
      intro k l x₂ r₁ r₂ _ _ h
      rw [← Category.assoc, h, Category.assoc])
  have h1 : p.IsHomLift (p.map φ) φ' := by
    rw [h₀]
    infer_instance
  exact (hu φ ⟨inferInstance, fun _ => rfl⟩).trans (hu φ' ⟨h1, fun k => (h k).symm⟩).symm

variable {x₀ : 𝒳} {T' : Scheme.{u}} {i : p.obj x₀ ⟶ T'} {P : 𝒳 → Prop}

/-- An object `z` over an affine scheme étale over `T'`, with an identification of its restriction
to `T` with a restriction `r` of `x₀`, mapped to a chart `v` by the given extension of the chart
map. -/
private structure IsChartExtension
    (Φ : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (_ : r ⟶ v) (j : p.obj r ⟶ W')
      (e : W' ⟶ T'), IsAffine W' → Etale e → P v → IsPullback j (p.map a) e i → (W' ⟶ p.obj v))
    {r z v : 𝒳} (a : r ⟶ x₀) (α : r ⟶ z) (ψ : z ⟶ v) (e : p.obj z ⟶ T') : Prop where
  affine : IsAffine (p.obj z)
  etale : Etale e
  prop : P v
  isPullback : IsPullback (p.map α) (p.map a) e i
  map_eq : p.map ψ = Φ a (α ≫ ψ) (p.map α) e affine etale prop isPullback

variable
  {Φ : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (_ : r ⟶ v) (j : p.obj r ⟶ W')
    (e : W' ⟶ T'), IsAffine W' → Etale e → P v → IsPullback j (p.map a) e i → (W' ⟶ p.obj v)}
  (hΦ : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (c : r ⟶ v) (j : p.obj r ⟶ W')
    (e : W' ⟶ T') (hA : IsAffine W') (hE : Etale e) (hv : P v)
    (h : IsPullback j (p.map a) e i), j ≫ Φ a c j e hA hE hv h = p.map c)
  (hnat : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (c : r ⟶ v) (j : p.obj r ⟶ W')
    (e : W' ⟶ T') (hA : IsAffine W') (hE : Etale e) (hv : P v)
    (h : IsPullback j (p.map a) e i) ⦃r₁ v₁ : 𝒳⦄ ⦃W₁' : Scheme.{u}⦄ (a₁ : r₁ ⟶ x₀)
    (c₁ : r₁ ⟶ v₁) (j₁ : p.obj r₁ ⟶ W₁') (e₁ : W₁' ⟶ T') (hA₁ : IsAffine W₁') (hE₁ : Etale e₁)
    (hv₁ : P v₁) (h₁ : IsPullback j₁ (p.map a₁) e₁ i) (m : r₁ ⟶ r) (n : v₁ ⟶ v)
    (μ : W₁' ⟶ W'), m ≫ a = a₁ → m ≫ c = c₁ ≫ n → j₁ ≫ μ = p.map m ≫ j → μ ≫ e = e₁ →
      μ ≫ Φ a c j e hA hE hv h = Φ a₁ c₁ j₁ e₁ hA₁ hE₁ hv₁ h₁ ≫ p.map n)

include hΦ hnat in
/-- The identification of two chart extensions over a common affine refinement which maps to a
chart mapping to both charts. -/
private theorem exists_overlap_of_chart (hg : Functor.IsFiberedInGroupoids p)
    {rk zk vk rl zl vl : 𝒳} {ak : rk ⟶ x₀} {αk : rk ⟶ zk} {ψk : zk ⟶ vk} {ek : p.obj zk ⟶ T'}
    {al : rl ⟶ x₀} {αl : rl ⟶ zl} {ψl : zl ⟶ vl} {el : p.obj zl ⟶ T'}
    (K : IsChartExtension Φ ak αk ψk ek) (L : IsChartExtension Φ al αl ψl el)
    {r t : 𝒳} (a : r ⟶ x₀) (n : r ⟶ t) (e : p.obj t ⟶ T')
    (hsq : IsPullback (p.map n) (p.map a) e i) (hA : IsAffine (p.obj t)) (hE : Etale e)
    (mk : r ⟶ rk) (ml : r ⟶ rl) (ρ : t ⟶ zk) (μ : p.obj t ⟶ p.obj zl)
    (hmk : mk ≫ ak = a) (hml : ml ≫ al = a) (hρ : n ≫ ρ = mk ≫ αk) (hρe : p.map ρ ≫ ek = e)
    (hμ : p.map n ≫ μ = p.map ml ≫ p.map αl) (hμe : μ ≫ el = e)
    {v : 𝒳} (hv : P v) (c : r ⟶ v) (nk : v ⟶ vk) (nl : v ⟶ vl)
    (hck : c ≫ nk = mk ≫ αk ≫ ψk) (hcl : c ≫ nl = ml ≫ αl ≫ ψl) :
    ∃ σ : t ⟶ zl, p.map σ = μ ∧ n ≫ σ = ml ≫ αl := by
  let f := Φ a c (p.map n) e hA hE hv hsq
  have hf : p.map n ≫ f = p.map c := hΦ a c (p.map n) e hA hE hv hsq
  have h1 : p.map ρ ≫ p.map ψk = f ≫ p.map nk := by
    rw [K.map_eq]
    exact hnat ak (αk ≫ ψk) (p.map αk) ek K.affine K.etale K.prop K.isPullback a c (p.map n) e hA
      hE hv hsq mk nk (p.map ρ) hmk hck.symm (by rw [← p.map_comp, hρ, p.map_comp]) hρe
  have h2 : μ ≫ p.map ψl = f ≫ p.map nl := by
    rw [L.map_eq]
    exact hnat al (αl ≫ ψl) (p.map αl) el L.affine L.etale L.prop L.isPullback a c (p.map n) e hA
      hE hv hsq ml nl μ hml hcl.symm hμ hμe
  obtain ⟨τ, hτ, hτ'⟩ := exists_fill hg nk (ρ ≫ ψk) f (by rw [p.map_comp, h1])
  obtain ⟨σ, hσ, hσ'⟩ := exists_fill hg ψl (τ ≫ nl) μ (by rw [p.map_comp, hτ, h2])
  have hnτ : n ≫ τ = c := hom_ext_of_comp hg nk (by rw [p.map_comp, hτ, hf])
    (by rw [Category.assoc, hτ', ← Category.assoc, hρ, Category.assoc, hck])
  exact ⟨σ, hσ, hom_ext_of_comp hg ψl (by rw [p.map_comp, hσ, hμ, p.map_comp])
    (by rw [Category.assoc, hσ', ← Category.assoc, hnτ, hcl, Category.assoc])⟩

include hΦ hnat in
/-- The identification of two chart extensions over a common refinement, as in
`exists_overlap_of_chart`, without the assumption that the refinement maps to a chart. -/
private theorem exists_overlap (hp : Functor.IsStackInGroupoids.{u} p Scheme.fppfTopology)
    [IsClosedImmersion i] (hi : IsNilpotent (Scheme.Hom.ker i))
    (hfaith : ∀ ⦃r₀ r x : 𝒳⦄ (n : r₀ ⟶ r) (m₁ m₂ : r ⟶ x), Surjective (p.map n) →
      p.map m₁ = p.map m₂ → n ≫ m₁ = n ≫ m₂ → m₁ = m₂)
    (hov : ∀ ⦃r v₁ v₂ : 𝒳⦄ (c₁ : r ⟶ v₁) (c₂ : r ⟶ v₂), P v₁ → P v₂ → ∀ y : p.obj r,
      ∃ (s v : 𝒳) (m : s ⟶ r) (c : s ⟶ v) (n₁ : v ⟶ v₁) (n₂ : v ⟶ v₂), P v ∧
        IsAffine (p.obj s) ∧ Etale (p.map m) ∧ y ∈ Set.range (p.map m) ∧
        c ≫ n₁ = m ≫ c₁ ∧ c ≫ n₂ = m ≫ c₂)
    {rk zk vk rl zl vl : 𝒳} {ak : rk ⟶ x₀} {αk : rk ⟶ zk} {ψk : zk ⟶ vk} {ek : p.obj zk ⟶ T'}
    {al : rl ⟶ x₀} {αl : rl ⟶ zl} {ψl : zl ⟶ vl} {el : p.obj zl ⟶ T'}
    (K : IsChartExtension Φ ak αk ψk ek) (L : IsChartExtension Φ al αl ψl el)
    {r t : 𝒳} (a : r ⟶ x₀) (n : r ⟶ t) (e : p.obj t ⟶ T')
    (hsq : IsPullback (p.map n) (p.map a) e i) (hE : Etale e)
    (mk : r ⟶ rk) (ml : r ⟶ rl) (ρ : t ⟶ zk) (μ : p.obj t ⟶ p.obj zl)
    (hmk : mk ≫ ak = a) (hml : ml ≫ al = a) (hρ : n ≫ ρ = mk ≫ αk) (hρe : p.map ρ ≫ ek = e)
    (hμ : p.map n ≫ μ = p.map ml ≫ p.map αl) (hμe : μ ≫ el = e) :
    ∃ σ : t ⟶ zl, p.map σ = μ ∧ n ≫ σ = ml ≫ αl := by
  have hg := hp.isFiberedInGroupoids
  have hisurj : Surjective i := surjective_of_isNilpotent_ker i hi
  have hnsurj : Surjective (p.map n) :=
    MorphismProperty.of_isPullback (P := @Surjective) hsq.flip hisurj
  have hnclosed : IsClosedImmersion (p.map n) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq.flip inferInstance
  have hainj : Function.Injective (p.map n) := (p.map n).isClosedEmbedding.injective
  have hnmono : Mono (p.map n) := mono_of_isPullback hsq inferInstance
  have haE : Etale (p.map a) := MorphismProperty.of_isPullback (P := @Etale) hsq hE
  have step : ∀ y : p.obj t, ∃ (s t₁ : 𝒳) (m : s ⟶ r) (ρ₁ : t₁ ⟶ t) (n₁ : s ⟶ t₁)
      (σ₁ : t₁ ⟶ zl), Etale (p.map m) ∧ Etale (p.map ρ₁) ∧
        (∀ x : p.obj r, p.map n x = y → x ∈ Set.range (p.map m)) ∧
        y ∈ Set.range (p.map ρ₁) ∧ n₁ ≫ ρ₁ = m ≫ n ∧
        IsPullback (p.map n₁) (p.map (m ≫ a)) (p.map ρ₁ ≫ e) i ∧
        p.map σ₁ = p.map ρ₁ ≫ μ ∧ n₁ ≫ σ₁ = m ≫ ml ≫ αl := by
    intro y
    obtain ⟨y₀, hy₀⟩ := hnsurj.surj y
    obtain ⟨s, v, m, c, nk, nl, hv, hA, hEm, hy, h1, h2⟩ :=
      hov (mk ≫ αk ≫ ψk) (ml ≫ αl ≫ ψl) K.prop L.prop y₀
    have hEma : Etale (p.map (m ≫ a)) := by
      rw [p.map_comp]
      infer_instance
    obtain ⟨W', e₁, j₁, hA', hE', hsq₁⟩ :=
      exists_affine_etale_thickening i hi (p.map (m ≫ a)) hEma hA
    obtain ⟨μ₁, hμ₁, hμ₁e⟩ := exists_etale_thickening_map hi hE' hE hsq₁ hsq (p.map m)
      (p.map_comp m a).symm
    obtain ⟨t₁, rfl, ρ₁, hρ₁⟩ := hg.exists_lift_eqToHom t μ₁
    rw [eqToHom_refl, Category.id_comp] at hρ₁
    subst hρ₁
    subst hμ₁e
    obtain ⟨n₁, hn₁, hn₁'⟩ := exists_fill hg ρ₁ (m ≫ n) j₁ (by rw [hμ₁, p.map_comp])
    subst hn₁
    obtain ⟨σ₁, hσ₁, hσ₁'⟩ := exists_overlap_of_chart hΦ hnat hg K L (m ≫ a) n₁
      (p.map ρ₁ ≫ e) hsq₁ hA' hE' (m ≫ mk) (m ≫ ml) (ρ₁ ≫ ρ) (p.map ρ₁ ≫ μ)
      (by rw [Category.assoc, hmk]) (by rw [Category.assoc, hml])
      (by rw [← Category.assoc, hn₁', Category.assoc, hρ, Category.assoc])
      (by rw [p.map_comp, Category.assoc, hρe])
      (by rw [← Category.assoc, ← p.map_comp, hn₁', p.map_comp, Category.assoc, hμ, p.map_comp,
        Category.assoc])
      (by rw [Category.assoc, hμe]) hv c nk nl (by rw [h1, Category.assoc])
      (by rw [h2, Category.assoc])
    refine ⟨s, t₁, m, ρ₁, n₁, σ₁, hEm, ?_, ?_, ?_, hn₁', hsq₁, hσ₁, ?_⟩
    · exact MorphismProperty.of_postcomp (W := @Etale) (p.map ρ₁) e hE hE'
    · intro x hx
      rwa [hainj (hx.trans hy₀.symm)]
    · obtain ⟨w, hw⟩ := hy
      refine ⟨p.map n₁ w, ?_⟩
      rw [← hy₀, ← hw, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← p.map_comp,
        ← p.map_comp, hn₁']
    · rw [hσ₁', Category.assoc]
  choose s t₁ m ρ₁ n₁ σ₁ hmE hρ₁E hmr hyr hnρ hsq₁ hσ₁ hσ₁' using step
  have hcov := ofArrows_mem_fppfTopology_of_etale (fun y => p.map (ρ₁ y)) hρ₁E
    (fun y => ⟨y, hyr y⟩)
  have hlift : ∀ y, p.IsHomLift (p.map (ρ₁ y) ≫ μ) (σ₁ y) := by
    intro y
    rw [← hσ₁]
    infer_instance
  -- the local identifications agree on overlaps
  have hagree : ∀ (y y' : p.obj t) (x₂ : 𝒳) (r₁ : x₂ ⟶ t₁ y) (r₂ : x₂ ⟶ t₁ y'),
      r₁ ≫ ρ₁ y = r₂ ≫ ρ₁ y' → r₁ ≫ σ₁ y = r₂ ≫ σ₁ y' := by
    intro y y' x₂ r₁ r₂ h
    obtain ⟨x₃, hx₃, q, hq⟩ := hg.exists_lift_eqToHom x₂
      (pullback.snd i (p.map (r₁ ≫ ρ₁ y) ≫ e))
    have hqs : Surjective (p.map q) := by
      rw [hq]
      infer_instance
    have key : ∀ (y₁ : p.obj t) (r' : x₂ ⟶ t₁ y₁), r' ≫ ρ₁ y₁ = r₁ ≫ ρ₁ y →
        ∃ w : x₃ ⟶ s y₁, w ≫ n₁ y₁ = q ≫ r' := by
      intro y₁ r' hr'
      have hw : p.map (q ≫ r') ≫ p.map (ρ₁ y₁) ≫ e =
          (eqToHom hx₃ ≫ pullback.fst i (p.map (r₁ ≫ ρ₁ y) ≫ e)) ≫ i := by
        rw [Category.assoc, pullback.condition, ← Category.assoc (eqToHom hx₃), ← hq,
          p.map_comp q r', Category.assoc, ← Category.assoc (p.map r'), ← p.map_comp, hr']
      obtain ⟨w, -, hw'⟩ := exists_fill hg (n₁ y₁) (q ≫ r') ((hsq₁ y₁).lift _ _ hw)
        ((hsq₁ y₁).lift_fst _ _ hw)
      exact ⟨w, hw'⟩
    obtain ⟨w, hw⟩ := key y r₁ rfl
    obtain ⟨w', hw'⟩ := key y' r₂ h.symm
    have hwn : (w ≫ m y) ≫ n = (w' ≫ m y') ≫ n := by
      rw [Category.assoc, Category.assoc, ← hnρ, ← hnρ, ← Category.assoc, ← Category.assoc, hw, hw',
        Category.assoc, Category.assoc, h]
    have hwm : w ≫ m y = w' ≫ m y' := by
      refine hom_ext_of_comp hg n ((cancel_mono (p.map n)).1 ?_) hwn
      rw [← p.map_comp, ← p.map_comp, hwn]
    refine hfaith q _ _ hqs ?_ ?_
    · rw [p.map_comp, p.map_comp, hσ₁, hσ₁, ← Category.assoc, ← Category.assoc, ← p.map_comp,
        ← p.map_comp, h]
    · rw [← Category.assoc, ← Category.assoc, ← hw, ← hw', Category.assoc, Category.assoc, hσ₁',
        hσ₁', ← Category.assoc w, hwm, Category.assoc]
  obtain ⟨σ, ⟨hσ, hσ'⟩, -⟩ := hp.existsUnique_hom_of_cover (fun y => p.map (ρ₁ y)) hcov
    (fun k l => pullback.fst (p.map (ρ₁ k)) (p.map (ρ₁ l)))
    (fun k l => pullback.snd (p.map (ρ₁ k)) (p.map (ρ₁ l)))
    (fun k l => IsPullback.of_hasPullback _ _) μ (x := t) (z := zl) rfl ρ₁ rfl σ₁
    (fun k l x₂ r₁ r₂ _ _ h => hagree k l x₂ r₁ r₂ h)
  have hσμ : p.map σ = μ := by simpa using CategoryTheory.IsHomLift.fac' p μ σ
  refine ⟨σ, hσμ, hom_eq_of_cover hp m ?_ _ _ ?_ ?_⟩
  · exact ofArrows_mem_fppfTopology_of_etale (fun y => p.map (m y)) hmE
      (fun x => ⟨p.map n x, hmr _ x rfl⟩)
  · rw [p.map_comp, hσμ, hμ, p.map_comp]
  · intro y
    rw [← Category.assoc, ← hnρ, Category.assoc, hσ', hσ₁']

include hΦ in
/-- Every point of `T'` lies in the image of an étale chart extension. -/
private theorem exists_chartExtension (hg : Functor.IsFiberedInGroupoids p)
    [IsClosedImmersion i] (hi : IsNilpotent (Scheme.Hom.ker i))
    (hloc : ∀ y : p.obj x₀, ∃ (r v : 𝒳) (a : r ⟶ x₀) (_ : r ⟶ v), P v ∧
      IsAffine (p.obj r) ∧ Etale (p.map a) ∧ y ∈ Set.range (p.map a)) (y : T') :
    ∃ (r z v : 𝒳) (a : r ⟶ x₀) (α : r ⟶ z) (ψ : z ⟶ v) (e : p.obj z ⟶ T'),
      IsChartExtension Φ a α ψ e ∧ y ∈ Set.range e := by
  obtain ⟨y₀, hy₀⟩ := (surjective_of_isNilpotent_ker i hi).surj y
  obtain ⟨r, v, a, c, hv, hA, hE, w, hw⟩ := hloc y₀
  obtain ⟨W', e, j, hA', hE', hsq⟩ := exists_affine_etale_thickening i hi (p.map a) hE hA
  obtain ⟨z, rfl, ψ, hψ⟩ := hg.exists_lift_eqToHom v (Φ a c j e hA' hE' hv hsq)
  rw [eqToHom_refl, Category.id_comp] at hψ
  obtain ⟨α, hα, hαψ⟩ := exists_fill hg ψ c j (by rw [hψ, hΦ])
  subst hα
  subst hαψ
  refine ⟨r, z, v, a, α, ψ, e, ⟨hA', hE', hv, hsq, hψ⟩, p.map α w, ?_⟩
  rw [← Scheme.Hom.comp_apply, hsq.w, Scheme.Hom.comp_apply, hw, hy₀]

include hΦ hnat in
/-- The restrictions of two chart extensions to the fibre product of their bases are identified,
compatibly with the identifications of their restrictions to `T`. -/
private theorem exists_overlap_restriction
    (hp : Functor.IsStackInGroupoids.{u} p Scheme.fppfTopology)
    [IsClosedImmersion i] (hi : IsNilpotent (Scheme.Hom.ker i))
    (hfaith : ∀ ⦃r₀ r x : 𝒳⦄ (n : r₀ ⟶ r) (m₁ m₂ : r ⟶ x), Surjective (p.map n) →
      p.map m₁ = p.map m₂ → n ≫ m₁ = n ≫ m₂ → m₁ = m₂)
    (hov : ∀ ⦃r v₁ v₂ : 𝒳⦄ (c₁ : r ⟶ v₁) (c₂ : r ⟶ v₂), P v₁ → P v₂ → ∀ y : p.obj r,
      ∃ (s v : 𝒳) (m : s ⟶ r) (c : s ⟶ v) (n₁ : v ⟶ v₁) (n₂ : v ⟶ v₂), P v ∧
        IsAffine (p.obj s) ∧ Etale (p.map m) ∧ y ∈ Set.range (p.map m) ∧
        c ≫ n₁ = m ≫ c₁ ∧ c ≫ n₂ = m ≫ c₂)
    {rk zk vk rl zl vl : 𝒳} {ak : rk ⟶ x₀} {αk : rk ⟶ zk} {ψk : zk ⟶ vk} {ek : p.obj zk ⟶ T'}
    {al : rl ⟶ x₀} {αl : rl ⟶ zl} {ψl : zl ⟶ vl} {el : p.obj zl ⟶ T'}
    (K : IsChartExtension Φ ak αk ψk ek) (L : IsChartExtension Φ al αl ψl el) :
    ∃ (r t : 𝒳) (a : r ⟶ x₀) (n : r ⟶ t) (mk : r ⟶ rk) (ml : r ⟶ rl) (ρ : t ⟶ zk) (σ : t ⟶ zl),
      IsPullback (p.map n) (p.map a) (p.map ρ ≫ ek) i ∧ mk ≫ ak = a ∧ ml ≫ al = a ∧
      n ≫ ρ = mk ≫ αk ∧ n ≫ σ = ml ≫ αl ∧
      p.IsHomLift (pullback.fst ek el) ρ ∧ p.IsHomLift (pullback.snd ek el) σ := by
  have hg := hp.isFiberedInGroupoids
  obtain ⟨t, ht, ρ, hρ⟩ := hg.exists_lift_eqToHom zk (pullback.fst ek el)
  obtain ⟨r, hr, a, ha⟩ := hg.exists_lift_eqToHom x₀ (pullback.snd (p.map ρ ≫ ek) i)
  let J : p.obj r ⟶ p.obj t := eqToHom hr ≫ pullback.fst (p.map ρ ≫ ek) i
  let μ : p.obj t ⟶ p.obj zl := eqToHom ht ≫ pullback.snd ek el
  have hw : J ≫ p.map ρ ≫ ek = p.map a ≫ i := by
    rw [ha, Category.assoc, Category.assoc, pullback.condition]
  have hsq : IsPullback J (p.map a) (p.map ρ ≫ ek) i :=
    IsPullback.of_iso_pullback ⟨hw⟩ (eqToIso hr) rfl ha.symm
  have hμ : μ ≫ el = p.map ρ ≫ ek := by
    rw [hρ, Category.assoc, Category.assoc, pullback.condition]
  have hKE := K.etale
  have hLE := L.etale
  have hE : Etale (p.map ρ ≫ ek) := by
    rw [hρ]
    infer_instance
  have hwk : (J ≫ p.map ρ) ≫ ek = p.map a ≫ i := by rw [Category.assoc, hw]
  have hwl : (J ≫ μ) ≫ el = p.map a ≫ i := by rw [Category.assoc, hμ, hw]
  obtain ⟨mk, hmk, hmk'⟩ := exists_fill hg ak a (K.isPullback.lift _ _ hwk)
    (K.isPullback.lift_snd _ _ hwk)
  obtain ⟨ml, hml, hml'⟩ := exists_fill hg al a (L.isPullback.lift _ _ hwl)
    (L.isPullback.lift_snd _ _ hwl)
  obtain ⟨n, hn, hn'⟩ := exists_fill hg ρ (mk ≫ αk) J
    (by rw [p.map_comp, hmk, K.isPullback.lift_fst])
  obtain ⟨σ, hσ, hσ'⟩ := exists_overlap hΦ hnat hp hi hfaith hov K L a n (p.map ρ ≫ ek)
    (by rw [hn]; exact hsq) hE mk ml ρ μ hmk' hml' hn' rfl
    (by rw [hn, hml, L.isPullback.lift_fst]) hμ
  exact ⟨r, t, a, n, mk, ml, ρ, σ, by rw [hn]; exact hsq, hmk', hml', hn', hσ',
    isHomLift_of_map_eq ρ _ ht hρ, isHomLift_of_map_eq σ _ ht hσ⟩

/-- Extension of an object `x₀` of a stack in groupoids over schemes, with base `T`, along a closed
immersion `i : T ⟶ T'` with nilpotent ideal, from compatible extensions of its chart maps. The
charts are the objects satisfying `P`. Suppose that `x₀` and all overlaps of charts are covered by
charts (`hloc`, `hov`), that morphisms are determined after a surjective base change (`hfaith`), and
that for every affine `W'` étale over `T'`, with restriction `W` to `T`, every morphism from `x₀|W`
to a chart `v` has its map `W ⟶ p v` extended to a map `W' ⟶ p v`, naturally (`Φ`, `hΦ`, `hnat`).
Then `x₀` extends to an object over `T'` whose chart maps are the given extensions. -/
theorem exists_extension_of_chart_maps
    (hp : Functor.IsStackInGroupoids.{u} p Scheme.fppfTopology)
    {x₀ : 𝒳} {T' : Scheme.{u}} (i : p.obj x₀ ⟶ T') [IsClosedImmersion i]
    (hi : IsNilpotent (Scheme.Hom.ker i))
    (hfaith : ∀ ⦃r₀ r x : 𝒳⦄ (n : r₀ ⟶ r) (m₁ m₂ : r ⟶ x), Surjective (p.map n) →
      p.map m₁ = p.map m₂ → n ≫ m₁ = n ≫ m₂ → m₁ = m₂)
    (P : 𝒳 → Prop)
    (hloc : ∀ y : p.obj x₀, ∃ (r v : 𝒳) (a : r ⟶ x₀) (_ : r ⟶ v), P v ∧
      IsAffine (p.obj r) ∧ Etale (p.map a) ∧ y ∈ Set.range (p.map a))
    (hov : ∀ ⦃r v₁ v₂ : 𝒳⦄ (c₁ : r ⟶ v₁) (c₂ : r ⟶ v₂), P v₁ → P v₂ → ∀ y : p.obj r,
      ∃ (s v : 𝒳) (m : s ⟶ r) (c : s ⟶ v) (n₁ : v ⟶ v₁) (n₂ : v ⟶ v₂), P v ∧
        IsAffine (p.obj s) ∧ Etale (p.map m) ∧ y ∈ Set.range (p.map m) ∧
        c ≫ n₁ = m ≫ c₁ ∧ c ≫ n₂ = m ≫ c₂)
    (Φ : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (_ : r ⟶ v) (j : p.obj r ⟶ W')
      (e : W' ⟶ T'), IsAffine W' → Etale e → P v → IsPullback j (p.map a) e i → (W' ⟶ p.obj v))
    (hΦ : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (c : r ⟶ v) (j : p.obj r ⟶ W')
      (e : W' ⟶ T') (hA : IsAffine W') (hE : Etale e) (hv : P v)
      (h : IsPullback j (p.map a) e i), j ≫ Φ a c j e hA hE hv h = p.map c)
    (hnat : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (c : r ⟶ v) (j : p.obj r ⟶ W')
      (e : W' ⟶ T') (hA : IsAffine W') (hE : Etale e) (hv : P v)
      (h : IsPullback j (p.map a) e i) ⦃r₁ v₁ : 𝒳⦄ ⦃W₁' : Scheme.{u}⦄ (a₁ : r₁ ⟶ x₀)
      (c₁ : r₁ ⟶ v₁) (j₁ : p.obj r₁ ⟶ W₁') (e₁ : W₁' ⟶ T') (hA₁ : IsAffine W₁')
      (hE₁ : Etale e₁) (hv₁ : P v₁) (h₁ : IsPullback j₁ (p.map a₁) e₁ i) (m : r₁ ⟶ r)
      (n : v₁ ⟶ v) (μ : W₁' ⟶ W'), m ≫ a = a₁ → m ≫ c = c₁ ≫ n → j₁ ≫ μ = p.map m ≫ j →
      μ ≫ e = e₁ →
        μ ≫ Φ a c j e hA hE hv h = Φ a₁ c₁ j₁ e₁ hA₁ hE₁ hv₁ h₁ ≫ p.map n) :
    ∃ (x : 𝒳) (ξ : x₀ ⟶ x), p.obj x = T' ∧ p.IsHomLift i ξ ∧
      ∀ y : T', ∃ (r z v : 𝒳) (a : r ⟶ x₀) (α : r ⟶ z) (ψ : z ⟶ v) (ζ : z ⟶ x)
        (e : p.obj z ⟶ T') (hA : IsAffine (p.obj z)) (hE : Etale e) (hv : P v)
        (h : IsPullback (p.map α) (p.map a) e i), y ∈ Set.range e ∧ p.IsHomLift e ζ ∧
          a ≫ ξ = α ≫ ζ ∧ p.map ψ = Φ a (α ≫ ψ) (p.map α) e hA hE hv h := by
  have hg := hp.isFiberedInGroupoids
  have hisurj : Surjective i := surjective_of_isNilpotent_ker i hi
  choose r z v a α ψ e K hy using exists_chartExtension (Φ := Φ) hΦ hg hi hloc
  choose r' t a' n mk ml ρ σ hsq hmk hml hnρ hnσ hρ hσ using fun k l =>
    exists_overlap_restriction hΦ hnat hp hi hfaith hov (K k) (K l)
  -- restrictions of `x₀` to the fibre products chosen by the library
  have hres : ∀ k, ∃ (z₀ : 𝒳) (b : z₀ ⟶ x₀) (w : z₀ ⟶ r k), w ≫ a k = b ∧
      p.IsHomLift (pullback.fst i (e k)) b ∧ p.IsHomLift (pullback.snd i (e k)) (w ≫ α k) := by
    intro k
    obtain ⟨z₀, hz₀, b, hb⟩ := hg.exists_lift_eqToHom x₀ (pullback.fst i (e k))
    have hw : (eqToHom hz₀ ≫ pullback.snd i (e k)) ≫ e k = p.map b ≫ i := by
      rw [hb, Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨w, hw₁, hw₂⟩ := exists_fill hg (a k) b ((K k).isPullback.lift _ _ hw)
      ((K k).isPullback.lift_snd _ _ hw)
    refine ⟨z₀, b, w, hw₂, isHomLift_of_map_eq b _ hz₀ hb, isHomLift_of_map_eq _ _ hz₀ ?_⟩
    rw [p.map_comp, hw₁, (K k).isPullback.lift_fst]
  choose z₀ b w hwb hb hwα using hres
  obtain ⟨x, ζ, ξ, hx, hζ, hξ, hbξ, -⟩ := exists_glue_along_of_local hp i
    (by
      intro W₀ W X j g h hW f r₀ r x n m₁ m₂ hn h₁ h₂ heq
      have hjs : Surjective j := MorphismProperty.of_isPullback (P := @Surjective) hW.flip hisurj
      refine hfaith n m₁ m₂ ?_ ?_ heq
      · rw [CategoryTheory.IsHomLift.fac' p j n]
        infer_instance
      · rw [CategoryTheory.IsHomLift.fac' p f m₁, CategoryTheory.IsHomLift.fac' p f m₂])
    e (ofArrows_mem_fppfTopology_of_etale e (fun k => (K k).etale) (fun y => ⟨y, hy y⟩))
    (x₀ := x₀) rfl (z := z) (z₀ := z₀) (fun _ => rfl) (fun k => w k ≫ α k) b hwα hb ρ σ hρ hσ
    (by
      intro k l W₀ f r₀ m u₁ u₂ hu₁ hu₂ h₁ h₂
      have hαmono : ∀ k, Mono (p.map (α k)) := fun k =>
        mono_of_isPullback (K k).isPullback inferInstance
      have hwz : p.map m ≫ p.map (ρ k l) ≫ e k = p.map (u₁ ≫ b k) ≫ i := by
        rw [← Category.assoc, ← p.map_comp, ← h₁, ← hwb k, p.map_comp, p.map_comp, p.map_comp,
          p.map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          (K k).isPullback.w]
      obtain ⟨q, -, hq⟩ := exists_fill hg (n k l) m ((hsq k l).lift _ _ hwz)
        ((hsq k l).lift_fst _ _ hwz)
      have e₁ : (u₁ ≫ w k) ≫ α k = (q ≫ mk k l) ≫ α k := by
        rw [Category.assoc, h₁, ← hq, Category.assoc, hnρ, Category.assoc]
      have e₂ : (u₂ ≫ w l) ≫ α l = (q ≫ ml k l) ≫ α l := by
        rw [Category.assoc, h₂, ← hq, Category.assoc, hnσ, Category.assoc]
      have e₁' : u₁ ≫ w k = q ≫ mk k l := by
        refine hom_ext_of_comp hg (α k) ((cancel_mono (p.map (α k))).1 ?_) e₁
        rw [← p.map_comp, ← p.map_comp, e₁]
      have e₂' : u₂ ≫ w l = q ≫ ml k l := by
        refine hom_ext_of_comp hg (α l) ((cancel_mono (p.map (α l))).1 ?_) e₂
        rw [← p.map_comp, ← p.map_comp, e₂]
      rw [← hwb k, ← hwb l, ← Category.assoc, ← Category.assoc, e₁', e₂', Category.assoc,
        Category.assoc, hmk, hml])
  refine ⟨x, ξ, hx, hξ, fun y => ⟨r y, z y, v y, a y, α y, ψ y, ζ y, e y, (K y).affine,
    (K y).etale, (K y).prop, (K y).isPullback, hy y, hζ y, ?_, (K y).map_eq⟩⟩
  -- descend the compatibility from the chosen fibre product to `r y`
  have hiso : ∃ w' : r y ⟶ z₀ y, w' ≫ w y = 𝟙 _ := by
    have hw := (K y).isPullback.w
    have hz₀ : p.obj (z₀ y) = pullback i (e y) :=
      CategoryTheory.IsHomLift.domain_eq p (pullback.fst i (e y)) (b y)
    have hbm : p.map (b y) = eqToHom hz₀ ≫ pullback.fst i (e y) := by
      simpa using CategoryTheory.IsHomLift.fac' p (pullback.fst i (e y)) (b y)
    obtain ⟨w', hw₁, hw'⟩ := exists_fill hg (b y) (a y)
      (pullback.lift (p.map (a y)) (p.map (α y)) hw.symm ≫ eqToHom hz₀.symm)
      (by rw [hbm]; simp)
    refine ⟨w', ?_⟩
    have hmono : Mono (p.map (α y)) := mono_of_isPullback (K y).isPullback inferInstance
    refine hom_ext_of_comp hg (a y) ?_ (by rw [Category.assoc, hwb, hw', Category.id_comp])
    have hwm : p.map (w y ≫ α y) = eqToHom hz₀ ≫ pullback.snd i (e y) := by
      have h1 := hwα y
      simpa using CategoryTheory.IsHomLift.fac' p (pullback.snd i (e y)) (w y ≫ α y)
    refine (K y).isPullback.hom_ext ?_ ?_
    · rw [← p.map_comp, Category.assoc, p.map_comp, hw₁, hwm, p.map_id, Category.id_comp,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, pullback.lift_snd]
    · rw [← p.map_comp, ← p.map_comp, Category.assoc, hwb, hw', Category.id_comp]
  obtain ⟨w', hw'⟩ := hiso
  calc a y ≫ ξ = (w' ≫ w y) ≫ a y ≫ ξ := by rw [hw', Category.id_comp]
    _ = w' ≫ b y ≫ ξ := by rw [← hwb y]; simp only [Category.assoc]
    _ = w' ≫ (w y ≫ α y) ≫ ζ y := by rw [hbξ]
    _ = (w' ≫ w y) ≫ α y ≫ ζ y := by simp only [Category.assoc]
    _ = α y ≫ ζ y := by rw [hw', Category.id_comp]

end HodgeAtoms
