module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.splitting_sum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.represented_class
import HodgeAtoms.Nodes.«def».qrr_flow.grr.homology
import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_space
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_exists
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_commute
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_virtual
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_formula
import HodgeAtoms.Nodes.«def».qrr_flow.commute_psi
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- Stable genus-zero Riemann--Roch with a distinguished output. -/
theorem qrrFlowGRRStableChow (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses F.over.hom) (β : H₂(F))
    (hβ : β ∈ (representedStableMapHomologyClasses_finite F d).toFinset)
    (stable : β ≠ 0 ∨ 3 ≤ n+1)
    (σ : ∀ i : Fin (n+1), ForgettingMarkedSection F (n+1) β stable i)
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (t : ℕ) (ht : 0 < t)
    (sp : Finset (effectiveNumericalCurveClasses F.over.hom ×
      effectiveNumericalCurveClasses F.over.hom))
    (hsp : ∀ x, x ∈ sp ↔ x.1 + x.2 = d) :
    let N := stableMapDMRealization F (n+1) β
    let hN := stableMapDMRealization_dm F (n+1) β
    let hM := stableMapDMRealization_dm F (n+2) β
    let g := (actualStabilizationStableRange F (n+1) β stable).2.val.2.1
    ∀ (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 1)
      (hs : ∀ i, IsProperMorphismDMStacks hN hM (σ i).hom)
      (hp : IsProperMorphismDMStacks hM hN g),
    ∃ Z : H₂(F) → H₂(F) → Finset (Fin n) → ℕ → ℕ → ℕ → CH[N],
      (∀ dd ∈ sp, ∀ δ ∈ (representedStableMapHomologyClasses_finite F dd.1).toFinset,
        ∀ δ₂ ∈ (representedStableMapHomologyClasses_finite F dd.2).toFinset,
        δ + δ₂ = β → ∀ I : Finset (Fin n), (δ ≠ 0 ∨ 3 ≤ I.card+1) →
        (δ₂ ≠ 0 ∨ 3 ≤ Iᶜ.card+2) → ∀ l a c, qrrFlowGRRBoundaryCycle F β δ δ₂ I E r hr l a c (Z δ δ₂ I l a c)) ∧
      ∀ b : Fin (n+1) → ℕ,
      let P := ((List.finRange (n+1)).map fun i => stableMapPsiPowerTotal F (n+1) β i (b i)).prod
      let L := stableMapIndexChernCharacterTotal (n+1) β
          ((normalChartEtaleModule F.scheme).obj V.obj)
          (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F.scheme V) t
      P (L (virtualFundamentalClass F (n+1) β).classes) =
      ∑ z : Fin (t+2),
        let j := z.val
        let l := t + 1 - j
        if l ≤ TopologicalSpace.dim F.over.left then
          (bernoulli j / (j.factorial : ℚ)) •
            (qrrFlowGRRMarkingCycle F (n+1) β stable σ E r hr b j l flat pure hs hp +
              ∑ dd ∈ sp, ∑ m ∈ Finset.range (j-1), (-1 : ℤ)^m • ∑ I : Finset (Fin n),
                ∑ δ ∈ (representedStableMapHomologyClasses_finite F dd.1).toFinset,
                ∑ δ₂ ∈ (representedStableMapHomologyClasses_finite F dd.2).toFinset,
                  if δ + δ₂ = β ∧ (δ ≠ 0 ∨ 3 ≤ I.card+1) ∧ (δ₂ ≠ 0 ∨ 3 ≤ Iᶜ.card+2)
                  then P (Z δ δ₂ I l m (j-2-m)) else 0)
        else 0 := by
  intro N hN hM g flat pure hs hp
  obtain ⟨A, m, j, hA, hj⟩ := qrrFlowGRRAmbient_exists F
  have := hj
  let u : H₂(F) → H₂(A) :=
    fun x => IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) x
  have hu : ∀ x y, u (x + y) = u x + u y := fun x y => map_add _ x y
  obtain ⟨S, hS⟩ := qrrFlowGRRAmbient_splittings A m hA (u β)
  have hβ' : β ∈ representedStableMapHomologyClasses F.over d := by simpa using hβ
  let R : effectiveNumericalCurveClasses F.over.hom → Finset H₂(F) :=
    fun c => (representedStableMapHomologyClasses_finite F c).toFinset
  have hR : ∀ c x, x ∈ R c ↔ x ∈ representedStableMapHomologyClasses F.over c :=
    fun c x => Set.Finite.mem_toFinset _
  let p : Finset (Fin n) → H₂(F) → H₂(F) → Prop := fun I x y =>
    x + y = β ∧ (x ≠ 0 ∨ 3 ≤ I.card+1) ∧ (y ≠ 0 ∨ 3 ≤ Iᶜ.card+2)
  let v : H₂(F) × H₂(F) → H₂(A) × H₂(A) := fun x => (u x.1, u x.2)
  let ok : Finset (Fin n) → H₂(A) × H₂(A) → Prop := fun I k =>
    k.1 + k.2 = u β ∧ (k.1 ≠ 0 ∨ 3 ≤ I.card+1) ∧ (k.2 ≠ 0 ∨ 3 ≤ Iᶜ.card+2)
  have hok : ∀ I x y c c', x ∈ R c → y ∈ R c' → p I x y → ok I (u x, u y) := by
    intro I x y c c' hx hy h
    refine ⟨?_, h.2.1.imp_left ?_, h.2.2.imp_left ?_⟩
    · rw [← h.1, hu]
    · exact (qrrFlowGRRRepresented_push F A j c x ((hR _ _).1 hx)).2
    · exact (qrrFlowGRRRepresented_push F A j c' y ((hR _ _).1 hy)).2
  let T : Finset (Fin n) → H₂(A) × H₂(A) → Finset (H₂(F) × H₂(F)) := fun I k =>
    (sp.biUnion fun a => R a.1 ×ˢ R a.2).filter fun x => v x = k ∧ p I x.1 x.2
  have hT : ∀ I k x, x ∈ T I k ↔
      v x = k ∧ p I x.1 x.2 ∧ ∃ a ∈ sp, x.1 ∈ R a.1 ∧ x.2 ∈ R a.2 := by
    intro I k x
    simp only [T, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product]
    tauto
  let D : ∀ (I : Finset (Fin n)) (x : H₂(A) × H₂(A)), x.1 + x.2 = u β →
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) → (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) →
        QrrFlowGRRNodeDatum F A j n β stable I x.1 x.2 := fun I x h h₁ h₂ =>
    (qrrFlowGRRNodeDatum_nonempty F A m hA j n β stable I x.1 x.2 h h₁ h₂).some
  have hvirt : ∀ (I : Finset (Fin n)) (k : H₂(A) × H₂(A)) (h : ok I k),
      ∃ y : H₂(F) × H₂(F) → ℕ → ℕ → ℕ → CH[N],
        (∀ x ∈ T I k, ∀ l a c, qrrFlowGRRBoundaryCycle F β x.1 x.2 I E r hr l a c (y x l a c)) ∧
        ∀ l a c, (D I k h.1 h.2.1 h.2.2).term E r hr flat pure l a c
          (virtualFundamentalClass F (n+1) β).classes = ∑ x ∈ T I k, y x l a c := by
    intro I k h
    refine qrrFlowGRRNodeTerm_virtual F A m hA j n β stable I k.1 k.2 _ E r hr flat pure _ ?_
    intro x
    rw [hT]
    constructor
    · rintro ⟨h1, h2, a, _, h3, h4⟩
      exact ⟨h2.1, congrArg Prod.fst h1, congrArg Prod.snd h1, h2.2.1, h2.2.2,
        ⟨_, (hR _ _).1 h3⟩, ⟨_, (hR _ _).1 h4⟩⟩
    · rintro ⟨h1, h2, h3, h4, h5, ⟨c, hc⟩, ⟨c', hc'⟩⟩
      refine ⟨Prod.ext h2 h3, ⟨h1, h4, h5⟩, (c, c'), (hsp _).2 ?_, (hR _ _).2 hc, (hR _ _).2 hc'⟩
      exact qrrFlowGRRRepresentedAdd F c c' d x.1 x.2 hc hc' (h1 ▸ hβ')
  have huniq : ∀ a ∈ sp, ∀ b ∈ sp, ∀ x : H₂(F) × H₂(F), x.1 ∈ R a.1 → x.2 ∈ R a.2 →
      x.1 ∈ R b.1 → x.2 ∈ R b.2 → a = b := by
    intro a _ b _ x h1 h2 h3 h4
    exact Prod.ext
      (qrrFlowGRRRepresented_unique F _ _ x.1 ((hR _ _).1 h1) ((hR _ _).1 h3))
      (qrrFlowGRRRepresented_unique F _ _ x.2 ((hR _ _).1 h2) ((hR _ _).1 h4))
  have hmaps : ∀ I, ∀ a ∈ sp, ∀ x : H₂(F) × H₂(F), x.1 ∈ R a.1 → x.2 ∈ R a.2 →
      p I x.1 x.2 → v x ∈ S := by
    intro I a _ x h1 h2 h
    refine (hS _).2 ⟨(hok I _ _ _ _ h1 h2 h).1, ?_, ?_⟩
    · exact (qrrFlowGRRRepresented_push F A j _ _ ((hR _ _).1 h1)).1
    · exact (qrrFlowGRRRepresented_push F A j _ _ ((hR _ _).1 h2)).1
  choose y hy₁ hy₂ using hvirt
  let Z : H₂(F) → H₂(F) → Finset (Fin n) → ℕ → ℕ → ℕ → CH[N] := fun x x' I l a c =>
    if h : ok I (u x, u x') then y I (u x, u x') h (x, x') l a c else 0
  refine ⟨Z, ?_, ?_⟩
  · intro dd hdd δ hδ δ₂ hδ₂ h I h₁ h₂ l a c
    have hp' : p I δ δ₂ := ⟨h, h₁, h₂⟩
    have hk := hok I δ δ₂ _ _ hδ hδ₂ hp'
    have hz : Z δ δ₂ I l a c = y I (u δ, u δ₂) hk (δ, δ₂) l a c := dite_eq_left hk
    rw [hz]
    exact hy₁ I _ hk (δ, δ₂) ((hT _ _ _).2 ⟨rfl, hp', dd, hdd, hδ, hδ₂⟩) l a c
  · intro b P L
    have hPL : Commute L P := by
      refine Commute.list_prod_right _ _ fun w hw => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hw
      exact stableMapIndexChernCharacterTotal_commute_psi F (n+1) β V t i (b i)
    have hswap : P (L (virtualFundamentalClass F (n+1) β).classes) =
        L (P (virtualFundamentalClass F (n+1) β).classes) :=
      (LinearMap.congr_fun hPL.eq _).symm
    rw [hswap]
    refine (qrrFlowGRRNodalFormula F A m hA j n β stable σ V E r hr hV e t ht S hS D flat pure
      hs hp b).trans ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    refine if_congr Iff.rfl ?_ rfl
    refine congrArg _ (congrArg _ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.smul_sum]
    refine congrArg _ ?_
    rw [Finset.sum_comm (s := sp)]
    refine Finset.sum_congr rfl fun I _ => ?_
    refine qrrFlowGRRSplittingOperators P (virtualFundamentalClass F (n+1) β).classes sp R S v
      (p I) (T I) huniq (hmaps I) (hT I) (ok I) (fun _ _ x h1 h2 h => hok I _ _ _ _ h1 h2 h)
      (fun k h => (D I k h.1 h.2.1 h.2.2).term E r hr flat pure (t + 1 - z.val) q (z.val - 2 - q))
      (fun k h => ?_) (fun k h x => y I k h x (t + 1 - z.val) q (z.val - 2 - q))
      (fun k h => hy₂ I k h _ _ _) (fun x x' => Z x x' I (t + 1 - z.val) q (z.val - 2 - q))
      (fun x x' h => dite_eq_left h)
    refine Commute.list_prod_right _ _ fun w hw => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hw
    exact qrrFlowGRRNodeTerm_commute _ E r hr flat pure _ _ _ i (b i)

end HodgeAtoms
