module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.compact_support_cap_assembly
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.DirectedUnion
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# Compact-support cap duality passes to increasing open unions

If an oriented manifold `M` is the union of an increasing sequence of open sets `U₀ ⊆ U₁ ⊆ ⋯`, and
the compact-support cap map is bijective on every `U_i` (with the restricted orientation
`TauCeti.HomologicalOrientation.comap`), then it is bijective on `M` (Hatcher, Lemma 3.36 and the
proof of Theorem 3.35: every compact set lies in some `U_i`, so `Hᵖ_c(M) = colim Hᵖ_c(U_i)` and
`H_q(M) = colim H_q(U_i)`). Upstream: compactly supported cohomology of directed unions
(Tau Ceti f6cfa4374, after our pin) with the duality map (PR #33763).

Conventions as in `HodgeAtoms.existsUnique_compactSupportCap`: Tau Ceti singular (co)homology in `ModuleCat ℤ`,
chains with the coefficients `I = ULift ℤ` of Tau Ceti's local orientations, values in an abelian
group `L`; `D` is the compact-support cap map characterised there.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- Let `M` be an `n`-manifold (Hausdorff, charted on `ℝⁿ`) with orientation `o`, `L` an abelian
group, and `U` an increasing sequence of open sets covering `M`. If for every `i` every
compact-support cap map of `U i` (with the orientation `o.comap`) is bijective, then every
compact-support cap map `D : Hᵖ_c(M; L) ⟶ H_q(M; L)` of `M` is bijective. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.increasing_open_union"]
theorem increasingOpenUnionDuality (n : ℕ)
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin n → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (L : ModuleCat.{0} ℤ)
    (U : ℕ → Opens M) (hU : Monotone U) (hcov : ⨆ i, U i = ⊤) :
    let X := TopCat.of M
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let e : I ≅ 𝟙_ (ModuleCat.{0} ℤ) := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    let u : I ⟶ I ⊗ I := TauCeti.integralCoeffComul
    let act : L ⊗ I ⟶ L := (L ◁ e.hom) ≫ (ρ_ L).hom
    have hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    (∀ i : ℕ,
      let oi := o.comap (U i).isOpenEmbedding'
      let Xi := TopCat.of (U i)
      ∀ (p q : ℕ) (h : p + q = n)
        (D : Xi.compactSupportCohomology I ℤ L p ⟶
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj Xi),
        (∀ (A : Compacts Xi) (α : (TopPair.ofSubset (A : Set Xi)ᶜ).singularCohomology I ℤ L p),
          D (TopCat.compactSupportCohomologyι p A α) =
            (TopPair.ofSubset (A : Set Xi)ᶜ).singularCap ℤ u act p q n h α
              (oi.fundamentalClassOn hn A.isCompact)) →
        Function.Bijective D) →
    ∀ (p q : ℕ) (h : p + q = n)
        (D : X.compactSupportCohomology I ℤ L p ⟶
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj X),
        (∀ (A : Compacts X) (α : (TopPair.ofSubset (A : Set X)ᶜ).singularCohomology I ℤ L p),
          D (TopCat.compactSupportCohomologyι p A α) =
            (TopPair.ofSubset (A : Set X)ᶜ).singularCap ℤ u act p q n h α
              (o.fundamentalClassOn hn A.isCompact)) →
        Function.Bijective D := by
  classical
  intro X I e u act hn hlocal p q h D hD
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L
  let C := TopCat.compactSupportCohomologyOpens I ℤ L X p
  let T := Opens.toTopCat X
  let V : ℕ ⥤ Opens X := hU.functor
  choose Dlocal hDlocal using fun i : ℕ ↦
    (existsUnique_compactSupportCap n (U i) ((o.comap (U i).isOpenEmbedding')) L p q h).exists
  have naturality {Y Z : TopCat} [T2Space Y] [ChartedSpace (Fin n → ℝ) Y]
      [T2Space Z] [ChartedSpace (Fin n → ℝ) Z]
      (ω : TauCeti.HomologicalOrientation Z (Fin n → ℝ) n)
      {j : Y ⟶ Z} (hj : Topology.IsOpenEmbedding j)
      (D₁ : Y.compactSupportCohomology I ℤ L p ⟶ H.obj Y)
      (D₂ : Z.compactSupportCohomology I ℤ L p ⟶ H.obj Z)
      (h₁ : ∀ (A : Compacts Y)
        (α : (TopPair.ofSubset (A : Set Y)ᶜ).singularCohomology I ℤ L p),
        D₁ (TopCat.compactSupportCohomologyι (X := Y) (R := I) (k := ℤ) (M := L) p A α) =
          (TopPair.ofSubset (A : Set Y)ᶜ).singularCap ℤ u act p q n h α
            ((ω.comap hj).fundamentalClassOn hn A.isCompact))
      (h₂ : ∀ (A : Compacts Z)
        (α : (TopPair.ofSubset (A : Set Z)ᶜ).singularCohomology I ℤ L p),
        D₂ (TopCat.compactSupportCohomologyι (X := Z) (R := I) (k := ℤ) (M := L) p A α) =
          (TopPair.ofSubset (A : Set Z)ᶜ).singularCap ℤ u act p q n h α
            (ω.fundamentalClassOn hn A.isCompact)) :
      TopCat.compactSupportCohomologyExtend (U := Y) (X := Z)
        (R := I) (k := ℤ) (M := L) (f := j) hj p ≫ D₂ = D₁ ≫ H.map j := by
    refine TopCat.compactSupportCohomology_hom_ext fun A ↦ ?_
    rw [TopCat.compactSupportCohomologyι_comp_extend_assoc hj p A D₂, Iso.inv_comp_eq,
      TopCat.singularCohomologyComplCompactsMapIso_hom (R := I) (k := ℤ) (M := L) hj A p]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    let B := A.map j j.hom.continuous
    let f := TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective A)
    change D₂ (TopCat.compactSupportCohomologyι p B α) =
      H.map j (D₁ (TopCat.compactSupportCohomologyι p A (TopPair.singularCohomologyMap f p α)))
    rw [h₂ B α, h₁ A (TopPair.singularCohomologyMap f p α)]
    have hcap := ConcreteCategory.congr_hom (TopPair.singularCap_naturality
      f ℤ u act p q n h α) ((ω.comap hj).fundamentalClassOn hn A.isCompact)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst] at hcap
    have hμ : TopPair.singularHomologyMap f I n
          ((ω.comap hj).fundamentalClassOn hn A.isCompact) =
        ω.fundamentalClassOn hn B.isCompact := by
      simpa only [TauCeti.localHomologyMap_def, TopCat.ofHom_hom, B, f, Compacts.coe_map] using!
        ω.localHomologyMap_fundamentalClassOn_comap hn (j := j.hom) hj A.isCompact
    exact (congrArg (fun z ↦ (TopPair.ofSubset (B : Set Z)ᶜ).singularCap ℤ u act p q n h α z)
      hμ.symm).trans hcap.symm
  let base : Limits.Cocone (V ⋙ T) :=
    { pt := X
      ι :=
        { app i := Opens.inclusion' (V.obj i)
          naturality i j f := by
            change T.map (V.map f) ≫ Opens.inclusion' (V.obj j) =
              Opens.inclusion' (V.obj i) ≫ 𝟙 X
            rw [Category.comp_id]
            exact Opens.toTopCat_map_comp_inclusion' (V.map f) } }
  let hc := TopCat.isColimitCompactSupportCohomologyOpensCocone
    (R := I) (k := ℤ) (M := L) (X := X) hU hcov p
  have hh : Limits.IsColimit (H.mapCocone base) := by
    refine TauCeti.isColimitMapCoconeSingularHomology L q base ?_ ?_
    · intro i
      exact (Opens.isOpenEmbedding (X := X) (U i)).isEmbedding
    · intro K hK
      obtain ⟨i, hi⟩ := Compacts.exists_subset_of_iSup_eq_top hU.directed_le hcov ⟨K, hK⟩
      exact ⟨i, fun x hx ↦ ⟨⟨x, hi hx⟩, rfl⟩⟩
  let iso : V ⋙ C ≅ (V ⋙ T) ⋙ H := NatIso.ofComponents
    (fun i ↦ by
      have hIso : IsIso (Dlocal i) :=
        (ConcreteCategory.isIso_iff_bijective _).2 (hlocal i p q h _ (hDlocal i))
      exact @asIso _ _ _ _ (Dlocal i) hIso) (by
      intro i j f
      let g : TopCat.of (U i) ⟶ TopCat.of (U j) := T.map (V.map f)
      have hj : Topology.IsOpenEmbedding g := Opens.isOpenEmbedding_toTopCat_map (V.map f)
      have ho : ((o.comap (U j).isOpenEmbedding').comap
          (j := (g : U i → U j)) hj) =
          o.comap (U i).isOpenEmbedding' := by
        rw [TauCeti.HomologicalOrientation.comap_comap]
        rfl
      exact naturality (Y := TopCat.of (U i)) (Z := TopCat.of (U j)) (j := g)
        (o.comap (U j).isOpenEmbedding') hj (Dlocal i) (Dlocal j)
        (by simpa only [ho] using hDlocal i) (hDlocal j))
  let hh' := (Limits.IsColimit.precomposeHomEquiv iso (H.mapCocone base)).symm hh
  have hcompare : (hc.coconePointUniqueUpToIso hh').hom = D := by
    apply hc.hom_ext
    intro i
    exact (hc.comp_coconePointUniqueUpToIso_hom hh' i).trans
      (naturality (Y := TopCat.of (U i)) (Z := TopCat.of M)
        (j := Opens.inclusion' (X := X) (U i)) o (U i).isOpenEmbedding'
        (Dlocal i) D (hDlocal i) hD).symm
  exact hcompare ▸ (ConcreteCategory.isIso_iff_bijective _).1 (Iso.isIso_hom _)

end HodgeAtoms
