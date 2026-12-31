module
/-
  Leray comparison of the Čech and sheaf connecting maps for an arbitrary
  short exact sequence of abelian sheaves whose Čech complexes are short exact.

  This is step (3) of board message #104860 (trace sign, projective-space half):
  TauCeti's comparison `homologyCechComplexIsoH` intertwines the connecting maps
  `Sheaf.H.δ` of sheaves and the connecting maps of their Čech complexes, with
  sign `+`. The proof compares the given short exact sequence with the chosen
  injective cokernel sequence of its first term using `homOfInjective`, applies
  TauCeti's `δ_comp_homologyCechComplexIsoH_succ_hom` to that injective
  sequence, and uses naturality of both the Čech connecting map and the Leray
  comparison.
-/

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.Sheaves.Leray.Basic
import TauCeti.CategoryTheory.Limits.Lattice

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti.CategoryTheory

namespace HodgeAtoms

universe u

/-- An injective abelian sheaf has no positive cohomology over any open of the
topological space. -/
theorem subsingleton_sheafH_succ_of_injective
    {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective F]
    (n : ℕ) (W : Opens X) :
    Subsingleton (F.H' (n + 1) W) := by
  rw [TauCeti.CategoryTheory.sheafH'_eq]
  refine subsingleton_of_forall_eq 0 fun e => ?_
  exact CategoryTheory.Abelian.Ext.eq_zero_of_injective e

/-- If a sheaf satisfies Leray's vanishing condition on a cover, then the
cokernel of its chosen injective embedding satisfies the same condition. -/
theorem leray_cokernel_injective
    {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hF : ∀ s : Finset ι, s.Nonempty → ∀ k,
      Subsingleton (F.H' (k + 1) (s.inf U))) :
    ∀ s : Finset ι, s.Nonempty → ∀ k,
      Subsingleton ((cokernel (Injective.ι F)).H' (k + 1) (s.inf U)) := by
  intro s hs k
  exact CategoryTheory.Sheaf.H'.subsingleton_X₃
    (TauCeti.injectiveCokernelSequence_shortExact F) (s.inf U) (k + 1)
    (subsingleton_sheafH_succ_of_injective (Injective.under F) k (s.inf U))
    (hF s hs (k + 1))

/-- For a short exact sequence of abelian sheaves whose Čech complexes form a
short exact sequence, the Leray comparison intertwines the Čech connecting map
with the sheaf-cohomology connecting map. Both signs are `+`. -/
theorem delta_comp_homologyCechComplexIsoH
    {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X} (hU : ⨆ i, U i = ⊤)
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hS : S.ShortExact)
    (hC : (S.map (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      cechComplexFunctor U)).ShortExact)
    (hF : ∀ s : Finset ι, s.Nonempty → ∀ k,
      Subsingleton (S.X₁.H' (k + 1) (s.inf U)))
    (hQ : ∀ s : Finset ι, s.Nonempty → ∀ k,
      Subsingleton (S.X₃.H' (k + 1) (s.inf U)))
    (n : ℕ) :
    hC.δ n (n + 1) rfl ≫
        (TauCeti.Topology.homologyCechComplexIsoH U hU S.X₁ hF (n + 1)).hom =
      (TauCeti.Topology.homologyCechComplexIsoH U hU S.X₃ hQ n).hom ≫
        AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hS n (n + 1) rfl) := by
  classical
  let J := Opens.grothendieckTopology X
  let C : Sheaf J AddCommGrpCat.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
    sheafToPresheaf J AddCommGrpCat.{u} ⋙ cechComplexFunctor U
  change (S.map C).ShortExact at hC
  let T : ShortComplex (Sheaf J AddCommGrpCat.{u}) :=
    TauCeti.injectiveCokernelSequence S.X₁
  have hT : T.ShortExact := TauCeti.injectiveCokernelSequence_shortExact S.X₁
  let φ : S ⟶ T := hS.homOfInjective (T := T) (𝟙 S.X₁)
  have hφ1 : φ.τ₁ = 𝟙 S.X₁ :=
    CategoryTheory.ShortComplex.ShortExact.homOfInjective_τ₁ hS
      (T := T) (𝟙 S.X₁)
  have hF_prod : ∀ (m : ℕ) (a : Fin (m + 1) → ι),
      Subsingleton (S.X₁.H' 1 (∏ᶜ fun j ↦ U (a j))) := by
    intro m a
    exact CompleteLattice.finite_product_of_forall_finset_inf
      (p := fun W ↦ Subsingleton (S.X₁.H' 1 W)) U (fun s hs ↦ hF s hs 0) a
  have hTC : (T.map C).ShortExact :=
    TauCeti.CategoryTheory.cechInjectiveCokernelSequence_shortExact
      (J := J) (U := U) (F := S.X₁) hF_prod
  have hQinj : ∀ s : Finset ι, s.Nonempty → ∀ k,
      Subsingleton ((cokernel (Injective.ι S.X₁)).H' (k + 1) (s.inf U)) :=
    leray_cokernel_injective U S.X₁ hF
  have hdelta_inj := TauCeti.Topology.δ_comp_homologyCechComplexIsoH_succ_hom
    U hU S.X₁ hF hQinj hTC n
  let φC : S.map C ⟶ T.map C := C.mapShortComplex.map φ
  have hφC1 : φC.τ₁ = 𝟙 (S.map C).X₁ := by
    change C.map φ.τ₁ = 𝟙 (C.obj S.X₁)
    rw [hφ1]
    exact C.map_id S.X₁
  have hstep1 : hC.δ n (n + 1) rfl =
      HomologicalComplex.homologyMap φC.τ₃ n ≫ hTC.δ n (n + 1) rfl := by
    have hδC := HomologicalComplex.HomologySequence.δ_naturality
      (φ := φC) (hS₁ := hC) (hS₂ := hTC) n (n + 1) rfl
    rw [hφC1, HomologicalComplex.homologyMap_id] at hδC
    simpa using hδC
  have hφC3 : φC.τ₃ = (cechComplexFunctor U).map (φ.τ₃).hom := by
    rfl
  have hnatL := TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom
    U hU hQ hQinj (φ.τ₃) n
  rw [← hφC3] at hnatL
  have hδH : AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map φ.τ₃ n) ≫
      AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hT n (n + 1) rfl) =
      AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hS n (n + 1) rfl) := by
    ext x
    simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom,
      AddMonoidHom.coe_comp, Function.comp_apply]
    have hnat := CategoryTheory.Sheaf.H.δ_naturality (h₁ := hS) (h₂ := hT)
      (f := φ) (n₀ := n) (n₁ := n + 1) (h := rfl) x
    simpa [hφ1] using hnat
  calc
    hC.δ n (n + 1) rfl ≫
        (TauCeti.Topology.homologyCechComplexIsoH U hU S.X₁ hF (n + 1)).hom
        = (HomologicalComplex.homologyMap φC.τ₃ n ≫ hTC.δ n (n + 1) rfl) ≫
            (TauCeti.Topology.homologyCechComplexIsoH U hU S.X₁ hF (n + 1)).hom := by
          rw [hstep1]
    _ = HomologicalComplex.homologyMap φC.τ₃ n ≫
          (hTC.δ n (n + 1) rfl ≫
            (TauCeti.Topology.homologyCechComplexIsoH U hU S.X₁ hF (n + 1)).hom) := by
          rw [Category.assoc]
    _ = HomologicalComplex.homologyMap φC.τ₃ n ≫
          ((TauCeti.Topology.homologyCechComplexIsoH U hU
              (cokernel (Injective.ι S.X₁)) hQinj n).hom ≫
            AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hT n (n + 1) rfl)) := by
          rw [hdelta_inj]
    _ = (HomologicalComplex.homologyMap φC.τ₃ n ≫
          (TauCeti.Topology.homologyCechComplexIsoH U hU
            (cokernel (Injective.ι S.X₁)) hQinj n).hom) ≫
          AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hT n (n + 1) rfl) := by
          rw [Category.assoc]
    _ = ((TauCeti.Topology.homologyCechComplexIsoH U hU S.X₃ hQ n).hom ≫
          AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map φ.τ₃ n)) ≫
          AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hT n (n + 1) rfl) := by
          rw [hnatL]
    _ = (TauCeti.Topology.homologyCechComplexIsoH U hU S.X₃ hQ n).hom ≫
          (AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map φ.τ₃ n) ≫
            AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hT n (n + 1) rfl)) := by
          rw [Category.assoc]
    _ = (TauCeti.Topology.homologyCechComplexIsoH U hU S.X₃ hQ n).hom ≫
          AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hS n (n + 1) rfl) := by
          rw [hδH]

end HodgeAtoms
