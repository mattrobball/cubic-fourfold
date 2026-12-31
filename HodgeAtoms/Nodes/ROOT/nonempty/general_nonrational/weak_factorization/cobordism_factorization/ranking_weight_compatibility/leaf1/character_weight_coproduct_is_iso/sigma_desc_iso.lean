module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import Mathlib.Algebra.Category.ModuleCat.Products
import StacksFrontier.Topology.Sheaves.Modules.StalkAcyclic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedSetsToposInverseImage
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

open AlgebraicGeometry CategoryTheory
open Opposite

public section

namespace HodgeAtoms

/-- A `ℤ`-indexed family of submodules of a module sheaf `E` on a scheme, with projections
splitting the inclusions and killing the other summands, whose inclusions and projections
decompose every section over an affine open as a finite sum, exhibits `E` as their
coproduct. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.sigma_desc_iso"]
theorem sigmaDesc_isIso_of_affine_finite_decomposition {X : Scheme.{0}} (E : X.Modules)
    (W : ℤ → SheafOfModules.Submodule E)
    (P : (b : ℤ) → (E ⟶ (W b).toSheafOfModules))
    (h1 : ∀ b : ℤ, (W b).ι ≫ P b = 𝟙 _)
    (h2 : ∀ b c : ℤ, b ≠ c → (W b).ι ≫ P c = 0)
    (h3 : ∀ (U : X.Opens), IsAffineOpen U → ∀ s : E.val.obj (op U),
      ∃ t : Finset ℤ,
        (∀ b ∉ t, Scheme.Modules.Hom.app (W b).ι U (Scheme.Modules.Hom.app (P b) U s) = 0) ∧
        s = ∑ b ∈ t, Scheme.Modules.Hom.app (W b).ι U (Scheme.Modules.Hom.app (P b) U s)) :
    IsIso (CategoryTheory.Limits.Sigma.desc fun b : ℤ => (W b).ι) := by
  -- Auxiliary module-category statement: split projections with finite
  -- decomposition exhibit a module as a coproduct.
  have hmod : ∀ {R : Type} [Ring R] (M : ℤ → ModuleCat R) (E₀ : ModuleCat R)
      (ι : (b : ℤ) → (M b ⟶ E₀)) (P : (b : ℤ) → (E₀ ⟶ M b)),
      (∀ b : ℤ, ι b ≫ P b = 𝟙 (M b)) →
      (∀ b c : ℤ, b ≠ c → ι b ≫ P c = 0) →
      (∀ e : E₀, ∃ t : Finset ℤ,
        (∀ b ∉ t, ConcreteCategory.hom (P b) e = 0) ∧
        e = ∑ b ∈ t, ConcreteCategory.hom (ι b) (ConcreteCategory.hom (P b) e)) →
      IsIso (CategoryTheory.Limits.Sigma.desc ι) := by
    intro R _ M E₀ ι P hP1 hP2 hfin
    classical
    choose t ht0 htsum using hfin
    -- The "components" function `E₀ → ⨁ b, M b`, before linearity is checked.
    set f : E₀ → DirectSum ℤ (fun b => ↥(M b)) := fun e =>
      ∑ b ∈ t e, DirectSum.of (fun b => ↥(M b)) b (ConcreteCategory.hom (P b) e) with hfdef
    have hfcomp : ∀ (e : E₀) (c : ℤ), f e c = ConcreteCategory.hom (P c) e := by
      intro e c
      rw [hfdef]
      by_cases hc : c ∈ t e
      · rw [DirectSum.sum_apply]
        rw [Finset.sum_eq_single c]
        · exact DirectSum.of_eq_same c _
        · intro b _ hbc
          rw [DirectSum.of_apply]
          simp [hbc]
        · intro hc'
          exact absurd hc hc'
      · rw [ht0 e c hc, DirectSum.sum_apply]
        apply Finset.sum_eq_zero
        intro b hb
        have hbc : b ≠ c := fun h => hc (h ▸ hb)
        rw [DirectSum.of_apply]
        simp [hbc]
    -- The inverse linear map, given by all projections.
    set φ : E₀ →ₗ[R] DirectSum ℤ (fun b => ↥(M b)) :=
      { toFun := f
        map_add' := by
          intro a b
          apply DirectSum.ext
          intro c
          rw [hfcomp (a + b) c, DirectSum.add_apply, hfcomp a c, hfcomp b c, map_add]
        map_smul' := by
          intro r a
          apply DirectSum.ext
          intro c
          simp only [DirectSum.smul_apply, hfcomp, map_smul, RingHom.id_apply] } with hφdef
    have hφ_apply : ∀ (e : E₀) (c : ℤ), φ e c = ConcreteCategory.hom (P c) e := by
      intro e c
      exact hfcomp e c
    -- The forward linear map, given by summing inclusions.
    set ψ : DirectSum ℤ (fun b => ↥(M b)) →ₗ[R] E₀ :=
      DirectSum.toModule R ℤ E₀ (fun b => (ι b).hom) with hψdef
    have hψφ : ψ ∘ₗ φ = LinearMap.id := by
      apply LinearMap.ext
      intro e
      have hφe : φ e = ∑ b ∈ t e, DirectSum.of (fun b => ↥(M b)) b
          (ConcreteCategory.hom (P b) e) := rfl
      have hterm : ∀ b ∈ t e, ψ (DirectSum.of (fun b => ↥(M b)) b
            (ConcreteCategory.hom (P b) e)) =
          ConcreteCategory.hom (ι b) (ConcreteCategory.hom (P b) e) := by
        intro b _
        rw [hψdef, ← DirectSum.lof_eq_of R ℤ (fun b => ↥(M b)), DirectSum.toModule_lof]
      rw [LinearMap.comp_apply, hφe, map_sum, LinearMap.id_apply,
        Finset.sum_congr rfl hterm, ← htsum e]
    have hφψ : φ ∘ₗ ψ = LinearMap.id := by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i y =>
        apply DirectSum.ext
        intro c
        rw [hφ_apply]
        have hψy : ψ (DirectSum.of (fun b => ↥(M b)) i y) =
            ConcreteCategory.hom (ι i) y := by
          rw [hψdef, ← DirectSum.lof_eq_of R ℤ (fun b => ↥(M b)), DirectSum.toModule_lof]
        rw [hψy]
        by_cases hci : c = i
        · subst hci
          rw [DirectSum.of_eq_same]
          have happ : ConcreteCategory.hom (P c) (ConcreteCategory.hom (ι c) y) = y := by
            rw [← ConcreteCategory.comp_apply, hP1 c]
            rfl
          exact happ
        · have hne : c ≠ i := hci
          have hic : i ≠ c := Ne.symm hne
          rw [DirectSum.of_apply]
          simp only [hic, ↓reduceDIte]
          have h0' : ι i ≫ P c = 0 := hP2 i c hic
          have happ : ConcreteCategory.hom (P c) (ConcreteCategory.hom (ι i) y) = 0 := by
            rw [← ConcreteCategory.comp_apply, h0']
            rfl
          exact happ
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy]
    -- Transport back to the categorical coproduct.
    set eIso := ModuleCat.coprodIsoDirectSum M with heIso
    have hdesc : CategoryTheory.Limits.Sigma.desc ι =
        eIso.hom ≫ ModuleCat.ofHom ψ := by
      apply CategoryTheory.Limits.Sigma.hom_ext
      intro b
      rw [CategoryTheory.Limits.Sigma.ι_comp_desc, ← CategoryTheory.Category.assoc,
        heIso, ModuleCat.ι_coprodIsoDirectSum_hom]
      ext y
      simp [hψdef, DirectSum.toModule_lof]
    rw [hdesc]
    have hAB : ModuleCat.ofHom ψ ≫ ModuleCat.ofHom φ = 𝟙 (ModuleCat.of R (DirectSum ℤ (fun b => ↥(M b)))) := by
      rw [← ModuleCat.ofHom_comp]
      rw [show φ ∘ₗ ψ = LinearMap.id from hφψ]
      exact ModuleCat.ofHom_id
    have hBA : ModuleCat.ofHom φ ≫ ModuleCat.ofHom ψ = 𝟙 E₀ := by
      rw [← ModuleCat.ofHom_comp]
      rw [show ψ ∘ₗ φ = LinearMap.id from hψφ]
      exact ModuleCat.ofHom_id
    refine ⟨⟨ModuleCat.ofHom φ ≫ eIso.inv, ?_, ?_⟩⟩
    · rw [CategoryTheory.Category.assoc,
        ← CategoryTheory.Category.assoc (ModuleCat.ofHom ψ) (ModuleCat.ofHom φ) eIso.inv,
        hAB, CategoryTheory.Category.id_comp, eIso.hom_inv_id]
    · rw [CategoryTheory.Category.assoc,
        ← CategoryTheory.Category.assoc eIso.inv eIso.hom (ModuleCat.ofHom ψ),
        eIso.inv_hom_id, CategoryTheory.Category.id_comp, hBA]
  classical
  refine (Stacks.AlgebraicGeometry.SheafOfModules.isIso_iff_forall_isIso_stalkFunctor_map
    X.ringCatSheaf (CategoryTheory.Limits.Sigma.desc fun b : ℤ => (W b).ι)).mpr ?_
  intro x
  set F := Stacks.AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x with hFdef
  -- Stalk maps send germs to germs.
  have hgerm : ∀ {A B : _root_.SheafOfModules X.ringCatSheaf} (φ : A ⟶ B) (U : X.Opens)
      (hx : x ∈ U) (s : A.val.obj (op U)),
      ConcreteCategory.hom (F.map φ)
          (ConcreteCategory.hom (TopCat.Presheaf.germ A.val.presheaf U x hx) s) =
        ConcreteCategory.hom (TopCat.Presheaf.germ B.val.presheaf U x hx)
          (ConcreteCategory.hom (Scheme.Modules.Hom.app φ U) s) := by
    intro A B φ U hx s
    exact Stacks.AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf x φ U hx s
  have h1x : ∀ b : ℤ, F.map (W b).ι ≫ F.map (P b) = 𝟙 (F.obj (W b).toSheafOfModules) := by
    intro b
    calc F.map (W b).ι ≫ F.map (P b) = F.map ((W b).ι ≫ P b) := (F.map_comp _ _).symm
      _ = F.map (𝟙 (W b).toSheafOfModules) := congrArg F.map (h1 b)
      _ = 𝟙 (F.obj (W b).toSheafOfModules) := F.map_id _
  have h2x : ∀ b c : ℤ, b ≠ c → F.map (W b).ι ≫ F.map (P c) = 0 := by
    intro b c hbc
    calc F.map (W b).ι ≫ F.map (P c) = F.map ((W b).ι ≫ P c) := (F.map_comp _ _).symm
      _ = F.map 0 := congrArg F.map (h2 b c hbc)
      _ = 0 := F.map_zero _ _
  -- Finite decomposition at the stalk, from an affine representative.
  have hfinx : ∀ e : F.obj E, ∃ t : Finset ℤ,
      (∀ b ∉ t, ConcreteCategory.hom (F.map (P b)) e = 0) ∧
      e = ∑ b ∈ t, ConcreteCategory.hom (F.map (W b).ι)
        (ConcreteCategory.hom (F.map (P b)) e) := by
    intro e
    obtain ⟨U0, hx0, s0, hs0⟩ := TopCat.Presheaf.exists_germ_eq E.val.presheaf e
    obtain ⟨v, hv, hxV, hVsub⟩ :=
      TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
        (X.isBasis_affineOpens) hx0 U0.isOpen
    obtain ⟨V, hVaff, rfl⟩ := hv
    have hVle : V ≤ U0 := hVsub
    have hxV' : x ∈ V := hxV
    have hVaff' : IsAffineOpen V := hVaff
    set sV := ConcreteCategory.hom (E.val.presheaf.map (homOfLE hVle).op) s0 with hsVdef
    have hger : ConcreteCategory.hom (TopCat.Presheaf.germ E.val.presheaf V x hxV') sV = e :=
      (TopCat.Presheaf.germ_res_apply E.val.presheaf (homOfLE hVle) x hxV' s0).trans hs0
    obtain ⟨t, ht0, htsum⟩ := h3 V hVaff' sV
    have hterm : ∀ b : ℤ,
        ConcreteCategory.hom (F.map (W b).ι)
            (ConcreteCategory.hom (F.map (P b))
              (ConcreteCategory.hom (TopCat.Presheaf.germ E.val.presheaf V x hxV') sV)) =
          ConcreteCategory.hom (TopCat.Presheaf.germ E.val.presheaf V x hxV')
            (ConcreteCategory.hom (Scheme.Modules.Hom.app (W b).ι V)
              (ConcreteCategory.hom (Scheme.Modules.Hom.app (P b) V) sV)) := by
      intro b
      exact (congrArg (ConcreteCategory.hom (F.map (W b).ι))
        (hgerm (P b) V hxV' sV)).trans (hgerm (W b).ι V hxV' _)
    refine ⟨t, ?_, ?_⟩
    · intro b hb
      have hιz : ConcreteCategory.hom (F.map (W b).ι)
          (ConcreteCategory.hom (F.map (P b)) e) = 0 := by
        have step1 : ConcreteCategory.hom (F.map (W b).ι)
              (ConcreteCategory.hom (F.map (P b)) e) =
            ConcreteCategory.hom (F.map (W b).ι)
              (ConcreteCategory.hom (F.map (P b))
                (ConcreteCategory.hom (TopCat.Presheaf.germ E.val.presheaf V x hxV') sV)) := by
          rw [hger]
        exact (step1.trans (hterm b)).trans
          ((congrArg (ConcreteCategory.hom (TopCat.Presheaf.germ E.val.presheaf V x hxV'))
            (ht0 b hb)).trans (map_zero _))
      have hz : ConcreteCategory.hom (F.map (P b))
          (ConcreteCategory.hom (F.map (W b).ι)
            (ConcreteCategory.hom (F.map (P b)) e)) =
          ConcreteCategory.hom (F.map (P b)) e := by
        rw [← ConcreteCategory.comp_apply, h1x b]
        rfl
      rw [hιz, map_zero] at hz
      exact hz.symm
    · exact hger.symm.trans
        ((congrArg (ConcreteCategory.hom (TopCat.Presheaf.germ E.val.presheaf V x hxV')) htsum).trans
          ((map_sum (ConcreteCategory.hom (TopCat.Presheaf.germ E.val.presheaf V x hxV')) _ _).trans
            ((Finset.sum_congr rfl fun b _ => (hterm b).symm).trans (by rw [hger]))))
  have hdescx : IsIso (CategoryTheory.Limits.Sigma.desc
      (fun b : ℤ => F.map (W b).ι)) :=
    hmod (fun b : ℤ => F.obj (W b).toSheafOfModules) (F.obj E)
      (fun b : ℤ => F.map (W b).ι) (fun b : ℤ => F.map (P b)) h1x h2x hfinx
  have heq : (CategoryTheory.Limits.PreservesCoproduct.iso F
        (fun b : ℤ => (W b).toSheafOfModules)).inv ≫
      F.map (CategoryTheory.Limits.Sigma.desc (fun b : ℤ => (W b).ι)) =
      CategoryTheory.Limits.Sigma.desc (fun b : ℤ => F.map (W b).ι) := by
    apply CategoryTheory.Limits.Sigma.hom_ext
    intro b
    set iso := CategoryTheory.Limits.PreservesCoproduct.iso F
      (fun b : ℤ => (W b).toSheafOfModules) with hiso
    have hι : CategoryTheory.Limits.Sigma.ι (fun b : ℤ => F.obj (W b).toSheafOfModules) b ≫
        iso.inv =
        F.map (CategoryTheory.Limits.Sigma.ι (fun b : ℤ => (W b).toSheafOfModules) b) := by
      calc CategoryTheory.Limits.Sigma.ι (fun b : ℤ => F.obj (W b).toSheafOfModules) b ≫ iso.inv
          = (F.map (CategoryTheory.Limits.Sigma.ι
                (fun b : ℤ => (W b).toSheafOfModules) b) ≫ iso.hom) ≫ iso.inv :=
            congrArg (· ≫ iso.inv)
              (Stacks.map_ι_preservesCoproductIso_hom F
                (fun b : ℤ => (W b).toSheafOfModules) b).symm
        _ = F.map (CategoryTheory.Limits.Sigma.ι
              (fun b : ℤ => (W b).toSheafOfModules) b) ≫ (iso.hom ≫ iso.inv) :=
            CategoryTheory.Category.assoc _ _ _
        _ = F.map (CategoryTheory.Limits.Sigma.ι
              (fun b : ℤ => (W b).toSheafOfModules) b) :=
            (congrArg (F.map (CategoryTheory.Limits.Sigma.ι
                (fun b : ℤ => (W b).toSheafOfModules) b) ≫ ·)
              iso.hom_inv_id).trans (CategoryTheory.Category.comp_id _)
    calc CategoryTheory.Limits.Sigma.ι (fun b : ℤ => F.obj (W b).toSheafOfModules) b ≫
          (iso.inv ≫
            F.map (CategoryTheory.Limits.Sigma.desc (fun b : ℤ => (W b).ι)))
        = F.map (CategoryTheory.Limits.Sigma.ι
              (fun b : ℤ => (W b).toSheafOfModules) b) ≫
            F.map (CategoryTheory.Limits.Sigma.desc (fun b : ℤ => (W b).ι)) :=
          (CategoryTheory.Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ F.map (CategoryTheory.Limits.Sigma.desc
              (fun b : ℤ => (W b).ι))) hι)
      _ = F.map (W b).ι :=
          (F.map_comp _ _).symm.trans
            (congrArg F.map (CategoryTheory.Limits.Sigma.ι_comp_desc
              (fun b : ℤ => (W b).ι) b))
      _ = CategoryTheory.Limits.Sigma.ι (fun b : ℤ => F.obj (W b).toSheafOfModules) b ≫
            CategoryTheory.Limits.Sigma.desc (fun b : ℤ => F.map (W b).ι) :=
          (CategoryTheory.Limits.Sigma.ι_comp_desc (fun b : ℤ => F.map (W b).ι) b).symm
  have hcomp : IsIso ((CategoryTheory.Limits.PreservesCoproduct.iso F
        (fun b : ℤ => (W b).toSheafOfModules)).inv ≫
      F.map (CategoryTheory.Limits.Sigma.desc (fun b : ℤ => (W b).ι))) := by
    rw [heq]
    exact hdescx
  exact @CategoryTheory.IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance hcomp

end HodgeAtoms
