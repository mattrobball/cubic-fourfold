module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.quotient_linearization
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.weightSplit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.pullback_transport_apply
import StacksFrontier.AlgebraicGeometry.Spaces.ChartRestrictionReflectsEpi
import StacksFrontier.AlgebraicGeometry.Topologies.ZariskiQuasicoherentSheaf
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry Scheme.Modules
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ[" b "]" => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- Dualizing a locally split short exact sequence of sheaves of modules on a scheme gives a
short exact sequence of internal-Hom duals. -/
theorem shortExact_dual_of_locallySplit {X : Scheme.{0}}
    {A B C : X.Modules} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hSE : (ShortComplex.mk f g w).ShortExact)
    (hsplit : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ r : (SheafOfModules.overFunctor X.ringCatSheaf U).obj B ⟶
        (SheafOfModules.overFunctor X.ringCatSheaf U).obj A,
        (SheafOfModules.overFunctor X.ringCatSheaf U).map f ≫ r = 𝟙 _) :
    ∃ w' : ((pre g).app (𝟙_ X.Modules) : C.dual ⟶ B.dual) ≫
        ((pre f).app (𝟙_ X.Modules) : B.dual ⟶ A.dual) = 0,
      (ShortComplex.mk ((pre g).app (𝟙_ X.Modules)) ((pre f).app (𝟙_ X.Modules)) w').ShortExact := by
  have hw' : (pre g).app (𝟙_ X.Modules) ≫ (pre f).app (𝟙_ X.Modules) = 0 := by
    have hcomp : (pre g).app (𝟙_ X.Modules) ≫ (pre f).app (𝟙_ X.Modules) =
        (pre (f ≫ g)).app (𝟙_ X.Modules) := by
      rw [MonoidalClosed.pre_map]; rfl
    rw [hcomp, w, MonoidalClosed.pre_app_zero]
  have huncurry_zero : ∀ {P Q Z : X.Modules}, uncurry (0 : Q ⟶ (ihom P).obj Z) = 0 := by
    intro P Q Z
    rw [uncurry_eq, MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  have hker : IsLimit (KernelFork.ofι ((pre g).app (𝟙_ X.Modules)) hw') := by
    refine KernelFork.IsLimit.ofι ((pre g).app (𝟙_ X.Modules)) hw'
      (fun {W'} k hk => by
        let hcolim := CokernelCofork.mapIsColimit _ hSE.gIsCokernel (tensorRight W')
        have hzero : (f ▷ W') ≫ uncurry k = 0 := by
          rw [← MonoidalClosed.uncurry_pre_app, hk, huncurry_zero]
        exact curry (CokernelCofork.IsColimit.desc' hcolim (uncurry k) hzero).1)
      (fun {W'} k hk => by
        let hcolim := CokernelCofork.mapIsColimit _ hSE.gIsCokernel (tensorRight W')
        have hzero : (f ▷ W') ≫ uncurry k = 0 := by
          rw [← MonoidalClosed.uncurry_pre_app, hk, huncurry_zero]
        apply uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, uncurry_curry]
        exact (CokernelCofork.IsColimit.desc' hcolim (uncurry k) hzero).2)
      (fun {W'} k hk m hm => by
        let hcolim := CokernelCofork.mapIsColimit _ hSE.gIsCokernel (tensorRight W')
        have hzero : (f ▷ W') ≫ uncurry k = 0 := by
          rw [← MonoidalClosed.uncurry_pre_app, hk, huncurry_zero]
        apply uncurry_injective
        rw [uncurry_curry]
        refine Cofork.IsColimit.hom_ext hcolim ?_
        have h1 : (g ▷ W') ≫ uncurry m = uncurry k := by
          rw [← MonoidalClosed.uncurry_pre_app, hm]
        change (g ▷ W') ≫ uncurry m = _
        rw [h1]
        exact (CokernelCofork.IsColimit.desc' hcolim (uncurry k) hzero).2.symm)
  have hmono : Mono ((pre g).app (𝟙_ X.Modules)) :=
    Limits.mono_of_isLimit_fork hker
  have hex : (ShortComplex.mk ((pre g).app (𝟙_ X.Modules)) ((pre f).app (𝟙_ X.Modules)) hw').Exact :=
    ShortComplex.exact_of_f_is_kernel _ hker
  have hepi : Epi ((pre f).app (𝟙_ X.Modules)) := by
    choose U hUx r hr using hsplit
    have hcov : (Opens.grothendieckTopology X).CoversTop U := by
      rw [Opens.coversTop_iff]
      refine TopologicalSpace.IsOpenCover.mk (TopologicalSpace.Opens.ext ?_)
      rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top, Set.iUnion_eq_univ_iff]
      intro x
      exact ⟨x, hUx x⟩
    refine Stacks.SheafOfModules.EpiMono.epi_of_coversTop_over ((pre f).app (𝟙_ X.Modules)) hcov
      fun x => ?_
    let : MonoidalCategory
        (SheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf X.sheaf).over (U x))) :=
      TauCeti.SheafOfModules.monoidalCategory (X.sheaf.over (U x))
    let : MonoidalClosed
        (SheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf X.sheaf).over (U x))) :=
      TauCeti.SheafOfModules.monoidalClosed (X.sheaf.over (U x))
    let F := SheafOfModules.overFunctor (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) (U x)
    let A' : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := A
    let B' : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := B
    let Z' : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := 𝟙_ X.Modules
    let f' : A' ⟶ B' := f
    let r' : F.obj B' ⟶ F.obj A' := r x
    have hr' : F.map f' ≫ r' = 𝟙 (F.obj A') := hr x
    let cA := (A'.overIhomComparison X.sheaf (U x)).app Z'
    let cB := (B'.overIhomComparison X.sheaf (U x)).app Z'
    have hcomp_sq :
        F.map ((pre f').app Z') ≫ cA = cB ≫ (pre (F.map f')).app (F.obj Z') := by
      apply uncurry_injective
      have hL : uncurry (F.map ((pre f').app Z') ≫ cA) =
          Functor.LaxMonoidal.μ F A' ((ihom B').obj Z') ≫
            F.map (A' ◁ (pre f').app Z' ≫ (ihom.ev A').app Z') := by
        rw [uncurry_natural_left, uncurry_eq, SheafOfModules.overIhomComparison_ev]
        erw [Functor.LaxMonoidal.μ_natural_right_assoc]
        rw [← F.map_comp]
      have hR : uncurry (cB ≫ (pre (F.map f')).app (F.obj Z')) =
          Functor.LaxMonoidal.μ F A' ((ihom B').obj Z') ≫
            F.map (f' ▷ ((ihom B').obj Z') ≫ (ihom.ev B').app Z') := by
        rw [MonoidalClosed.uncurry_pre_app, uncurry_eq, SheafOfModules.overIhomComparison_ev]
        erw [Functor.LaxMonoidal.μ_natural_left_assoc]
        rw [← F.map_comp]
      rw [hL, hR]
      congr 2
      have hpre := MonoidalClosed.uncurry_pre f' Z'
      rw [uncurry_eq] at hpre
      exact hpre
    have hepi_pre : Epi ((pre (F.map f')).app (F.obj Z')) := by
      refine (SplitEpi.mk ((pre r').app (F.obj Z')) ?_).epi
      have h1 : (pre r').app (F.obj Z') ≫ (pre (F.map f')).app (F.obj Z') =
          (pre (F.map f' ≫ r')).app (F.obj Z') := by
        rw [MonoidalClosed.pre_map]; rfl
      rw [h1, hr', MonoidalClosed.pre_id]
      rfl
    have hcA : IsIso cA := inferInstanceAs (IsIso cA)
    have hcB : IsIso cB := inferInstanceAs (IsIso cB)
    have hcomp_epi : Epi (F.map ((pre f').app Z') ≫ cA) := by
      rw [hcomp_sq]
      exact epi_comp cB ((pre (F.map f')).app (F.obj Z'))
    have hfac : (F.map ((pre f').app Z') ≫ cA) ≫ inv cA = F.map ((pre f').app Z') := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have hEpiAll : Epi ((F.map ((pre f').app Z') ≫ cA) ≫ inv cA) :=
      epi_comp (F.map ((pre f').app Z') ≫ cA) (inv cA)
    rw [hfac] at hEpiAll
    exact hEpiAll
  exact ⟨hw', { exact := hex, mono_f := hmono, epi_g := hepi }⟩

/-- For a coherent sheaf with a torus linearization over a trivially acted-on base, a short exact
sequence `0 → A → E → B → 0` where the linearization acts on `A` by character `c₁` and induces
character `c₂ ≠ c₁` on the quotient `B` determines the character weight decomposition of `E`:
all other weight summands vanish, the `c₁`-summand is isomorphic to `A`, and the `c₂`-summand is
isomorphic to `B`. -/
theorem characterWeightSummand_of_shortExact
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R])
    {A E B : X.Modules} (iA : A ⟶ E) (pB : E ⟶ B) (w : iA ≫ pB = 0)
    (hSE : (ShortComplex.mk iA pB w).ShortExact)
    (hB : SheafOfModules.IsCoherent B) (c₁ c₂ : ℤ) (hcc : c₁ ≠ c₂) :
    letI : ModObj (G[R]) (Over.mk p) := ModObj.trivialAction _ _
    let q := (snd (G[R]) (Over.mk p)).left
    let charSec (b : ℤ) : Γ((G[R] ⊗ Over.mk p).left, ⊤) :=
      (fst (G[R]) (Over.mk p)).left.appTop
        ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
          (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv
            (MonoidAlgebra.single (χ[b]) (1 : R)))
    ∀ (L : CoherentLinearizationGeneral (G := G[R]) p E)
      (D : CharacterWeightDecomposition p E L rfl),
      (Scheme.Modules.pullback q).map iA ≫ L.pullbackIso.hom =
        globalSectionsSmul ((Scheme.Modules.pullback q).obj A) (charSec c₁) ≫
          (Scheme.Modules.pullback q).map iA →
      L.pullbackIso.hom ≫ (Scheme.Modules.pullback q).map pB =
        (Scheme.Modules.pullback q).map pB ≫
          globalSectionsSmul ((Scheme.Modules.pullback q).obj B) (charSec c₂) →
      (∀ c ∉ ({c₁, c₂} : Finset ℤ), IsZero (D.summand c).toSheafOfModules) ∧
        Nonempty (A ≅ (D.summand c₁).toSheafOfModules) ∧
        Nonempty (B ≅ (D.summand c₂).toSheafOfModules) := by
  let : ModObj (G[R]) (Over.mk p) := ModObj.trivialAction _ _
  intro q charSec L D hι hπ
  have : Mono iA := hSE.mono_f
  have : Epi pB := hSE.epi_g
  have hcast_mul : ∀ {Y Z : Scheme.{0}} (h : Y = Z) (x y : Γ(Z, ⊤)),
      (h.symm ▸ x : Γ(Y, ⊤)) * (h.symm ▸ y : Γ(Y, ⊤)) = (h.symm ▸ (x * y) : Γ(Y, ⊤)) := by
    rintro Y _ rfl x y; rfl
  have hcast_one : ∀ {Y Z : Scheme.{0}} (h : Y = Z),
      (h.symm ▸ (1 : Γ(Z, ⊤)) : Γ(Y, ⊤)) = (1 : Γ(Y, ⊤)) := by
    rintro Y _ rfl; rfl
  let χG (b : ℤ) : TauCeti.SplitTorus.characterGroup (Fin 1) :=
    Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)
  have hchar_mul : ∀ a b : ℤ, charSec a * charSec b = charSec (a + b) := by
    intro a b
    have hmul : (MonoidAlgebra.single (χG a) (1 : R) : H[R]) * MonoidAlgebra.single (χG b) (1 : R) =
        MonoidAlgebra.single (χG (a + b)) (1 : R) := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
      have hχmul : χG a * χG b = χG (a + b) := by
        change Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) a) *
            Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b) =
          Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (a + b))
        rw [← ofAdd_add, Finsupp.single_add]
      rw [hχmul]
    dsimp only [charSec]
    rw [← map_mul, hcast_mul (TauCeti.DiagonalizableGroup.groupScheme_X_left R _), ← map_mul]
    exact congrArg (fun z : H[R] => (fst (G[R]) (Over.mk p)).left.appTop
      ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv z)) hmul
  have hchar_zero : charSec 0 = 1 := by
    have hone : (MonoidAlgebra.single (χG 0) (1 : R) : H[R]) = 1 := by
      have hχ0 : χG 0 = 1 := by
        change Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (0 : ℤ)) = 1
        rw [Finsupp.single_zero, ofAdd_zero]
      rw [hχ0, ← MonoidAlgebra.one_def]
    have h1 := congrArg (fun z : H[R] => (fst (G[R]) (Over.mk p)).left.appTop
      ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv z)) hone
    rw [map_one, hcast_one (TauCeti.DiagonalizableGroup.groupScheme_X_left R _), map_one] at h1
    exact h1
  let θB : (Scheme.Modules.pullback q).obj B ≅ (Scheme.Modules.pullback q).obj B :=
    { hom := globalSectionsSmul ((Scheme.Modules.pullback q).obj B) (charSec c₂)
      inv := globalSectionsSmul ((Scheme.Modules.pullback q).obj B) (charSec (-c₂))
      hom_inv_id := by
        rw [← globalSectionsSmul_mul, hchar_mul, neg_add_cancel, hchar_zero, globalSectionsSmul_one]
      inv_hom_id := by
        rw [← globalSectionsSmul_mul, hchar_mul, add_neg_cancel, hchar_zero, globalSectionsSmul_one] }
  obtain ⟨LB, _⟩ := CoherentLinearizationGeneral.exists_of_quotient p L pB hB θB hπ.symm
  let DB := CharacterWeightDecomposition.ofLinearization p B LB rfl
  obtain ⟨ρE, κE, hκE1, hκE2, _, hκE4⟩ := D.on_affines
  obtain ⟨ρB, κB, hκB1, _, _, _⟩ := DB.on_affines
  have hχ_inj : Function.Injective
      (fun b : ℤ => (χ[b] : TauCeti.SplitTorus.characterGroup (Fin 1))) := by
    intro a b h
    have h' := Multiplicative.ofAdd.injective h
    simpa using congrArg (fun f : Fin 1 →₀ ℤ => f 0) h'
  let Sc (c : ℤ) : X.Modules := (D.summand c).toSheafOfModules
  let iS (c : ℤ) : Sc c ⟶ E := (D.summand c).ι
  let pS (c : ℤ) : E ⟶ Sc c := D.projection c
  have hiS_pS (c : ℤ) : iS c ≫ pS c = 𝟙 (Sc c) := D.inclusion_projection c
  have hι_proj : ∀ c : ℤ, iA ≫ pS c ≫ iS c = if c = c₁ then iA else 0 := by
    intro c
    apply Stacks.AlgebraicGeometry.Scheme.Modules.hom_ext_of_val_app_affineOpens
    intro U
    ext t
    let Ua : {V : X.Opens // IsAffineOpen V} := ⟨U.1, U.2⟩
    let : X.Over (S[R]) := ⟨p⟩
    let : Module R ((fun V : {V : X.Opens // IsAffineOpen V} => E.val.obj (op V.1)) Ua) :=
      letI : Module Γ(X, U.1) (E.val.obj (op U.1)) := (E.val.obj (op U.1)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U.1)).hom
    let := ρE Ua
    let q' := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
    have hLapp : (Scheme.Modules.Hom.app L.pullbackIso.hom (q' ⁻¹ᵁ U.1)).hom
        (q'.pullbackSections E U.1 ((Scheme.Modules.Hom.app iA U.1).hom t)) =
        ((G[R] ⊗ Over.mk p).left.presheaf.map (TopologicalSpace.Opens.leTop (q' ⁻¹ᵁ U.1)).op)
            (charSec c₁) •
          q'.pullbackSections E U.1 ((Scheme.Modules.Hom.app iA U.1).hom t) := by
      rw [← pullbackSections_map_apply q' iA U.1 t]
      have h1 := congrArg (fun φ => (Scheme.Modules.Hom.app φ (q' ⁻¹ᵁ U.1)).hom
        (q'.pullbackSections A U.1 t)) hι
      change (Scheme.Modules.Hom.app L.pullbackIso.hom (q' ⁻¹ᵁ U.1)).hom
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pullback q').map iA) (q' ⁻¹ᵁ U.1)).hom
          (q'.pullbackSections A U.1 t)) =
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullback q').map iA) (q' ⁻¹ᵁ U.1)).hom
          ((Scheme.Modules.Hom.app (globalSectionsSmul ((Scheme.Modules.pullback q').obj A)
            (charSec c₁)) (q' ⁻¹ᵁ U.1)).hom (q'.pullbackSections A U.1 t)) at h1
      rw [h1, globalSectionsSmul_app]
      change (((Scheme.Modules.pullback q').map iA).val.app (op (q' ⁻¹ᵁ U.1))).hom
        (((G[R] ⊗ Over.mk p).left.presheaf.map (TopologicalSpace.Opens.leTop (q' ⁻¹ᵁ U.1)).op)
          (charSec c₁) • q'.pullbackSections A U.1 t) = _
      exact _root_.map_smul (((Scheme.Modules.pullback q').map iA).val.app (op (q' ⁻¹ᵁ U.1))).hom
        (((G[R] ⊗ Over.mk p).left.presheaf.map (TopologicalSpace.Opens.leTop (q' ⁻¹ᵁ U.1)).op)
          (charSec c₁)) (q'.pullbackSections A U.1 t)
    have hcoact : (ρE Ua).coact ((Scheme.Modules.Hom.app iA U.1).hom t) =
        (show ((fun V : {V : X.Opens // IsAffineOpen V} => E.val.obj (op V.1)) Ua) from
          (Scheme.Modules.Hom.app iA U.1).hom t) ⊗ₜ[R]
            (MonoidAlgebra.single (χ[c₁]) (1 : R) : H[R]) := by
      apply (κE Ua).injective
      rw [hκE2 Ua ((Scheme.Modules.Hom.app iA U.1).hom t)]
      erw [Stacks.Sites.pullbackCongr_refl q']
      change (Scheme.Modules.Hom.app L.pullbackIso.hom (q' ⁻¹ᵁ U.1)).hom
        (q'.pullbackSections E U.1 ((Scheme.Modules.Hom.app iA U.1).hom t)) = _
      rw [hLapp]
      exact (hκE1 Ua ((Scheme.Modules.Hom.app iA U.1).hom t)
        (MonoidAlgebra.single (χ[c₁]) (1 : R))).symm
    have hmem : ((Scheme.Modules.Hom.app iA U.1).hom t :
          ((fun V : {V : X.Opens // IsAffineOpen V} => E.val.obj (op V.1)) Ua)) ∈
        TauCeti.Comodule.weightSpace R (TauCeti.SplitTorus.characterGroup (Fin 1))
          ((fun V : {V : X.Opens // IsAffineOpen V} => E.val.obj (op V.1)) Ua) (χ[c₁]) :=
      (TauCeti.Comodule.mem_weightSpace
        (V := ((fun V : {V : X.Opens // IsAffineOpen V} => E.val.obj (op V.1)) Ua))).mpr hcoact
    change (Scheme.Modules.Hom.app (iS c) U.1).hom
      ((Scheme.Modules.Hom.app (pS c) U.1).hom ((Scheme.Modules.Hom.app iA U.1).hom t)) = _
    rw [hκE4 c Ua ((Scheme.Modules.Hom.app iA U.1).hom t)]
    by_cases hc : c = c₁
    · subst hc
      simp only [↓reduceIte]
      exact TauCeti.Comodule.weightProj_of_mem
        (V := ((fun V : {V : X.Opens // IsAffineOpen V} => E.val.obj (op V.1)) Ua)) hmem
    · simp only [hc, ↓reduceIte]
      have hne : (χ[c] : TauCeti.SplitTorus.characterGroup (Fin 1)) ≠ χ[c₁] :=
        fun h => hc (hχ_inj h)
      exact (TauCeti.Comodule.weightProj_of_mem_of_ne
        (G := TauCeti.SplitTorus.characterGroup (Fin 1))
        (V := ((fun V : {V : X.Opens // IsAffineOpen V} => E.val.obj (op V.1)) Ua)) hne hmem).trans rfl
  have hπ_proj : ∀ c : ℤ, pS c ≫ iS c ≫ pB = if c = c₂ then pB else 0 := by
    intro c
    apply Stacks.AlgebraicGeometry.Scheme.Modules.hom_ext_of_val_app_affineOpens
    intro U
    ext x
    let Ua : {V : X.Opens // IsAffineOpen V} := ⟨U.1, U.2⟩
    let q' := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
    let : X.Over (S[R]) := ⟨p⟩
    let : (G[R] ⊗ Over.mk p).left.Over (S[R]) := ⟨(G[R] ⊗ Over.mk p).hom⟩
    let : Module R ((fun V : {V : X.Opens // IsAffineOpen V} => E.val.obj (op V.1)) Ua) :=
      letI : Module Γ(X, U.1) (E.val.obj (op U.1)) := (E.val.obj (op U.1)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U.1)).hom
    let : Module R ((fun V : {V : X.Opens // IsAffineOpen V} => B.val.obj (op V.1)) Ua) :=
      letI : Module Γ(X, U.1) (B.val.obj (op U.1)) := (B.val.obj (op U.1)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U.1)).hom
    let : Module R ((fun V : {V : X.Opens // IsAffineOpen V} =>
        ((Scheme.Modules.pullback q').obj E).val.obj (op (q' ⁻¹ᵁ V.1))) Ua) :=
      letI : Module Γ((G[R] ⊗ Over.mk p).left, q' ⁻¹ᵁ U.1)
          (((Scheme.Modules.pullback q').obj E).val.obj (op (q' ⁻¹ᵁ U.1))) :=
        (((Scheme.Modules.pullback q').obj E).val.obj (op (q' ⁻¹ᵁ U.1))).isModule
      Module.compHom _
        (((G[R] ⊗ Over.mk p).left.baseRingToStructurePresheaf R).app (op (q' ⁻¹ᵁ U.1))).hom
    let : Module R ((fun V : {V : X.Opens // IsAffineOpen V} =>
        ((Scheme.Modules.pullback q').obj B).val.obj (op (q' ⁻¹ᵁ V.1))) Ua) :=
      letI : Module Γ((G[R] ⊗ Over.mk p).left, q' ⁻¹ᵁ U.1)
          (((Scheme.Modules.pullback q').obj B).val.obj (op (q' ⁻¹ᵁ U.1))) :=
        (((Scheme.Modules.pullback q').obj B).val.obj (op (q' ⁻¹ᵁ U.1))).isModule
      Module.compHom _
        (((G[R] ⊗ Over.mk p).left.baseRingToStructurePresheaf R).app (op (q' ⁻¹ᵁ U.1))).hom
    let := ρE Ua
    let πU : ((fun V : {V : X.Opens // IsAffineOpen V} => E.val.obj (op V.1)) Ua) →ₗ[R]
        ((fun V : {V : X.Opens // IsAffineOpen V} => B.val.obj (op V.1)) Ua) :=
      { toFun := (Scheme.Modules.Hom.app pB U.1).hom
        map_add' := fun a b => map_add (Scheme.Modules.Hom.app pB U.1).hom a b
        map_smul' := fun r a => map_smul (pB.val.app (op U.1)).hom
          (((X.baseRingToStructurePresheaf R).app (op U.1)).hom r) a }
    let qπU : ((fun V : {V : X.Opens // IsAffineOpen V} =>
          ((Scheme.Modules.pullback q').obj E).val.obj (op (q' ⁻¹ᵁ V.1))) Ua) →ₗ[R]
        ((fun V : {V : X.Opens // IsAffineOpen V} =>
          ((Scheme.Modules.pullback q').obj B).val.obj (op (q' ⁻¹ᵁ V.1))) Ua) :=
      { toFun := (Scheme.Modules.Hom.app ((Scheme.Modules.pullback q').map pB) (q' ⁻¹ᵁ U.1)).hom
        map_add' := fun a b =>
          map_add (Scheme.Modules.Hom.app ((Scheme.Modules.pullback q').map pB) (q' ⁻¹ᵁ U.1)).hom a b
        map_smul' := fun r a =>
          map_smul (((Scheme.Modules.pullback q').map pB).val.app (op (q' ⁻¹ᵁ U.1))).hom
            ((((G[R] ⊗ Over.mk p).left.baseRingToStructurePresheaf R).app (op (q' ⁻¹ᵁ U.1))).hom r) a }
    have hnat_κ : qπU.comp (κE Ua).toLinearMap =
        (κB Ua).toLinearMap.comp (πU.rTensor (H[R])) := by
      apply TensorProduct.ext'
      intro m h
      change (((Scheme.Modules.pullback q').map pB).val.app (op (q' ⁻¹ᵁ U.1))).hom
          (κE Ua (m ⊗ₜ[R] h)) =
        κB Ua ((Scheme.Modules.Hom.app pB U.1).hom m ⊗ₜ[R] h)
      rw [hκE1 Ua m h, hκB1 Ua ((Scheme.Modules.Hom.app pB U.1).hom m) h]
      let rsec : Γ((G[R] ⊗ Over.mk p).left, q' ⁻¹ᵁ U.1) :=
        ((G[R] ⊗ Over.mk p).left.presheaf.map (TopologicalSpace.Opens.leTop (q' ⁻¹ᵁ U.1)).op)
          ((fst (G[R]) (Over.mk p)).left.appTop
            ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
                (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
              (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv h))
      have hsmul : (((Scheme.Modules.pullback q').map pB).val.app (op (q' ⁻¹ᵁ U.1))).hom
          (rsec • q'.pullbackSections E U.1 m) =
          rsec • (((Scheme.Modules.pullback q').map pB).val.app (op (q' ⁻¹ᵁ U.1))).hom
            (q'.pullbackSections E U.1 m) :=
        _root_.map_smul (((Scheme.Modules.pullback q').map pB).val.app (op (q' ⁻¹ᵁ U.1))).hom
          rsec (q'.pullbackSections E U.1 m)
      exact hsmul.trans (congrArg (rsec • ·) (pullbackSections_map_apply q' pB U.1 m))
    have hcoact_π : πU.rTensor (H[R]) ((ρE Ua).coact x) =
        πU x ⊗ₜ[R] (MonoidAlgebra.single (χ[c₂]) (1 : R) : H[R]) := by
      apply (κB Ua).injective
      have h1 : κB Ua (πU.rTensor (H[R]) ((ρE Ua).coact x)) =
          qπU (κE Ua ((ρE Ua).coact x)) :=
        (LinearMap.congr_fun hnat_κ ((ρE Ua).coact x)).symm
      rw [h1, hκE2 Ua x]
      erw [Stacks.Sites.pullbackCongr_refl q']
      have h2 := congrArg (fun φ => (Scheme.Modules.Hom.app φ (q' ⁻¹ᵁ U.1)).hom
        (q'.pullbackSections E U.1 x)) hπ
      change (Scheme.Modules.Hom.app ((Scheme.Modules.pullback q').map pB) (q' ⁻¹ᵁ U.1)).hom
          ((Scheme.Modules.Hom.app L.pullbackIso.hom (q' ⁻¹ᵁ U.1)).hom
            (q'.pullbackSections E U.1 x)) =
        (Scheme.Modules.Hom.app (globalSectionsSmul ((Scheme.Modules.pullback q').obj B)
            (charSec c₂)) (q' ⁻¹ᵁ U.1)).hom
          ((Scheme.Modules.Hom.app ((Scheme.Modules.pullback q').map pB) (q' ⁻¹ᵁ U.1)).hom
            (q'.pullbackSections E U.1 x)) at h2
      change (Scheme.Modules.Hom.app ((Scheme.Modules.pullback q').map pB) (q' ⁻¹ᵁ U.1)).hom
          ((Scheme.Modules.Hom.app L.pullbackIso.hom (q' ⁻¹ᵁ U.1)).hom
            (q'.pullbackSections E U.1 x)) = _
      rw [h2, pullbackSections_map_apply q' pB U.1 x, globalSectionsSmul_app]
      exact (hκB1 Ua ((Scheme.Modules.Hom.app pB U.1).hom x)
        (MonoidAlgebra.single (χ[c₂]) (1 : R))).symm
    have hcomp := congrArg
      (LinearMap.tensorComponent (R := R) (TauCeti.Comodule.monoidCoeff R _ (χ[c]))) hcoact_π
    rw [LinearMap.tensorComponent_rTensor, LinearMap.tensorComponent_tmul] at hcomp
    change (Scheme.Modules.Hom.app pB U.1).hom
      ((Scheme.Modules.Hom.app (iS c) U.1).hom ((Scheme.Modules.Hom.app (pS c) U.1).hom x)) = _
    rw [hκE4 c Ua x]
    change πU (TauCeti.Comodule.weightProj R _ _ (χ[c]) x) = _
    rw [TauCeti.Comodule.weightProj_apply, hcomp]
    rw [TauCeti.Comodule.monoidCoeff_apply]
    have hcf : (MonoidAlgebra.single (χG c₂) (1 : R) : H[R]).coeff (χG c) =
        if χG c₂ = χG c then (1 : R) else 0 :=
      Finsupp.single_apply
    change ((MonoidAlgebra.single (χG c₂) (1 : R) : H[R]).coeff (χG c)) • πU x = _
    rw [hcf]
    by_cases hc : c = c₂
    · subst hc
      simp only [↓reduceIte, one_smul]
      rfl
    · have hne : χG c₂ ≠ χG c := fun h => hc (hχ_inj h).symm
      simp only [hne, hc, ↓reduceIte, zero_smul]
      rfl
  have hι_zero : ∀ c : ℤ, c ≠ c₁ → iA ≫ pS c = 0 := by
    intro c hc
    have h := hι_proj c
    simp only [hc, ↓reduceIte] at h
    have hmono_i : Mono (iS c) := (SplitMono.mk (pS c) (hiS_pS c)).mono
    rw [← Category.assoc] at h
    exact (cancel_mono (iS c)).mp (h.trans zero_comp.symm)
  have hπ_zero : ∀ c : ℤ, c ≠ c₂ → iS c ≫ pB = 0 := by
    intro c hc
    have h := hπ_proj c
    simp only [hc, ↓reduceIte] at h
    calc iS c ≫ pB
        = (iS c ≫ pS c) ≫ iS c ≫ pB := by
          rw [hiS_pS c, Category.id_comp]
      _ = iS c ≫ (pS c ≫ iS c ≫ pB) := Category.assoc _ _ _
      _ = iS c ≫ 0 := by rw [h]
      _ = 0 := comp_zero
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hc1 : c ≠ c₁ := fun h => hc (by simp [h])
    have hc2 : c ≠ c₂ := fun h => hc (by simp [h])
    obtain ⟨f, hf⟩ := KernelFork.IsLimit.lift' hSE.fIsKernel (iS c) (hπ_zero c hc2)
    change f ≫ iA = iS c at hf
    have hid : 𝟙 (Sc c) = 0 := by
      calc 𝟙 (Sc c)
          = iS c ≫ pS c := (hiS_pS c).symm
        _ = (f ≫ iA) ≫ pS c := by rw [hf]
        _ = f ≫ (iA ≫ pS c) := Category.assoc _ _ _
        _ = f ≫ 0 := by rw [hι_zero c hc1]
        _ = 0 := comp_zero
    exact (IsZero.iff_id_eq_zero (Sc c)).mpr hid
  · obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' hSE.fIsKernel (iS c₁) (hπ_zero c₁ hcc)
    change g ≫ iA = iS c₁ at hg
    let e₁ : A ≅ Sc c₁ :=
      { hom := iA ≫ pS c₁
        inv := g
        hom_inv_id := by
          apply (cancel_mono iA).mp
          rw [Category.assoc, hg, Category.assoc, hι_proj c₁]
          simp only [↓reduceIte, Category.id_comp]
        inv_hom_id := by
          rw [← Category.assoc, hg, hiS_pS c₁] }
    exact ⟨e₁⟩
  · obtain ⟨f, hf⟩ := CokernelCofork.IsColimit.desc' hSE.gIsCokernel (pS c₂)
      (hι_zero c₂ hcc.symm)
    change pB ≫ f = pS c₂ at hf
    let e₂ : B ≅ Sc c₂ :=
      { hom := f
        inv := iS c₂ ≫ pB
        hom_inv_id := by
          apply (cancel_epi pB).mp
          rw [← Category.assoc, hf, hπ_proj c₂]
          simp only [↓reduceIte, Category.comp_id]
        inv_hom_id := by
          rw [Category.assoc, hf, hiS_pS c₂] }
    exact ⟨e₂⟩

end HodgeAtoms
