module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Oka.Algebra.Category.Grp.Sheaf.LocallySurjective

@[expose] public section

open Bundle CategoryTheory TopologicalSpace Opposite TauCeti Module AlgebraicTopology.Singular
open HodgeAtoms.SheafSingular
open scoped Manifold ContDiff Topology

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The sheaf of continuous complex-valued functions on `X` as a sheaf of commutative rings. -/
private noncomputable def contComplexRingSheaf (X : Type) [TopologicalSpace X] :
    TopCat.Sheaf CommRingCat.{0} (TopCat.of X) where
  obj :=
    { obj := fun U => CommRingCat.of C(↥U.unop, ℂ)
      map := fun h => CommRingCat.ofHom
        { toFun := fun f => f.comp ⟨Set.inclusion (leOfHom h.unop), continuous_inclusion _⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property := by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)]
    refine (TopCat.Presheaf.isSheaf_iso_iff ?_).mpr
      (TopCat.subsheafToTypes ((TopCat.of X).continuousLocal ℂ)).property
    exact NatIso.ofComponents
      (fun U => Equiv.toIso
        { toFun := fun f => ⟨f.toFun, f.continuous_toFun⟩
          invFun := fun f => ⟨f.1, f.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      (fun _ => rfl)

/-- The sheaf of continuous complex-valued functions on `X` as a sheaf of abelian groups. -/
private noncomputable def contComplexAddSheaf (X : Type) [TopologicalSpace X] :
    TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X) where
  obj :=
    { obj := fun U => AddCommGrpCat.of C(↥U.unop, ℂ)
      map := fun h => AddCommGrpCat.ofHom
        { toFun := fun f => f.comp ⟨Set.inclusion (leOfHom h.unop), continuous_inclusion _⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property := by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)]
    refine (TopCat.Presheaf.isSheaf_iso_iff ?_).mpr
      (TopCat.subsheafToTypes ((TopCat.of X).continuousLocal ℂ)).property
    exact NatIso.ofComponents
      (fun U => Equiv.toIso
        { toFun := fun f => ⟨f.toFun, f.continuous_toFun⟩
          invFun := fun f => ⟨f.1, f.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      (fun _ => rfl)

/-- The canonical inclusion `ℤ_X ⟶ C_X` of the constant integer sheaf into continuous
complex-valued functions on `X`. -/
private noncomputable def contIntegerInclusion (X : Type) [TopologicalSpace X] :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat).obj
      (AddCommGrpCat.of ℤ) ⟶ contComplexAddSheaf X :=
  let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of X))) := Limits.terminalIsTerminal
  let adj := constantSheafAdj (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat hT
  (adj.homEquiv (AddCommGrpCat.of ℤ) (contComplexAddSheaf X)).symm
    (AddCommGrpCat.ofHom
      { toFun := fun k => (ContinuousMap.const _ (k : ℂ) : C(↥(⊤_ (Opens (TopCat.of X))), ℂ))
        map_zero' := ContinuousMap.ext fun _ => Int.cast_zero
        map_add' := fun a b => ContinuousMap.ext fun _ => Int.cast_add a b })

/-- Evaluation of `contIntegerInclusion` on sheafified constant integer sections. -/
private theorem contIntegerInclusion_hom_app_toSheafify (X : Type) [TopologicalSpace X]
    (U : Opens (TopCat.of X)) (k : ℤ) :
    ((contIntegerInclusion X).hom.app (op U))
      ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
        ((Functor.const (Opens (TopCat.of X))ᵒᵖ).obj (AddCommGrpCat.of ℤ))).app (op U) k) =
      (ContinuousMap.const _ (k : ℂ) : C(↥U, ℂ)) := by
  let J := Opens.grothendieckTopology (TopCat.of X)
  let P := (Functor.const (Opens (TopCat.of X))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
  let F := contComplexAddSheaf X
  let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of X))) := Limits.terminalIsTerminal
  let adj := constantSheafAdj J AddCommGrpCat hT
  let g : AddCommGrpCat.of ℤ ⟶
      ((sheafSections J AddCommGrpCat).obj (op (⊤_ (Opens (TopCat.of X))))).obj F :=
    AddCommGrpCat.ofHom
      { toFun := fun n => (ContinuousMap.const _ (n : ℂ) : C(↥(⊤_ (Opens (TopCat.of X))), ℂ))
        map_zero' := ContinuousMap.ext fun _ => Int.cast_zero
        map_add' := fun a b => ContinuousMap.ext fun _ => Int.cast_add a b }
  let Q := (Functor.const (Opens (TopCat.of X))ᵒᵖ).obj
    (((sheafSections J AddCommGrpCat).obj (op (⊤_ (Opens (TopCat.of X))))).obj F)
  let η : P ⟶ Q := (Functor.const (Opens (TopCat.of X))ᵒᵖ).map g
  let δ : Q ⟶ F.obj := (constantPresheafAdj AddCommGrpCat hT).counit.app F.obj
  change ((adj.homEquiv (AddCommGrpCat.of ℤ) F).symm g).hom.app (op U)
      ((toSheafify J P).app (op U) k) = _
  rw [Adjunction.homEquiv_counit, constantSheafAdj_counit_app]
  change ((toSheafify J P ≫ sheafifyMap J η ≫ sheafifyLift J δ F.property).app (op U)) k = _
  rw [← toSheafify_naturality_assoc, toSheafify_sheafifyLift]
  rfl

/-- The continuous exponential morphism `f ↦ exp(2πi f)` from `C_X` to `C_X^*`. -/
private noncomputable def contExponential (X : Type) [TopologicalSpace X] :
    contComplexAddSheaf X ⟶
      (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of X))).obj
        (contComplexRingSheaf X) where
  hom :=
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun (f : C(↥U.unop, ℂ)) =>
            Additive.ofMul
              { val := ⟨fun x => Complex.exp (2 * Real.pi * Complex.I * f x),
                  Complex.continuous_exp.comp (continuous_const.mul f.continuous)⟩
                inv := ⟨fun x => Complex.exp (-2 * Real.pi * Complex.I * f x),
                  Complex.continuous_exp.comp (continuous_const.mul f.continuous)⟩
                val_inv := ContinuousMap.ext fun x => by
                  change Complex.exp (2 * Real.pi * Complex.I * f x) *
                    Complex.exp (-2 * Real.pi * Complex.I * f x) = 1
                  rw [← Complex.exp_add]
                  have h : 2 * Real.pi * Complex.I * f x +
                      (-2 * Real.pi * Complex.I * f x) = 0 := by ring
                  rw [h, Complex.exp_zero]
                inv_val := ContinuousMap.ext fun x => by
                  change Complex.exp (-2 * Real.pi * Complex.I * f x) *
                    Complex.exp (2 * Real.pi * Complex.I * f x) = 1
                  rw [← Complex.exp_add]
                  have h : -2 * Real.pi * Complex.I * f x +
                      (2 * Real.pi * Complex.I * f x) = 0 := by ring
                  rw [h, Complex.exp_zero] }
          map_zero' := Units.ext (ContinuousMap.ext fun _ => by
            change Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ)) = 1
            rw [mul_zero, Complex.exp_zero])
          map_add' := fun (f g : C(↥U.unop, ℂ)) => Units.ext (ContinuousMap.ext fun x => by
            change Complex.exp (2 * Real.pi * Complex.I * (f x + g x)) =
              Complex.exp (2 * Real.pi * Complex.I * f x) *
              Complex.exp (2 * Real.pi * Complex.I * g x)
            rw [mul_add, Complex.exp_add]) }
      naturality := fun _ _ _ => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro f
        exact Units.ext (ContinuousMap.ext fun _ => rfl) }

/-- The continuous exponential sequence `0 → ℤ_X → C_X → C_X^* → 0` is short exact. -/
private theorem contExponentialSequence_shortExact (X : Type) [TopologicalSpace X] :
    ∃ (hzero : contIntegerInclusion X ≫ contExponential X = 0),
      (ShortComplex.mk (contIntegerInclusion X) (contExponential X) hzero).ShortExact := by
  let J := Opens.grothendieckTopology (TopCat.of X)
  let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of X))) := Limits.terminalIsTerminal
  let adj := constantSheafAdj J AddCommGrpCat hT
  let F := (Sheaf.additiveUnitsFunctor J).obj (contComplexRingSheaf X)
  let φ : AddCommGrpCat.of ℤ ⟶
      ((sheafSections J AddCommGrpCat).obj (op (⊤_ (Opens (TopCat.of X))))).obj
        (contComplexAddSheaf X) :=
    AddCommGrpCat.ofHom
      { toFun := fun n => (ContinuousMap.const _ (n : ℂ) : C(↥(⊤_ (Opens (TopCat.of X))), ℂ))
        map_zero' := ContinuousMap.ext fun _ => Int.cast_zero
        map_add' := fun a b => ContinuousMap.ext fun _ => Int.cast_add a b }
  have hzero : contIntegerInclusion X ≫ contExponential X = 0 := by
    have h1 := adj.homEquiv_naturality_right_symm (X := AddCommGrpCat.of ℤ)
      (Y := contComplexAddSheaf X) (Y' := F) φ (contExponential X)
    have h2 : φ ≫ ((sheafSections J AddCommGrpCat).obj (op (⊤_ (Opens (TopCat.of X))))).map
        (contExponential X) = 0 := by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro n
      refine Units.ext (ContinuousMap.ext fun _ => ?_)
      change Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1
      rw [mul_comm, Complex.exp_int_mul_two_pi_mul_I]
    refine Eq.trans h1.symm ?_
    rw [h2]
    exact map_zero (adj.homAddEquiv (AddCommGrpCat.of ℤ) F).symm
  refine ⟨hzero, ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    rw [ShortComplex.ab_exact_iff]
    intro z hz
    let S := ShortComplex.mk (contIntegerInclusion X) (contExponential X) hzero
    obtain ⟨U, hxU, σ, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.X₂.obj z
    have hz' : (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map S.g.hom
        (TopCat.Presheaf.germ S.X₂.obj U x hxU σ) = 0 := hz
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hz'
    have hz'' : TopCat.Presheaf.germ S.X₃.obj U x hxU (S.g.hom.app (op U) σ) =
        TopCat.Presheaf.germ S.X₃.obj U x hxU 0 := by rw [map_zero]; exact hz'
    obtain ⟨W, hxW, iU, _, heq⟩ := TopCat.Presheaf.germ_eq S.X₃.obj x hxU hxU _ _ hz''
    have heq0 : S.X₃.obj.map iU.op (S.g.hom.app (op U) σ) = 0 := by rw [heq, map_zero]
    have hpush : S.g.hom.app (op W) (S.X₂.obj.map iU.op σ) = 0 := by
      have hnat := S.g.hom.naturality iU.op
      have h := congrArg (fun m => (ConcreteCategory.hom m) σ) hnat
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, heq0] at h
      exact h
    let fW : C(↥W, ℂ) := S.X₂.obj.map iU.op σ
    have hexpW : ∀ y : W, Complex.exp (2 * Real.pi * Complex.I * fW y) = 1 := fun y =>
      congrArg (fun u : Additive (Units C(↥W, ℂ)) => (Additive.toMul u).val y) hpush
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexpW ⟨x, hxW⟩)
    have hfn : fW ⟨x, hxW⟩ = (n : ℂ) := by
      refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
      rw [hn]; ring
    let S' : Set W := fW ⁻¹' Metric.ball (n : ℂ) (1 / 2)
    have hSopen : IsOpen S' := fW.continuous.isOpen_preimage _ Metric.isOpen_ball
    have hxS : (⟨x, hxW⟩ : W) ∈ S' := by simp [S', hfn]
    let V : Opens (TopCat.of X) := ⟨Subtype.val '' S', W.2.isOpenMap_subtypeVal S' hSopen⟩
    have hVW : V ≤ W := by rintro y ⟨w, _, rfl⟩; exact w.2
    have hxV : x ∈ V := ⟨⟨x, hxW⟩, hxS, rfl⟩
    have hconstn : ∀ y : V, fW (Set.inclusion hVW y) = (n : ℂ) := by
      intro y
      rcases y.2 with ⟨w, hw, hwy⟩
      have hinc : Set.inclusion hVW y = w := Subtype.ext hwy.symm
      rw [hinc]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hexpW w)
      have hfm : fW w = (m : ℂ) := by
        refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
        rw [hm]; ring
      change fW w ∈ Metric.ball (n : ℂ) (1 / 2) at hw
      rw [hfm] at hw ⊢
      have hdist : ‖((m - n : ℤ) : ℂ)‖ < 1 / 2 := by
        simpa [S', Metric.mem_ball, dist_eq_norm] using hw
      have hmn : m = n := by
        by_contra hne
        have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hne)
        have h2 : (1 : ℝ) ≤ ‖((m - n : ℤ) : ℂ)‖ := by
          rw [Complex.norm_intCast]
          exact_mod_cast h1
        linarith
      rw [hmn]
    let Zpre := (Functor.const (Opens (TopCat.of X))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
    have hleft : (contIntegerInclusion X).hom.app (op V) ((toSheafify J Zpre).app (op V) n) =
        S.X₂.obj.map (homOfLE hVW ≫ iU).op σ := by
      rw [contIntegerInclusion_hom_app_toSheafify X V n]
      exact ContinuousMap.ext fun y => (hconstn y).symm
    refine ⟨TopCat.Presheaf.germ S.X₁.obj V x hxV ((toSheafify J Zpre).app (op V) n), ?_⟩
    change (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map S.f.hom))
        (TopCat.Presheaf.germ S.X₁.obj V x hxV ((toSheafify J Zpre).app (op V) n)) =
      TopCat.Presheaf.germ S.X₂.obj U x hxU σ
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change TopCat.Presheaf.germ S.X₂.obj V x hxV
        ((contIntegerInclusion X).hom.app (op V) ((toSheafify J Zpre).app (op V) n)) = _
    rw [hleft]
    exact TopCat.Presheaf.germ_res_apply S.X₂.obj (homOfLE hVW ≫ iU) x hxV σ
  · let Zpre := (Functor.const (Opens (TopCat.of X))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
    let η : Zpre ⟶ (contComplexAddSheaf X).obj :=
      (Functor.const (Opens (TopCat.of X))ᵒᵖ).map φ ≫
        (constantPresheafAdj AddCommGrpCat hT).counit.app (contComplexAddSheaf X).obj
    have hfac : toSheafify J Zpre ≫ (contIntegerInclusion X).hom = η := by
      ext U k
      change (contIntegerInclusion X).hom.app U ((toSheafify J Zpre).app U k) = (η.app U) k
      rw [contIntegerInclusion_hom_app_toSheafify X U.unop k]
      rfl
    have hη : Presheaf.IsLocallyInjective J η := by
      constructor
      intro U a b hab
      rw [Opens.mem_grothendieckTopology]
      intro x hx
      change ℤ at a b
      have hcast : (a : ℂ) = (b : ℂ) :=
        congrArg (fun f : C(↥U.unop, ℂ) => f ⟨x, hx⟩) hab
      have hab' : a = b := Int.cast_injective hcast
      exact ⟨U.unop, 𝟙 _, by simp [Presheaf.equalizerSieve, hab'], hx⟩
    have hcomp : Presheaf.IsLocallyInjective J
        (toSheafify J Zpre ≫ (contIntegerInclusion X).hom) := by rw [hfac]; exact hη
    have hmono : Presheaf.IsLocallyInjective J (contIntegerInclusion X).hom :=
      (Presheaf.comp_isLocallyInjective_iff J (toSheafify J Zpre)
        (contIntegerInclusion X).hom).mp hcomp
    have : Sheaf.IsLocallyInjective (contIntegerInclusion X) :=
      (Sheaf.isLocallyInjective_sheafToPresheaf_map_iff (contIntegerInclusion X)).mp hmono
    exact Sheaf.mono_of_isLocallyInjective _
  · have h_local : Sheaf.IsLocallySurjective (contExponential X) := by
      change TopCat.Presheaf.IsLocallySurjective (contExponential X).hom
      rw [TopCat.Presheaf.isLocallySurjective_iff]
      intro U s x hx
      let u : Units C(↥U, ℂ) := Additive.toMul s
      set a : ℂ := u.val ⟨x, hx⟩
      have hne : ∀ y : U, u.val y ≠ 0 := fun y hy => by
        have hm : u.val y * u.inv y = 1 := congrArg (fun f : C(↥U, ℂ) => f y) u.val_inv
        rw [hy, zero_mul] at hm
        exact zero_ne_one hm
      have ha_ne : a ≠ 0 := hne ⟨x, hx⟩
      let S' : Set U := (fun y : U => u.val y / a) ⁻¹' Complex.slitPlane
      have hSopen : IsOpen S' :=
        (u.val.continuous.div_const a).isOpen_preimage _ Complex.isOpen_slitPlane
      have hxS : (⟨x, hx⟩ : U) ∈ S' := by
        simp [S', a, div_self ha_ne, Complex.one_mem_slitPlane]
      let V : Opens (TopCat.of X) := ⟨Subtype.val '' S', U.2.isOpenMap_subtypeVal S' hSopen⟩
      have hVU : V ≤ U := by rintro y ⟨w, _, rfl⟩; exact w.2
      have hxV : x ∈ V := ⟨⟨x, hx⟩, hxS, rfl⟩
      let c : ℂ := 2 * Real.pi * Complex.I
      have hmem : ∀ z : V, u.val (Set.inclusion hVU z) / a ∈ Complex.slitPlane := by
        rintro ⟨y, ⟨w, hw, rfl⟩⟩
        exact hw
      let fV : C(↥V, ℂ) :=
        ⟨fun z => (Complex.log (u.val (Set.inclusion hVU z) / a) + Complex.log a) / c, by
          refine (Continuous.add ?_ continuous_const).div_const c
          refine continuous_iff_continuousAt.mpr fun z =>
            ContinuousAt.comp (f := fun y : ↥V => u.val (Set.inclusion hVU y) / a)
              (Complex.contDiffAt_log (n := ∞) (hmem z)).continuousAt
              (((u.val.continuous.comp (continuous_inclusion hVU)).div_const a).continuousAt)⟩
      refine ⟨V, hVU, ⟨fV, ?_⟩, hxV⟩
      apply Additive.toMul.injective
      apply Units.ext
      apply ContinuousMap.ext
      intro z
      change Complex.exp (c * ((Complex.log (u.val (Set.inclusion hVU z) / a) + Complex.log a) / c)) =
        u.val (Set.inclusion hVU z)
      rw [mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_add,
        Complex.exp_log (div_ne_zero (hne _) ha_ne), Complex.exp_log ha_ne]
      exact div_mul_cancel₀ _ ha_ne
    exact (Sheaf.isLocallySurjective_iff_epi_addCommGrp (contExponential X)).mp h_local

/-- The forgetful morphism from smooth to continuous complex-valued functions as a morphism of
sheaves of commutative rings. -/
private noncomputable def smoothToContRingSheaf (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℝ) X] [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ X] :
    smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) X ℂ ⟶ contComplexRingSheaf X where
  hom :=
    { app := fun _ => CommRingCat.ofHom
        { toFun := fun f => ⟨f.val, (smoothSheaf.contMDiff_section f).continuous⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }

/-- The forgetful morphism from smooth to continuous complex-valued functions as a morphism of
sheaves of abelian groups. -/
private noncomputable def smoothToContAddSheaf (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℝ) X] [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ X] :
    smoothSheafAddCommGroup 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) X ℂ ⟶ contComplexAddSheaf X where
  hom :=
    { app := fun _ => AddCommGrpCat.ofHom
        { toFun := fun f =>
            ⟨(Additive.toMul f).val, (smoothSheaf.contMDiff_section (Additive.toMul f)).continuous⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }

/-- The smooth exponential boundary map agrees with the continuous exponential boundary map after
pushing forward along the inclusion of smooth units into continuous units. -/
private theorem smoothBoundary_eq_contBoundary
    (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℝ) X] [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ X]
    (hzero_s : smoothIntegerInclusion d X ≫ smoothExponential d X = 0)
    (hSE_s : (ShortComplex.mk (smoothIntegerInclusion d X) (smoothExponential d X) hzero_s).ShortExact)
    (hzero_c : contIntegerInclusion X ≫ contExponential X = 0)
    (hSE_c : (ShortComplex.mk (contIntegerInclusion X) (contExponential X) hzero_c).ShortExact)
    (c : Sheaf.H ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of X))).obj
      (smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) X ℂ)) 1) :
    Sheaf.H.δ hSE_s 1 2 rfl c =
      Sheaf.H.δ hSE_c 1 2 rfl
        (Sheaf.H.map ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of X))).map
          (smoothToContRingSheaf d X)) 1 c) := by
  let J := Opens.grothendieckTopology (TopCat.of X)
  let Z := (constantSheaf J AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
  let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of X))) := Limits.terminalIsTerminal
  let adj := constantSheafAdj J AddCommGrpCat hT
  let Φ : ShortComplex.mk (smoothIntegerInclusion d X) (smoothExponential d X) hzero_s ⟶
      ShortComplex.mk (contIntegerInclusion X) (contExponential X) hzero_c :=
    { τ₁ := 𝟙 Z
      τ₂ := smoothToContAddSheaf d X
      τ₃ := (Sheaf.additiveUnitsFunctor J).map (smoothToContRingSheaf d X)
      comm₁₂ := by
        rw [Category.id_comp]
        let A := smoothSheafAddCommGroup 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) X ℂ
        let φ_s : AddCommGrpCat.of ℤ ⟶
            ((sheafSections J AddCommGrpCat).obj (op (⊤_ (Opens (TopCat.of X))))).obj A :=
          AddCommGrpCat.ofHom
            { toFun := fun k => Additive.ofMul (ContMDiffMap.const (k : ℂ))
              map_zero' := ContMDiffMap.ext fun _ => Int.cast_zero
              map_add' := fun a b => ContMDiffMap.ext fun _ => Int.cast_add a b }
        have hnat := adj.homEquiv_naturality_right_symm (X := AddCommGrpCat.of ℤ)
          (Y := A) (Y' := contComplexAddSheaf X) φ_s (smoothToContAddSheaf d X)
        refine Eq.trans ?_ hnat
        refine congrArg (adj.homEquiv (AddCommGrpCat.of ℤ) (contComplexAddSheaf X)).symm ?_
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro k
        exact ContinuousMap.ext fun _ => rfl
      comm₂₃ := by
        ext U f
        apply Additive.toMul.injective
        apply Units.ext
        exact ContinuousMap.ext fun _ => rfl }
  have hnat := Sheaf.H.δ_naturality 1 2 rfl hSE_s hSE_c Φ c
  rw [show Φ.τ₁ = 𝟙 Z from rfl, Sheaf.H.map_id_apply] at hnat
  exact hnat.symm

/-- Pushing a smooth line bundle's transition class to continuous nowhere-zero functions produces
the Čech class of its continuous canonical transition cocycle. -/
private theorem smoothTransitionClass_map_cont
    (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℝ) X] [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ X]
    (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin d → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1) :
    let J := Opens.grothendieckTopology (TopCat.of X)
    let Fc := (Sheaf.additiveUnitsFunctor J).obj (contComplexRingSheaf X)
    let U : X → Opens X := fun x =>
      ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩
    ∃ (hU : ∀ x : X, ∃ i, x ∈ U i)
      (c : TopCat.Presheaf.CechCochain (X := TopCat.of X) U Fc.obj 1)
      (hc : TopCat.Presheaf.cechD U Fc.obj 1 (-c) = 0),
      (∀ (i j : X) (x : ↥(U i ⊓ U j)),
        (show C(↥(U i ⊓ U j), ℂ) from (Additive.toMul (cechPair c i j)).val) x =
          (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1) ∧
      Sheaf.H.map ((Sheaf.additiveUnitsFunctor J).map (smoothToContRingSheaf d X)) 1
          (smoothExponentialSequenceAndTransitionClass d X E hline).1.2.2 =
        TopCat.Sheaf.cechToH (X := TopCat.of X) (U := U)
          (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) Fc (-c) hc := by
  let J := Opens.grothendieckTopology (TopCat.of X)
  let Fs := (Sheaf.additiveUnitsFunctor J).obj (smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) X ℂ)
  let Fc := (Sheaf.additiveUnitsFunctor J).obj (contComplexRingSheaf X)
  let ι : Fs ⟶ Fc := (Sheaf.additiveUnitsFunctor J).map (smoothToContRingSheaf d X)
  let e : X → Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → X) := fun x =>
    trivializationAt ℂ E x
  let U : X → Opens X := fun x => ⟨(e x).baseSet, (e x).open_baseSet⟩
  have hU : ∀ x : X, ∃ i, x ∈ U i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩
  let gMap : ∀ i j : X, C^∞⟮𝓘(ℝ, Fin d → ℝ), (U i ⊓ U j : Opens X); 𝓘(ℝ, ℂ), ℂ⟯ := fun i j =>
    ⟨fun x => (e i).coordChangeL ℂ (e j) x.1 1, by
      have hR : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) ∞
          (fun x : ↥(U i ⊓ U j) => (e i).coordChangeL ℝ (e j) x.1 (1 : ℂ)) :=
        (contMDiff_subtypeVal.coordChangeL (e := e i) (e' := e j)
          (fun x : ↥(U i ⊓ U j) => x.2.1) (fun x : ↥(U i ⊓ U j) => x.2.2)).clm_apply contMDiff_const
      exact hR.congr fun x => by
        rw [(e i).coordChangeL_apply' (e j) ⟨x.2.1, x.2.2⟩,
          (e i).coordChangeL_apply' (e j) ⟨x.2.1, x.2.2⟩]⟩
  have hcomp : ∀ (i j k : X) (x : X)
      (hi : x ∈ (e i).baseSet) (hj : x ∈ (e j).baseSet) (hk : x ∈ (e k).baseSet),
      (e i).coordChangeL ℂ (e j) x 1 * (e j).coordChangeL ℂ (e k) x 1 =
        (e i).coordChangeL ℂ (e k) x 1 := by
    intro i j k x hi hj hk
    rw [← smul_eq_mul, ← ((e j).coordChangeL ℂ (e k) x).map_smul, smul_eq_mul, mul_one,
      (e i).coordChangeL_apply (e j) ⟨hi, hj⟩, (e j).coordChangeL_apply (e k) ⟨hj, hk⟩,
      (e i).coordChangeL_apply (e k) ⟨hi, hk⟩, (e j).symm_apply_apply_mk hj]
  have hself : ∀ (i : X) (x : X) (hi : x ∈ (e i).baseSet),
      (e i).coordChangeL ℂ (e i) x 1 = 1 := by
    intro i x hi
    rw [(e i).coordChangeL_apply (e i) ⟨hi, hi⟩, (e i).apply_mk_symm hi]
  let gInv : ∀ i j : X, C^∞⟮𝓘(ℝ, Fin d → ℝ), (U i ⊓ U j : Opens X); 𝓘(ℝ, ℂ), ℂ⟯ := fun i j =>
    ⟨fun x => (e j).coordChangeL ℂ (e i) x.1 1, by
      have hR : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) ∞
          (fun x : ↥(U i ⊓ U j) => (e j).coordChangeL ℝ (e i) x.1 (1 : ℂ)) :=
        (contMDiff_subtypeVal.coordChangeL (e := e j) (e' := e i)
          (fun x : ↥(U i ⊓ U j) => x.2.2) (fun x : ↥(U i ⊓ U j) => x.2.1)).clm_apply contMDiff_const
      exact hR.congr fun x => by
        rw [(e j).coordChangeL_apply' (e i) ⟨x.2.2, x.2.1⟩,
          (e j).coordChangeL_apply' (e i) ⟨x.2.2, x.2.1⟩]⟩
  let csPair : ∀ i j : X, Fs.obj.obj (op (U i ⊓ U j)) := fun i j =>
    Additive.ofMul
      { val := gMap i j
        inv := gInv i j
        val_inv := ContMDiffMap.ext fun x =>
          (hcomp i j i x.1 x.2.1 x.2.2 x.2.1).trans (hself i x.1 x.2.1)
        inv_val := ContMDiffMap.ext fun x =>
          (hcomp j i j x.1 x.2.2 x.2.1 x.2.2).trans (hself j x.1 x.2.2) }
  let cs : TopCat.Presheaf.CechCochain (X := TopCat.of X) U Fs.obj 1 := cechCochainOfPairs csPair
  have hcs : ∀ i j k : X,
      Fs.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op
          (cechPair cs i j) +
        Fs.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cs j k) =
        Fs.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cs i k) := by
    intro i j k
    simp only [cs, cechPair_cechCochainOfPairs]
    exact Units.ext (ContMDiffMap.ext fun x => hcomp i j k x.1 x.2.1.1 x.2.1.2 x.2.2)
  have hcs_val : ∀ (i j : X) (x : ↥(U i ⊓ U j)),
      (((Additive.toMul (cechPair cs i j)).val).1 x : ℂ) = (e i).coordChangeL ℂ (e j) x.1 1 := by
    intro i j x
    simp only [cs, cechPair_cechCochainOfPairs]
    rfl
  obtain ⟨_, _, _, _, _, _, _, hind⟩ := (smoothExponentialSequenceAndTransitionClass d X E hline).2
  have hcls : TopCat.Sheaf.cechToH (X := TopCat.of X) (U := U)
      (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) Fs (-cs)
      (cechD_neg_eq_zero_of_pairs (Y := TopCat.of X) U Fs.obj cs hcs) =
      (smoothExponentialSequenceAndTransitionClass d X E hline).1.2.2 :=
    (hind X X U hU e
      (fun i => (trivializationAt ℂ E i).mem_maximalAtlas_of_memTrivializationAtlas
        (n := ∞) (IB := 𝓘(ℝ, Fin d → ℝ)))
      (fun _ => rfl) cs hcs_val hcs U hU e
      (fun i => (trivializationAt ℂ E i).mem_maximalAtlas_of_memTrivializationAtlas
        (n := ∞) (IB := 𝓘(ℝ, Fin d → ℝ)))
      (fun _ => rfl) cs hcs_val hcs).2
  let cc : TopCat.Presheaf.CechCochain (X := TopCat.of X) U Fc.obj 1 :=
    TopCat.Presheaf.cechCochainMap U ι.hom 1 cs
  have hneg : TopCat.Presheaf.cechCochainMap U ι.hom 1 (-cs) = -cc := map_neg _ cs
  have hcs_d : TopCat.Presheaf.cechD U Fs.obj 1 (-cs) = 0 :=
    cechD_neg_eq_zero_of_pairs (Y := TopCat.of X) U Fs.obj cs hcs
  have hcc_d : TopCat.Presheaf.cechD U Fc.obj 1 (-cc) = 0 := by
    rw [← hneg, TopCat.Presheaf.cechD_cechCochainMap, hcs_d, map_zero]
  refine ⟨hU, cc, hcc_d, ?_, ?_⟩
  · intro i j x
    have hnat := ConcreteCategory.congr_hom
      (ι.hom.naturality (homOfLE (show U i ⊓ U j ≤
        TopCat.Presheaf.cechOpen (X := TopCat.of X) U (![i, j] : Fin 2 → X) by
          refine le_iInf fun a => ?_; fin_cases a <;> simp)).op) (cs ![i, j])
    have hpair : cechPair cc i j = ι.hom.app (op (U i ⊓ U j)) (cechPair cs i j) := by
      exact hnat.symm
    rw [hpair]
    exact hcs_val i j x
  · rw [← hcls]
    have hmap := TopCat.Sheaf.cechToH_map
      (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) ι hcs_d
    exact hmap.symm.trans (TopCat.Sheaf.cechToH_congr _ Fc hneg _ hcc_d)

/-- The comparison image of the smooth exponential boundary class of a complex line bundle
depends only on the underlying continuous bundle: for two real smooth structures on the same
space and smooth line bundles for them, a fibrewise complex-linear isomorphism whose total-space
map is continuous identifies the two classes in singular cohomology. -/
@[blueprint "HodgeAtoms.cmpSmoothBoundary_eq_of_continuous_equiv"]
theorem cmpSmoothBoundary_eq_of_continuous_equiv
    (m d₁ d₂ : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω X]
    (instCS₁ : ChartedSpace (Fin d₁ → ℝ) X) (instCS₂ : ChartedSpace (Fin d₂ → ℝ) X)
    (E₁ : X → Type) [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace ℂ E₁)]
    [∀ x, FiniteDimensional ℝ (E₁ x)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [VectorBundle ℝ ℂ E₁] (hline₁ : ∀ x, Module.finrank ℂ (E₁ x) = 1)
    (E₂ : X → Type) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
    [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace ℂ E₂)]
    [∀ x, FiniteDimensional ℝ (E₂ x)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    [VectorBundle ℝ ℂ E₂] (hline₂ : ∀ x, Module.finrank ℂ (E₂ x) = 1) :
    letI := instCS₁
    ∀ [instM₁ : IsManifold 𝓘(ℝ, Fin d₁ → ℝ) ∞ X]
      [instVB₁ : ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ, Fin d₁ → ℝ)],
    let δ₁ := (smoothExponentialSequenceAndTransitionClass d₁ X E₁ hline₁).1.2.1
      (smoothExponentialSequenceAndTransitionClass d₁ X E₁ hline₁).1.2.2
    letI := instCS₂
    ∀ [instM₂ : IsManifold 𝓘(ℝ, Fin d₂ → ℝ) ∞ X]
      [instVB₂ : ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ, Fin d₂ → ℝ)],
    let δ₂ := (smoothExponentialSequenceAndTransitionClass d₂ X E₂ hline₂).1.2.1
      (smoothExponentialSequenceAndTransitionClass d₂ X E₂ hline₂).1.2.2
    ∀ (θ : ∀ x, E₁ x ≃ₗ[ℂ] E₂ x),
      Continuous (fun z : TotalSpace ℂ E₁ =>
        (⟨z.1, θ z.1 z.2⟩ : TotalSpace ℂ E₂)) →
      (AddEquiv.ofBijective (singularToConstantSheafCohomology m X 2)
        (singularToConstantSheafCohomology_bijective m X 2)).symm δ₁ =
      (AddEquiv.ofBijective (singularToConstantSheafCohomology m X 2)
        (singularToConstantSheafCohomology_bijective m X 2)).symm δ₂ := by
  intro _ _ _ _ _ _ θ hθ
  apply congrArg
  obtain ⟨hzero_c, hSE_c⟩ := contExponentialSequence_shortExact X
  let J := Opens.grothendieckTopology (TopCat.of X)
  let Fc := (Sheaf.additiveUnitsFunctor J).obj (contComplexRingSheaf X)
  let U₁ : X → Opens X := fun x =>
    ⟨(trivializationAt ℂ E₁ x).baseSet, (trivializationAt ℂ E₁ x).open_baseSet⟩
  let U₂ : X → Opens X := fun x =>
    ⟨(trivializationAt ℂ E₂ x).baseSet, (trivializationAt ℂ E₂ x).open_baseSet⟩
  have h1 : letI := instCS₁
      (smoothExponentialSequenceAndTransitionClass d₁ X E₁ hline₁).1.2.1
        (smoothExponentialSequenceAndTransitionClass d₁ X E₁ hline₁).1.2.2 =
      Sheaf.H.δ hSE_c 1 2 rfl
        (Sheaf.H.map ((Sheaf.additiveUnitsFunctor J).map (smoothToContRingSheaf d₁ X)) 1
          (smoothExponentialSequenceAndTransitionClass d₁ X E₁ hline₁).1.2.2) := by
    let := instCS₁
    obtain ⟨hz₁, hSE₁, _, _, _, hδ₁, _, _⟩ :=
      (smoothExponentialSequenceAndTransitionClass d₁ X E₁ hline₁).2
    rw [hδ₁]
    exact smoothBoundary_eq_contBoundary d₁ X hz₁ hSE₁ hzero_c hSE_c _
  have h2 : letI := instCS₂
      (smoothExponentialSequenceAndTransitionClass d₂ X E₂ hline₂).1.2.1
        (smoothExponentialSequenceAndTransitionClass d₂ X E₂ hline₂).1.2.2 =
      Sheaf.H.δ hSE_c 1 2 rfl
        (Sheaf.H.map ((Sheaf.additiveUnitsFunctor J).map (smoothToContRingSheaf d₂ X)) 1
          (smoothExponentialSequenceAndTransitionClass d₂ X E₂ hline₂).1.2.2) := by
    let := instCS₂
    obtain ⟨hz₂, hSE₂, _, _, _, hδ₂, _, _⟩ :=
      (smoothExponentialSequenceAndTransitionClass d₂ X E₂ hline₂).2
    rw [hδ₂]
    exact smoothBoundary_eq_contBoundary d₂ X hz₂ hSE₂ hzero_c hSE_c _
  refine h1.trans (Eq.trans ?_ h2.symm)
  apply congrArg (Sheaf.H.δ hSE_c 1 2 rfl)
  obtain ⟨hU₁, c₁, hc₁, hc₁_val, hmap₁⟩ := by
    letI := instCS₁
    exact smoothTransitionClass_map_cont d₁ X E₁ hline₁
  obtain ⟨hU₂, c₂, hc₂, hc₂_val, hmap₂⟩ := by
    letI := instCS₂
    exact smoothTransitionClass_map_cont d₂ X E₂ hline₂
  rw [hmap₁, hmap₂]
  let V : X → Opens X := fun i => U₁ i ⊓ U₂ i
  have hV : ∀ x : X, ∃ i, x ∈ V i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E₁ x,
      FiberBundle.mem_baseSet_trivializationAt ℂ E₂ x⟩
  let a : ∀ i : X, ↥(V i) → ℂ := fun i x =>
    (trivializationAt ℂ E₂ i ⟨x.1, θ x.1 ((trivializationAt ℂ E₁ i).symm x.1 1)⟩).2
  have ha_cont : ∀ i : X, Continuous (a i) := by
    intro i
    have hs : Continuous (fun x : ↥(V i) =>
        (⟨x.1, (trivializationAt ℂ E₁ i).symm x.1 1⟩ : TotalSpace ℂ E₁)) :=
      (trivializationAt ℂ E₁ i).continuousOn_symm.comp_continuous
        (continuous_subtypeVal.prodMk continuous_const) fun x => ⟨x.2.1, Set.mem_univ _⟩
    exact ((trivializationAt ℂ E₂ i).continuousOn.comp_continuous (hθ.comp hs)
      fun x => (trivializationAt ℂ E₂ i).mem_source.mpr x.2.2).snd
  have ha_ne : ∀ (i : X) (x : ↥(V i)), a i x ≠ 0 := by
    intro i x
    let S := (trivializationAt ℂ E₁ i).continuousLinearEquivAt ℂ x.1 x.2.1
    let T := (trivializationAt ℂ E₂ i).continuousLinearEquivAt ℂ x.1 x.2.2
    exact T.toLinearEquiv.map_ne_zero_iff.mpr ((θ x.1).map_ne_zero_iff.mpr
      (S.symm.toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero))
  have hchange : ∀ (i j : X) (x : X)
      (hi₁ : x ∈ (trivializationAt ℂ E₁ i).baseSet) (hi₂ : x ∈ (trivializationAt ℂ E₂ i).baseSet)
      (hj₁ : x ∈ (trivializationAt ℂ E₁ j).baseSet) (hj₂ : x ∈ (trivializationAt ℂ E₂ j).baseSet),
      (trivializationAt ℂ E₁ i).coordChangeL ℂ (trivializationAt ℂ E₁ j) x 1 * a j ⟨x, hj₁, hj₂⟩ =
        a i ⟨x, hi₁, hi₂⟩ *
          (trivializationAt ℂ E₂ i).coordChangeL ℂ (trivializationAt ℂ E₂ j) x 1 := by
    intro i j x hi₁ hi₂ hj₁ hj₂
    let S := (trivializationAt ℂ E₁ i).continuousLinearEquivAt ℂ x hi₁
    let S' := (trivializationAt ℂ E₁ j).continuousLinearEquivAt ℂ x hj₁
    let T := (trivializationAt ℂ E₂ i).continuousLinearEquivAt ℂ x hi₂
    let T' := (trivializationAt ℂ E₂ j).continuousLinearEquivAt ℂ x hj₂
    rw [(trivializationAt ℂ E₁ i).coordChangeL_apply (trivializationAt ℂ E₁ j) ⟨hi₁, hj₁⟩,
      (trivializationAt ℂ E₂ i).coordChangeL_apply (trivializationAt ℂ E₂ j) ⟨hi₂, hj₂⟩]
    change S' (S.symm 1) * T' (θ x (S'.symm 1)) = T (θ x (S.symm 1)) * T' (T.symm 1)
    rw [← smul_eq_mul, ← map_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
      S'.symm_apply_apply, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
      T.symm_apply_apply]
  let s : ∀ i : X, Fc.obj.obj (op (V i)) := fun i =>
    Additive.ofMul
      { val := ⟨fun x => (a i x)⁻¹, (ha_cont i).inv₀ (ha_ne i)⟩
        inv := ⟨a i, ha_cont i⟩
        val_inv := ContinuousMap.ext fun x => inv_mul_cancel₀ (ha_ne i x)
        inv_val := ContinuousMap.ext fun x => mul_inv_cancel₀ (ha_ne i x) }
  let p₁ : ∀ v w : X, Fc.obj.obj (op (V v ⊓ V w)) := fun v w =>
    Fc.obj.map (homOfLE (show V v ⊓ V w ≤ U₁ v ⊓ U₁ w from
      le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))).op
      (cechPair c₁ v w)
  let p₂ : ∀ v w : X, Fc.obj.obj (op (V v ⊓ V w)) := fun v w =>
    Fc.obj.map (homOfLE (show V v ⊓ V w ≤ U₂ v ⊓ U₂ w from
      le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))).op
      (cechPair c₂ v w)
  refine HodgeAtoms.cechToH_eq_of_gauge_refine U₁ hU₁ U₂ hU₂ Fc c₁ c₂ hc₁ hc₂
    V hV id id (fun _ => inf_le_left) (fun _ => inf_le_right) p₁ p₂
    (fun _ _ => rfl) (fun _ _ => rfl) s ?_
  intro v w
  apply Additive.toMul.injective
  apply Units.ext
  apply ContinuousMap.ext
  intro x
  have hv₁ : x.1 ∈ (trivializationAt ℂ E₁ v).baseSet := x.2.1.1
  have hv₂ : x.1 ∈ (trivializationAt ℂ E₂ v).baseSet := x.2.1.2
  have hw₁ : x.1 ∈ (trivializationAt ℂ E₁ w).baseSet := x.2.2.1
  have hw₂ : x.1 ∈ (trivializationAt ℂ E₂ w).baseSet := x.2.2.2
  have hg₁ := hc₁_val v w ⟨x.1, hv₁, hw₁⟩
  have hg₂ := hc₂_val v w ⟨x.1, hv₂, hw₂⟩
  change (a v ⟨x.1, hv₁, hv₂⟩)⁻¹ *
      (show C(↥(U₁ v ⊓ U₁ w), ℂ) from (Additive.toMul (cechPair c₁ v w)).val) ⟨x.1, hv₁, hw₁⟩ *
      a w ⟨x.1, hw₁, hw₂⟩ =
    (show C(↥(U₂ v ⊓ U₂ w), ℂ) from (Additive.toMul (cechPair c₂ v w)).val) ⟨x.1, hv₂, hw₂⟩
  rw [hg₁, hg₂, mul_assoc, hchange v w x.1 hv₁ hv₂ hw₁ hw₂,
    inv_mul_cancel_left₀ (ha_ne v ⟨x.1, hv₁, hv₂⟩)]

end HodgeAtoms
