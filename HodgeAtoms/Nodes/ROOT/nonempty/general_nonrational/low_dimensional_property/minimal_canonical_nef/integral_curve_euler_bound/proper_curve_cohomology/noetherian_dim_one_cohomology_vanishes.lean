module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Order.Shrink
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_cohomology_vanishes.noetherian_dim_one_extension_by_zero_subsheaf_vanishes
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.integer_extension_by_zero_native_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.extend_by_zero_constant_sheaf_iso

public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_cohomology_vanishes"]
theorem noetherian_dim_one_finitely_generated_subsheaf_cohomology_vanishes
    (T : TopCat.{u}) [NoetherianSpace T] (hdim : topologicalKrullDim T ≤ 1)
    (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (σ : List (Σ W : Opens T, G.obj.obj (op W))) (p : ℕ) (hp : 2 ≤ p) :
    let J := Opens.grothendieckTopology T
    let sub : Opens T → ∀ V : Opens T, AddSubgroup (ULift.{u} ℤ) := fun W V =>
      @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
    let P : Opens T → T.Presheaf AddCommGrpCat.{u} := fun W =>
      { obj := fun V => AddCommGrpCat.of (sub W V.unop)
        map := fun {V V'} f => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((sub W V.unop).subtype)
            (sub W V'.unop)
            (fun x => by
              by_cases hVW : V.unop ≤ W
              · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
                simp [sub, hV'W]
              · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                  simpa [sub, hVW] using x.2
                simp [hx0]))
        map_id := fun V => by
          ext x
          simp
        map_comp := fun f g => by
          ext x
          simp }
    let Z : Opens T → Sheaf J AddCommGrpCat.{u} := fun W =>
      (presheafToSheaf J AddCommGrpCat.{u}).obj (P W)
    let one : ∀ W : Opens T, (Z W).obj.obj (op W) := fun W =>
      ((toSheafify J (P W)).app (op W)).hom ⟨1, by simp [sub]⟩
    letI : HasFiniteBiproducts (Sheaf J AddCommGrpCat.{u}) := Abelian.hasFiniteBiproducts
    letI : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
    letI : HasColimitsOfSize.{u, u} (Sheaf J AddCommGrpCat.{u}) :=
      IsGrothendieckAbelian.hasColimits.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
    letI : WellPowered.{u} (Sheaf J AddCommGrpCat.{u}) :=
      IsGrothendieckAbelian.wellPowered.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
    ∀ (φ : ∀ a : Σ W : Opens T, G.obj.obj (op W), Z a.1 ⟶ G),
      (∀ a, (φ a).hom.app (op a.1) (one a.1) = a.2) →
    let gen : List (Σ W : Opens T, G.obj.obj (op W)) → Subobject G := fun τ =>
      imageSubobject (biproduct.desc fun i : Fin τ.length => φ (τ.get i))
    Subsingleton (CategoryTheory.Sheaf.H ((Subobject.underlying).obj (gen σ)) p) := by
  classical
  intro J sub P Z one φ hφ gen
  -- Step 1: Compare `Z W` with `integerExtensionByZero W` for every open `W : Opens T`.
  have hZiso : ∀ W : Opens T, Nonempty (Z W ≅ integerExtensionByZero W) := by
    intro W
    let A : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    let Pconst : T.Presheaf AddCommGrpCat.{u} := (Functor.const (Opens T)ᵒᵖ).obj A
    let C : T.Sheaf AddCommGrpCat.{u} :=
      (constantSheaf J AddCommGrpCat.{u}).obj A
    let η : Pconst ⟶ C.obj := toSheafify J Pconst
    let qsub : ∀ V : Opens T, AddSubgroup (C.obj.obj (op V)) := fun V =>
      @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
    let Q : T.Presheaf AddCommGrpCat.{u} :=
      { obj := fun V => AddCommGrpCat.of (qsub V.unop)
        map := fun {V V'} f => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((C.obj.map f).hom.comp (qsub V.unop).subtype)
            (qsub V'.unop)
            (fun x => by
              by_cases hVW : V.unop ≤ W
              · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
                simp [qsub, hV'W]
              · have hx0 : (x : C.obj.obj V) = 0 := by
                  simpa [qsub, hVW] using x.2
                simp [hx0]))
        map_id := fun V => by
          ext x
          simp
        map_comp := fun f g => by
          ext x
          simp }
    let α : P W ⟶ Q :=
      { app := fun V => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((η.app V).hom.comp (sub W V.unop).subtype)
            (qsub V.unop)
            (fun x => by
              by_cases hVW : V.unop ≤ W
              · simp [qsub, hVW]
              · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                  simpa [sub, hVW] using x.2
                simp [hx0, qsub, hVW]))
        naturality := fun V V' f => by
          ext x
          by_cases hVW : V.unop ≤ W
          · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
            have hnat := ConcreteCategory.congr_hom (η.naturality f) (x : ULift.{u} ℤ)
            simpa [P, Q, sub, qsub, hVW, hV'W, Pconst, ConcreteCategory.comp_apply] using hnat
          · have hx0 : (x : ULift.{u} ℤ) = 0 := by
              simpa [sub, hVW] using x.2
            have hx : x = 0 := Subtype.ext hx0
            rw [hx]
            simp [Q, qsub] }
    have : Presheaf.IsLocallyInjective J η := inferInstance
    have : Presheaf.IsLocallySurjective J η := inferInstance
    have hlocinj : Presheaf.IsLocallyInjective J α := by
      refine ⟨fun {V} x y hxy => ?_⟩
      by_cases hVW : V.unop ≤ W
      · have hxy' : η.app V (x : ULift.{u} ℤ) = η.app V (y : ULift.{u} ℤ) :=
          congrArg Subtype.val hxy
        have hmem :
            Presheaf.equalizerSieve (F := Pconst) (x : ULift.{u} ℤ) (y : ULift.{u} ℤ) ∈ J V.unop :=
          Presheaf.equalizerSieve_mem J η (x : ULift.{u} ℤ) (y : ULift.{u} ℤ) hxy'
        refine J.superset_covering ?_ hmem
        intro U f hf
        have hUW : U ≤ W := f.le.trans hVW
        apply Subtype.ext
        simpa [P, Pconst, sub, hVW, hUW] using hf
      · have hx0 : (x : ULift.{u} ℤ) = 0 := by
          simpa [sub, hVW] using x.2
        have hy0 : (y : ULift.{u} ℤ) = 0 := by
          simpa [sub, hVW] using y.2
        have hxy' : x = y := Subtype.ext (hx0.trans hy0.symm)
        rw [hxy', Presheaf.equalizerSieve_self_eq_top]
        exact J.top_mem V.unop
    have hlocsurj : Presheaf.IsLocallySurjective J α := by
      refine ⟨fun {V} y => ?_⟩
      by_cases hVW : V ≤ W
      · have hmem : Presheaf.imageSieve η (y : C.obj.obj (op V)) ∈ J V :=
          Presheaf.imageSieve_mem J η (y : C.obj.obj (op V))
        refine J.superset_covering ?_ hmem
        rintro U f ⟨t, ht⟩
        have hUW : U ≤ W := f.le.trans hVW
        refine ⟨⟨t, by simp [sub, hUW]⟩, ?_⟩
        apply Subtype.ext
        exact ht
      · have hy0 : (y : C.obj.obj (op V)) = 0 := by
          simpa [qsub, hVW] using y.2
        have hy : y = 0 := Subtype.ext hy0
        have h0 : α.app (op V) 0 = y := by
          rw [hy]
          exact map_zero _
        rw [← h0, Presheaf.imageSieve_app]
        exact J.top_mem V
    have hW : J.W α := (J.W_iff_isLocallyBijective α).2 ⟨hlocinj, hlocsurj⟩
    have hF : IsIso ((presheafToSheaf J AddCommGrpCat.{u}).map α) :=
      (J.W_iff α).1 hW
    let e : (presheafToSheaf J AddCommGrpCat.{u}).obj Q ≅ integerExtensionByZero W := by
      rw [integerExtensionByZero_eq]
      exact (presheafToSheaf J AddCommGrpCat.{u}).mapIso
        (openSupportedSubgroupPresheafIso W C.obj) ≪≫
        (extendByZero_constantSheaf_iso_sheafify W A).some.symm
    exact ⟨asIso ((presheafToSheaf J AddCommGrpCat.{u}).map α) ≪≫ e⟩
  -- Step 2: Any quotient of `Z W` has vanishing cohomology in degrees `q ≥ 2`.
  have hquot : ∀ (W : Opens T) (Q : Sheaf J AddCommGrpCat.{u}) (π : Z W ⟶ Q) [Epi π]
      (q : ℕ), 2 ≤ q → Subsingleton (CategoryTheory.Sheaf.H Q q) := by
    intro W Q π _ q hq
    obtain ⟨e⟩ := hZiso W
    have hZvan : Subsingleton (CategoryTheory.Sheaf.H (Z W) q) :=
      noetherian_dim_one_extension_by_zero_subsheaf_vanishes hdim W (Z W) e.hom q hq
    have hKvan : Subsingleton (CategoryTheory.Sheaf.H (kernel π) (q + 1)) := by
      have : Mono (kernel.ι π ≫ e.hom) := mono_comp _ _
      exact noetherian_dim_one_extension_by_zero_subsheaf_vanishes hdim W (kernel π)
        (kernel.ι π ≫ e.hom) (q + 1) (by omega)
    let S : ShortComplex (Sheaf J AddCommGrpCat.{u}) :=
      ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel π))
        inferInstance inferInstance
    let _ : AddCommGroup (CategoryTheory.Sheaf.H (Z W) q) := Abelian.Ext.instAddCommGroup
    let _ : AddCommGroup (CategoryTheory.Sheaf.H Q q) := Abelian.Ext.instAddCommGroup
    let _ : AddCommGroup (CategoryTheory.Sheaf.H (kernel π) (q + 1)) := Abelian.Ext.instAddCommGroup
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', hx'⟩ := CategoryTheory.Sheaf.H.longSequence_exact₃ hS x rfl
      (@Subsingleton.elim _ hKvan _ _)
    obtain ⟨y', hy'⟩ := CategoryTheory.Sheaf.H.longSequence_exact₃ hS y rfl
      (@Subsingleton.elim _ hKvan _ _)
    rw [← hx', ← hy', @Subsingleton.elim _ hZvan x' y']
  -- Step 3: Induction on `k ≤ σ.length` using `finitely_generated_subsheaf_filtration`.
  have hfil := HodgeAtoms.finitely_generated_subsheaf_filtration G
  obtain ⟨_, hfamily⟩ := hfil
  obtain ⟨_, _, hstep⟩ := hfamily φ hφ
  have hind : ∀ k ≤ σ.length,
      Subsingleton (CategoryTheory.Sheaf.H ((Subobject.underlying).obj (gen (σ.take k))) p) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero]
      let : HasFiniteBiproducts (Sheaf J AddCommGrpCat.{u}) := Abelian.hasFiniteBiproducts
      let f0 := biproduct.desc
        (fun i : Fin ([] : List (Σ W : Opens T, G.obj.obj (op W))).length => φ (([] : List _).get i))
      have hB0 : IsZero (⨁ fun i : Fin ([] : List (Σ W : Opens T, G.obj.obj (op W))).length =>
          Z (([] : List _).get i).1) := by
        rw [IsZero.iff_id_eq_zero]
        exact biproduct.hom_ext' _ _ (fun i => Fin.elim0 i)
      have hzero : IsZero ((Subobject.underlying).obj (gen [])) := by
        rw [IsZero.iff_id_eq_zero]
        apply (cancel_epi (factorThruImageSubobject f0)).mp
        exact hB0.eq_of_src _ _
      let m : (Subobject.underlying).obj (gen []) ⟶
          integerExtensionByZero (⊥ : Opens T) := 0
      have : Mono m := ⟨fun g h _ => hzero.eq_of_tgt g h⟩
      exact noetherian_dim_one_extension_by_zero_subsheaf_vanishes hdim ⊥ _ m p hp
    | succ k ih =>
      have hklt : k < σ.length := Nat.lt_of_succ_le hk
      have ihk := ih (Nat.le_of_lt hklt)
      obtain ⟨hle, π, hπepi⟩ := hstep σ k hklt
      let f := Subobject.ofLE (gen (σ.take k)) (gen (σ.take (k + 1))) hle
      have hQ : Subsingleton (CategoryTheory.Sheaf.H (cokernel f) p) :=
        hquot (σ.get ⟨k, hklt⟩).1 (cokernel f) π p hp
      let S : ShortComplex (Sheaf J AddCommGrpCat.{u}) :=
        ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
      have hS : S.ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel f))
          inferInstance inferInstance
      let _ : AddCommGroup (CategoryTheory.Sheaf.H (Subobject.underlying.obj (gen (σ.take k))) p) :=
        Abelian.Ext.instAddCommGroup
      let _ : AddCommGroup (CategoryTheory.Sheaf.H (Subobject.underlying.obj (gen (σ.take (k + 1)))) p) :=
        Abelian.Ext.instAddCommGroup
      let _ : AddCommGroup (CategoryTheory.Sheaf.H (cokernel f) p) :=
        Abelian.Ext.instAddCommGroup
      refine ⟨fun x y => ?_⟩
      obtain ⟨x₁, hx₁⟩ := CategoryTheory.Sheaf.H.longSequence_exact₂ hS x
        (@Subsingleton.elim _ hQ _ _)
      obtain ⟨y₁, hy₁⟩ := CategoryTheory.Sheaf.H.longSequence_exact₂ hS y
        (@Subsingleton.elim _ hQ _ _)
      rw [← hx₁, ← hy₁, @Subsingleton.elim _ ihk x₁ y₁]
  simpa using hind σ.length (le_refl _)

end HodgeAtoms

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes"]
theorem noetherian_dim_one_cohomology_vanishes
    (T : TopCat.{u}) [NoetherianSpace T] (hdim : topologicalKrullDim T ≤ 1)
    (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) (p : ℕ) (hp : 2 ≤ p) :
    Subsingleton (CategoryTheory.Sheaf.H G p) := by
  classical
  let J := Opens.grothendieckTopology T
  let sub : Opens T → ∀ V : Opens T, AddSubgroup (ULift.{u} ℤ) := fun W V =>
    @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
  let P : Opens T → T.Presheaf AddCommGrpCat.{u} := fun W =>
    { obj := fun V => AddCommGrpCat.of (sub W V.unop)
      map := fun {V V'} f => AddCommGrpCat.ofHom
        (AddMonoidHom.codRestrict ((sub W V.unop).subtype)
          (sub W V'.unop)
          (fun x => by
            by_cases hVW : V.unop ≤ W
            · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
              simp [sub, hV'W]
            · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                simpa [sub, hVW] using x.2
              simp [hx0]))
      map_id := fun V => by
        ext x
        simp
      map_comp := fun f g => by
        ext x
        simp }
  let Z : Opens T → Sheaf J AddCommGrpCat.{u} := fun W =>
    (presheafToSheaf J AddCommGrpCat.{u}).obj (P W)
  let one : ∀ W : Opens T, (Z W).obj.obj (op W) := fun W =>
    ((toSheafify J (P W)).app (op W)).hom ⟨1, by simp [sub]⟩
  have hfil := HodgeAtoms.finitely_generated_subsheaf_filtration G
  rcases hfil with ⟨hgen, hfamily⟩
  let φ : ∀ a : Σ W : Opens T, G.obj.obj (op W), Z a.1 ⟶ G := fun a =>
    (hgen a.1 a.2).choose
  have hφ : ∀ a, (φ a).hom.app (op a.1) (one a.1) = a.2 := by
    intro a
    exact (hgen a.1 a.2).choose_spec.1
  let : HasFiniteBiproducts (Sheaf J AddCommGrpCat.{u}) := Abelian.hasFiniteBiproducts
  let : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
  let : HasColimitsOfSize.{u, u} (Sheaf J AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.hasColimits.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
  let : WellPowered.{u} (Sheaf J AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.wellPowered.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
  let gen : List (Σ W : Opens T, G.obj.obj (op W)) → Subobject G := fun τ =>
    imageSubobject (biproduct.desc fun i : Fin τ.length => φ (τ.get i))
  let FG : Set (Subobject G) := Set.range gen
  let F : FG ⥤ Sheaf J AddCommGrpCat.{u} :=
    (Monotone.functor (f := fun X : FG => (X : Subobject G)) fun _ _ h => h) ⋙
      Subobject.underlying
  let cocone : Cocone F :=
    { pt := G
      ι := { app := fun X => (X : Subobject G).arrow
             naturality := fun X Y f => by
               simp [F, Monotone.functor] } }
  have hfamily' := hfamily φ hφ
  rcases hfamily' with ⟨⟨hne, hdir, htop, hcol⟩, hsteps⟩
  have hstage : ∀ j : FG, Subsingleton (CategoryTheory.Sheaf.H (F.obj j) p) := by
    intro j
    obtain ⟨σ, hσ⟩ := j.property
    have hs := HodgeAtoms.noetherian_dim_one_finitely_generated_subsheaf_cohomology_vanishes
      T hdim G σ p hp φ hφ
    change Subsingleton
      (CategoryTheory.Sheaf.H (Subobject.underlying.obj (j : Subobject G)) p)
    rw [hσ.symm]
    exact hs
  let : SmallCategory FG := inferInstance
  let e : FG ≃o Shrink.{u} FG := orderIsoShrink FG
  let eInv : Shrink.{u} FG ≃o FG := e.symm
  let : Nonempty (Shrink.{u} FG) := by
    rcases hne with ⟨X, hX⟩
    exact ⟨e ⟨X, by simpa [FG, gen] using hX⟩⟩
  let : IsDirectedOrder (Shrink.{u} FG) := by
    refine ⟨?_⟩
    intro a b
    obtain ⟨c, hc, hac, hbc⟩ := hdir (eInv a).val
      (by simp [FG, gen])
      (eInv b).val (eInv b).property
    let z : FG := ⟨c, by simpa [FG, gen] using hc⟩
    refine ⟨e z, ?_, ?_⟩
    · have hleft : e.symm a ≤ e.symm (e z) := by
        rw [e.symm_apply_apply]
        change (e.symm a).val ≤ c
        exact hac
      exact e.symm.map_rel_iff.mp hleft
    · have hleft : e.symm b ≤ e.symm (e z) := by
        rw [e.symm_apply_apply]
        change (e.symm b).val ≤ c
        exact hbc
      exact e.symm.map_rel_iff.mp hleft
  let : IsFiltered (Shrink.{u} FG) := inferInstance
  let E : (Shrink.{u} FG) ≌ FG := eInv.equivalence
  let Fsmall : (Shrink.{u} FG) ⥤ Sheaf J AddCommGrpCat.{u} := E.functor ⋙ F
  let csmall : Cocone Fsmall := cocone.whisker E.functor
  obtain ⟨hc⟩ := hcol
  have hcsmall : IsColimit csmall :=
    (Functor.Final.isColimitWhiskerEquiv E.functor cocone).symm hc
  have hH := noetherian_cohomology_filtered_colimit (T := T) (F := Fsmall)
    (c := csmall) (hc := hcsmall) (p := p)
  obtain ⟨hH⟩ := hH
  let _ : ∀ (X : T.Sheaf AddCommGrpCat.{u}) (q : ℕ),
      AddCommGroup (CategoryTheory.Sheaf.H X q) := fun _ _ => Abelian.Ext.instAddCommGroup
  have hzero : ∀ x : CategoryTheory.Sheaf.H G p, x = 0 := by
    intro x
    obtain ⟨j, xj, hxj⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget AddCommGrpCat.{u}) hH) x
    have hxj0 : xj = 0 := (hstage (eInv j)).elim xj 0
    change CategoryTheory.Sheaf.H.map (csmall.ι.app j) p xj = x at hxj
    rw [hxj0] at hxj
    have hmap0 : CategoryTheory.Sheaf.H.map (csmall.ι.app j) p 0 = 0 := by
      exact (CategoryTheory.Sheaf.H.map (csmall.ι.app j) p).map_zero
    exact hxj.symm.trans hmap0
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end HodgeAtoms
