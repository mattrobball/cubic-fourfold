module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.constant_dual_section.api
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Affine
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Dual
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.LinearAlgebra.Dual.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.pullback_curry_comparison
import StacksFrontier.AlgebraicGeometry.ConormalComparison.AffineModel
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Scheme.HomExt

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open scoped TensorProduct

namespace HodgeAtoms

universe u

noncomputable section
/-- The pullback symmetric-power comparison on the pullback of a sheafified symmetric tensor of
global sections is the sheafified image of that tensor under pullback of sections. -/
private theorem pullbackSymmetricPowerComparison_pullbackSections_unit
    {X Y : Scheme.{u}} (g : Y ⟶ X) (d : ℕ) (N : X.Modules)
    (x : (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (op ⊤)).symmetricPower d) :
    ((Scheme.Modules.pullbackSymmetricPowerComparison g d).app N).val.app (op (g ⁻¹ᵁ ⊤))
        (g.pullbackSections ((SheafOfModules.symmetricPower X.sheaf d).obj N) ⊤
          (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
            (SheafOfModules.symmetricPowerUnit d N) (op ⊤) x)) =
      PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
        (SheafOfModules.symmetricPowerUnit d ((Scheme.Modules.pullback g).obj N)) (op (g ⁻¹ᵁ ⊤))
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom g.toRingCatSheafHom).app (op ⊤)).hom
            (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (op ⊤))
            (PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) ((Scheme.Modules.pullback g).obj N).val
              (op (g ⁻¹ᵁ ⊤)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op ⊤))) d x) := by
  rw [Scheme.Modules.pullbackSymmetricPowerComparison_eq]
  exact (congrArg (fun t ↦ ((SheafOfModules.pullbackSymmetricPowerComparison
      (Scheme.Modules.pullbackPushforwardAdjunction g) d).app N).val.app (op (g ⁻¹ᵁ ⊤)) t)
    ((Scheme.Hom.pullbackSections_apply g ((SheafOfModules.symmetricPower X.sheaf d).obj N) ⊤
      (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
        (SheafOfModules.symmetricPowerUnit d N) (op ⊤) x)).trans
      (congrArg (fun t ↦ Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
          g).unit.app ((SheafOfModules.symmetricPower X.sheaf d).obj N)) ⊤ t)
        (SheafOfModules.symmetricPowerUnit_app (R := X.sheaf) d N (op ⊤) x)))).trans
    ((SheafOfModules.pullbackSymmetricPowerComparison_app_val_app_unit
      (Scheme.Modules.pullbackPushforwardAdjunction g) d N (op ⊤) x).trans
      (SheafOfModules.symmetricPowerUnit_app (R := Y.sheaf) d
        ((Scheme.Modules.pullback g).obj N) (op (g ⁻¹ᵁ ⊤)) _).symm)

/-- A symmetric-power map of sheaves on a sheafified symmetric tensor of global sections. -/
private theorem symmetricPower_map_app_symmetricPowerUnit {X : Scheme.{u}} (d : ℕ)
    {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens)
    (y : (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val (op U)).symmetricPower d) :
    ((SheafOfModules.symmetricPower X.sheaf d).map φ).val.app (op U)
        (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
          (SheafOfModules.symmetricPowerUnit d M) (op U) y) =
      PresheafOfModules.Hom.app' (R := X.sheaf.obj) (SheafOfModules.symmetricPowerUnit d N) (op U)
        (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
          ((PresheafOfModulesOfCommRing.symmetricPower d).map φ.val) (op U) y) := by
  have hnat := SheafOfModules.symmetricPowerUnit_naturality (R := X.sheaf) d φ
  have h := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app (op U)) hnat) y
  simp only [PresheafOfModules.Hom.app', PresheafOfModules.comp_app] at h ⊢
  exact h.symm

/-- The lift of a homogeneous element along a linear map into a base-changed module stays
homogeneous of the same degree. -/
private theorem lift_mem_homogeneousSubmodule {k B : Type u} [CommRing k] [CommRing B]
    [Algebra k B] {P M : Type u} [AddCommGroup P] [Module k P] [AddCommGroup M] [Module B M]
    [Module k M] [IsScalarTower k B M] (L : P →ₗ[k] M) (d : ℕ) {F : SymmetricAlgebra k P}
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k P d) :
    SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L) F ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule B M d := by
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rw [map_list_prod]
    subst hl
    simp only [List.map_map, Function.comp_def, SymmetricAlgebra.lift_ι_apply,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    have hmem := TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule B M (l.map L)
    simpa only [List.map_map, Function.comp_def, List.length_map] using hmem
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul r x _ ih =>
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ r ih


/-- On sections, the symmetric power of a morphism of presheaves of modules is the induced map of
symmetric algebras. -/
private theorem coe_symmetricPower_map_app_val {C : Type u} [Category.{u} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{u}} (n : ℕ) {M N : PresheafOfModulesOfCommRing.{u} R}
    (φ : M ⟶ N) (X : Cᵒᵖ)
    (y : (PresheafOfModulesOfCommRing.obj M X).symmetricPower n) :
    Subtype.val (PresheafOfModules.Hom.app'
        ((PresheafOfModulesOfCommRing.symmetricPower n).map φ) X y) =
      SymmetricAlgebra.mapₛₗ (PresheafOfModules.Hom.app' φ X).hom y.val := by
  rw [PresheafOfModules.Hom.app', PresheafOfModulesOfCommRing.symmetricPower_map_app]
  exact ModuleCat.symmetricPower.coe_map_apply_eq_mapₛₗ _ n y
/-- Two additive maps on homogeneous symmetric tensors agree on the image of a homogeneous
element `F` under a ring map `Θ` and on its lift along `L`, once they agree on monomials and are
compatible with scalars. -/
private theorem homogeneous_map_eq_lift {k B S : Type u} [CommRing k] [CommRing B] [CommRing S]
    [Algebra k B] {P M N G : Type u} [AddCommGroup P] [Module k P] [AddCommGroup M]
    [Module B M] [Module k M] [IsScalarTower k B M] [AddCommGroup N] [Module S N]
    [AddCommGroup G] [Module S G] (L : P →ₗ[k] M) (d : ℕ) (ρ : B → S) (nM : M → N)
    (Θ : SymmetricAlgebra k P →+* SymmetricAlgebra S N)
    (hι : ∀ p : P, Θ (SymmetricAlgebra.ι k P p) = SymmetricAlgebra.ι S N (nM (L p)))
    (halg : ∀ c : k, Θ (algebraMap k _ c) = algebraMap S _ (ρ (algebraMap k B c)))
    (hΘ : ∀ x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k P d,
      Θ x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule S N d)
    (φ1 : TauCeti.SymmetricAlgebra.homogeneousSubmodule S N d →+ G)
    (φ2 : TauCeti.SymmetricAlgebra.homogeneousSubmodule B M d →+ G)
    (hφ1 : ∀ (s : S) y, φ1 (s • y) = s • φ1 y)
    (hφ2 : ∀ (b : B) z, φ2 (b • z) = ρ b • φ2 z)
    (hmono : ∀ (l : List M)
      (h1 : (l.map fun m ↦ SymmetricAlgebra.ι S N (nM m)).prod ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule S N d)
      (h2 : (l.map (SymmetricAlgebra.ι B M)).prod ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule B M d), l.length = d →
      φ1 ⟨_, h1⟩ = φ2 ⟨_, h2⟩)
    (F : SymmetricAlgebra k P)
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k P d) :
    φ1 ⟨Θ F, hΘ F hF⟩ =
      φ2 ⟨SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L) F,
        lift_mem_homogeneousSubmodule L d hF⟩ := by
  have hspan : F ∈ Submodule.span k {p | ∃ l : List P, l.length = d ∧
      (l.map (SymmetricAlgebra.ι k P)).prod = p} := by
    rwa [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hF
  have hmemOf : ∀ x, x ∈ Submodule.span k {p | ∃ l : List P, l.length = d ∧
      (l.map (SymmetricAlgebra.ι k P)).prod = p} →
      x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k P d := by
    intro x hx
    rwa [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span]
  induction hspan using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨l, hl, rfl⟩ := hx'
    have e1 : Θ (l.map (SymmetricAlgebra.ι k P)).prod =
        ((l.map L).map fun m ↦ SymmetricAlgebra.ι S N (nM m)).prod := by
      simp only [map_list_prod, List.map_map, Function.comp_def, hι]
    have e2 : SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L)
        (l.map (SymmetricAlgebra.ι k P)).prod = ((l.map L).map (SymmetricAlgebra.ι B M)).prod := by
      simp only [map_list_prod, List.map_map, Function.comp_def, SymmetricAlgebra.lift_ι_apply,
        LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    have m1 : ((l.map L).map fun m ↦ SymmetricAlgebra.ι S N (nM m)).prod ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule S N d := by
      rw [← e1]; exact hΘ _ hF
    have m2 : ((l.map L).map (SymmetricAlgebra.ι B M)).prod ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule B M d := by
      rw [← e2]; exact lift_mem_homogeneousSubmodule L d hF
    exact (congrArg φ1 (Subtype.ext e1)).trans
      ((hmono (l.map L) m1 m2 (by rw [List.length_map, hl])).trans
        (congrArg φ2 (Subtype.ext e2.symm)))
  | zero =>
    have q1 : (⟨Θ 0, hΘ 0 hF⟩ : TauCeti.SymmetricAlgebra.homogeneousSubmodule S N d) = 0 :=
      Subtype.ext (map_zero Θ)
    have q2 : (⟨SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L)
        0, lift_mem_homogeneousSubmodule L d hF⟩ :
        TauCeti.SymmetricAlgebra.homogeneousSubmodule B M d) = 0 :=
      Subtype.ext (map_zero _)
    rw [q1, q2, map_zero, map_zero]
  | add x y hx hy ihx ihy =>
    have mx := hmemOf x hx
    have my := hmemOf y hy
    have q1 : (⟨Θ (x + y), hΘ _ hF⟩ : TauCeti.SymmetricAlgebra.homogeneousSubmodule S N d) =
        ⟨Θ x, hΘ x mx⟩ + ⟨Θ y, hΘ y my⟩ :=
      Subtype.ext (map_add Θ x y)
    have q2 : (⟨SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L)
        (x + y), lift_mem_homogeneousSubmodule L d hF⟩ :
        TauCeti.SymmetricAlgebra.homogeneousSubmodule B M d) =
        ⟨SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L) x,
          lift_mem_homogeneousSubmodule L d mx⟩ +
        ⟨SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L) y,
          lift_mem_homogeneousSubmodule L d my⟩ :=
      Subtype.ext (map_add _ x y)
    rw [q1, q2, map_add, map_add, ihx mx, ihy my]
  | smul c x hx ih =>
    have mx := hmemOf x hx
    have q1 : (⟨Θ (c • x), hΘ _ hF⟩ : TauCeti.SymmetricAlgebra.homogeneousSubmodule S N d) =
        ρ (algebraMap k B c) • ⟨Θ x, hΘ x mx⟩ := by
      apply Subtype.ext
      show Θ (c • x) = ρ (algebraMap k B c) • Θ x
      rw [Algebra.smul_def c x, map_mul, halg, ← Algebra.smul_def]
    have q2 : (⟨SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L)
        (c • x), lift_mem_homogeneousSubmodule L d hF⟩ :
        TauCeti.SymmetricAlgebra.homogeneousSubmodule B M d) =
        algebraMap k B c • ⟨SymmetricAlgebra.lift (R := k)
          ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L) x,
          lift_mem_homogeneousSubmodule L d mx⟩ := by
      apply Subtype.ext
      show SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L)
        (c • x) = algebraMap k B c • SymmetricAlgebra.lift (R := k)
          ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L) x
      rw [map_smul, algebraMap_smul]
    rw [q1, q2, hφ1, hφ2, ih mx]

/-- On an affine scheme, a sheafified symmetric tensor of associated sections, given as the
image of a homogeneous element `F` under a ring map `Θ` sending generators `p` to the associated
section of `L p`, is the affine symmetric-power comparison applied to the associated section
of the lift of `F` along `L`. -/
private theorem symmetricPowerUnit_tilde_eq_lift {k B : Type u} [CommRing k] [CommRing B]
    [Algebra k B] {P M : Type u} [AddCommGroup P] [Module k P] [AddCommGroup M] [Module B M]
    [Module k M] [IsScalarTower k B M] (L : P →ₗ[k] M) (d : ℕ)
    (Θ : SymmetricAlgebra k P →+* SymmetricAlgebra
      ((Spec (CommRingCat.of B)).sheaf.obj.obj (op ⊤))
      (PresheafOfModulesOfCommRing.obj (R := (Spec (CommRingCat.of B)).sheaf.obj)
        (tilde (ModuleCat.of (CommRingCat.of B) M)).val (op ⊤)))
    (hι : ∀ p : P, Θ (SymmetricAlgebra.ι k P p) =
      SymmetricAlgebra.ι ((Spec (CommRingCat.of B)).presheaf.obj (op ⊤))
        (PresheafOfModulesOfCommRing.obj (R := (Spec (CommRingCat.of B)).presheaf)
          (tilde (ModuleCat.of (CommRingCat.of B) M)).val (op ⊤))
        (tilde.toOpen (ModuleCat.of (CommRingCat.of B) M) ⊤ (L p)))
    (halg : ∀ c : k, Θ (algebraMap k _ c) =
      algebraMap ((Spec (CommRingCat.of B)).sheaf.obj.obj (op ⊤)) _
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap k B c)))
    (hΘ : ∀ x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k P d,
      Θ x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule _ _ d)
    (F : SymmetricAlgebra k P)
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k P d) :
    PresheafOfModules.Hom.app' (R := (Spec (CommRingCat.of B)).sheaf.obj)
        (SheafOfModules.symmetricPowerUnit d (tilde (ModuleCat.of (CommRingCat.of B) M)))
        (op ⊤) ⟨Θ F, hΘ F hF⟩ =
      (TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d
          (ModuleCat.of (CommRingCat.of B) M)).hom.val.app (op ⊤)
        (tilde.toOpen ((ModuleCat.of (CommRingCat.of B) M).symmetricPower d) ⊤
          ⟨SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L) F,
            lift_mem_homogeneousSubmodule L d hF⟩) := by
  have hρ : ∀ b : B, (Spec (CommRingCat.of B)).presheaf.map
      (⊤ : (Spec (CommRingCat.of B)).Opens).leTop.op ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv b := by
    intro b
    rw [show ((⊤ : (Spec (CommRingCat.of B)).Opens).leTop.op) = 𝟙 (op ⊤) from rfl,
      CategoryTheory.Functor.map_id]
    rfl
  refine homogeneous_map_eq_lift (S := (Spec (CommRingCat.of B)).sheaf.obj.obj (op ⊤))
    (N := PresheafOfModulesOfCommRing.obj (R := (Spec (CommRingCat.of B)).sheaf.obj)
      (tilde (ModuleCat.of (CommRingCat.of B) M)).val (op ⊤))
    L d (fun b ↦ (Scheme.ΓSpecIso (CommRingCat.of B)).inv b)
    (fun m ↦ tilde.toOpen (ModuleCat.of (CommRingCat.of B) M) ⊤ m) Θ hι halg hΘ
    (PresheafOfModules.Hom.app' (R := (Spec (CommRingCat.of B)).sheaf.obj)
      (SheafOfModules.symmetricPowerUnit d (tilde (ModuleCat.of (CommRingCat.of B) M)))
      (op ⊤)).hom.toAddMonoidHom
    ((((TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d
      (ModuleCat.of (CommRingCat.of B) M)).hom.val.app (op ⊤)).hom.toAddMonoidHom).comp
      (tilde.toOpen ((ModuleCat.of (CommRingCat.of B) M).symmetricPower d) ⊤).hom.toAddMonoidHom)
    ?_ ?_ ?_ F hF
  · intro s y
    exact (PresheafOfModules.Hom.app' (R := (Spec (CommRingCat.of B)).sheaf.obj)
      (SheafOfModules.symmetricPowerUnit d (tilde (ModuleCat.of (CommRingCat.of B) M)))
      (op ⊤)).hom.map_smul s y
  · intro b z
    have h1 := (tilde.toOpen ((ModuleCat.of (CommRingCat.of B) M).symmetricPower d) ⊤).hom.map_smul
      b z
    have h2 := ((TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d
      (ModuleCat.of (CommRingCat.of B) M)).hom.val.app (op ⊤)).hom.map_smul
      ((Spec (CommRingCat.of B)).presheaf.map
        (⊤ : (Spec (CommRingCat.of B)).Opens).leTop.op ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b))
      ((tilde.toOpen ((ModuleCat.of (CommRingCat.of B) M).symmetricPower d) ⊤).hom z)
    exact (congrArg ((TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d
      (ModuleCat.of (CommRingCat.of B) M)).hom.val.app (op ⊤)).hom h1).trans
      (h2.trans (congrArg (fun s ↦ s • ((TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d
        (ModuleCat.of (CommRingCat.of B) M)).hom.val.app (op ⊤)).hom
          ((tilde.toOpen ((ModuleCat.of (CommRingCat.of B) M).symmetricPower d) ⊤).hom z))
        (hρ b)))
  · intro l h1 h2 hl
    subst hl
    exact (SheafOfModules.symmetricPowerUnit_app (R := (Spec (CommRingCat.of B)).sheaf) l.length
      (tilde (ModuleCat.of (CommRingCat.of B) M)) (op ⊤) _).trans
      (TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso_hom_toOpen_prod
        (ModuleCat.of (CommRingCat.of B) M) ⊤ l).symm
/-- The dual pullback comparison of a finite locally free sheaf, with the identifications of the
underlying sheaves of its pullbacks, is the internal-Hom comparison of pullback followed by
`g^* 𝒪_X ≅ 𝒪_Y`. -/
private theorem eqToHom_pullbackDualIso_eqToHom {X Y : Scheme.{u}} (g : Y ⟶ X)
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X) :
    eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≫
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso g E).hom.hom ≫
        eqToHom (congrArg (SheafOfModules.dual (R := Y.sheaf))
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E)) =
      ((Scheme.Modules.pullback g).ihomComparison E.obj).app (𝟙_ X.Modules) ≫
        (ihom ((Scheme.Modules.pullback g).obj E.obj)).map
          (Scheme.Modules.pullbackObjUnitIso g).hom := by
  rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom]
  refine (eqToHom_comp_iff _ _ _).mpr ?_
  refine (comp_eqToHom_iff _ _ _).mpr ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- The morphism from the structure sheaf of an associated global section `n` of `N~` is the
identification of the structure sheaf with `R~` followed by `tilde` of `r ↦ r • n`. -/
private theorem unitHomEquivTop_symm_tilde_toOpen {R : CommRingCat.{u}} (N : ModuleCat.{u} R)
    (n : N) :
    (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (tilde N)).symm
        (tilde.toOpen N ⊤ n) =
      tildeSelf.inv ≫ tilde.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R N n)) := by
  apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (tilde N)).symm_apply_eq.mpr
  refine Eq.trans ?_ (Scheme.Modules.unitHomEquivTop_comp _ _ _).symm
  have h1 : (tilde.toOpen (ModuleCat.of R R) ⊤).hom (1 : R) = (Scheme.ΓSpecIso R).inv 1 :=
    Stacks.Conormal.AffineModel.toOpen_top_eq_ΓSpecIso_inv R (1 : R)
  have h2 := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R N n)) ⊤ (1 : R)
  rw [h1, map_one] at h2
  have h3 : (ModuleCat.ofHom (LinearMap.toSpanSingleton R N n)).hom (1 : R) = n := by simp
  refine (congrArg (tilde.toOpen N ⊤).hom h3.symm).trans (h2.symm.trans ?_)
  exact congrArg (Scheme.Modules.Hom.app (tilde.map (ModuleCat.ofHom
    (LinearMap.toSpanSingleton R N n))) ⊤)
      (Scheme.Modules.unitHomEquivTop_apply (tilde (ModuleCat.of R R)) tildeSelf.inv).symm

/-- On an affine scheme, the transpose of `ρ ≫ φ~` read through the affine dual comparison is
the associated section of `φ`. -/
private theorem curry_tilde_finiteProjectiveEquivDualIso {R : CommRingCat.{u}}
    (M : (TauCeti.finiteProjectiveModules R).FullSubcategory) (φ : Module.Dual R M.obj) :
    curry ((ρ_ (tilde M.obj)).hom ≫
        tilde.map (ModuleCat.ofHom φ : M.obj ⟶ ModuleCat.of R R) ≫ tildeSelf.hom) ≫
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso
          R M).inv.hom =
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          (tilde (ModuleCat.of R (Module.Dual R M.obj)))).symm
        (tilde.toOpen (ModuleCat.of R (Module.Dual R M.obj)) ⊤ φ) := by
  letI : (tilde.functor R).Monoidal := TauCeti.AlgebraicGeometry.tildeMonoidal
  have hinv : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso
        R M).hom.hom ≫
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso
        R M).inv.hom = 𝟙 _ := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]
    rfl
  suffices h : curry ((ρ_ (tilde M.obj)).hom ≫
        tilde.map (ModuleCat.ofHom φ : M.obj ⟶ ModuleCat.of R R) ≫ tildeSelf.hom) =
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          (tilde (ModuleCat.of R (Module.Dual R M.obj)))).symm
        (tilde.toOpen (ModuleCat.of R (Module.Dual R M.obj)) ⊤ φ) ≫
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso
        R M).hom.hom by
    rw [h]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _))
  have hmod : ModuleCat.ofHom (LinearMap.toSpanSingleton R (Module.Dual R M.obj) φ) ≫
      (ModuleCat.homLinearEquiv.toModuleIso :
        (ihom M.obj).obj (𝟙_ (ModuleCat.{u} R)) ≅ ModuleCat.of R (Module.Dual R M.obj)).inv =
      curry ((ρ_ M.obj).hom ≫ (ModuleCat.ofHom φ : M.obj ⟶ 𝟙_ (ModuleCat.{u} R))) := by
    refine ((MonoidalClosed.curry_eq_iff _ _).mpr ?_).symm
    refine ModuleCat.hom_ext (TensorProduct.ext' fun m r ↦ ?_)
    exact (congrArg φ (ModuleCat.MonoidalCategory.rightUnitor_hom_apply m r)).trans
      ((map_smul φ r m).trans (ModuleCat.monoidalClosed_uncurry
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R (Module.Dual R M.obj) φ) ≫
          (ModuleCat.homLinearEquiv.toModuleIso :
            (ihom M.obj).obj (𝟙_ (ModuleCat.{u} R)) ≅ ModuleCat.of R (Module.Dual R M.obj)).inv)
        m r).symm)
  have hmap : (tilde.functor R).map
        (curry ((ρ_ M.obj).hom ≫ (ModuleCat.ofHom φ : M.obj ⟶ 𝟙_ (ModuleCat.{u} R)))) =
      (tilde.functor R).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R (Module.Dual R M.obj) φ)) ≫
        (tilde.functor R).map (ModuleCat.homLinearEquiv.toModuleIso :
          (ihom M.obj).obj (𝟙_ (ModuleCat.{u} R)) ≅ ModuleCat.of R (Module.Dual R M.obj)).inv :=
    (congrArg (tilde.functor R).map hmod.symm).trans (Functor.map_comp _ _ _)
  have core := curry_rightUnitor_map_ihomComparison (tilde.functor R)
    (ModuleCat.ofHom φ : M.obj ⟶ 𝟙_ (ModuleCat.{u} R))
  rw [TauCeti.AlgebraicGeometry.tilde_ε, TauCeti.AlgebraicGeometry.tilde_η, hmap] at core
  rw [unitHomEquivTop_symm_tilde_toOpen,
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso_hom_hom,
    TauCeti.AlgebraicGeometry.tilde_η]
  exact core.symm.trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (Category.assoc _ _ _).symm)

/-- Morphisms out of the module associated with `R ⊗[k] V` agree once they agree on the associated
sections of the tensors `1 ⊗ v`. -/
private theorem tilde_baseChange_hom_ext {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {V : Type u} [AddCommGroup V] [Module k V] {N : (Spec (CommRingCat.of R)).Modules}
    (f g : tilde (ModuleCat.of (CommRingCat.of R) (R ⊗[k] V)) ⟶ N)
    (h : ∀ v : V, f.val.app (op ⊤)
        ((tilde.toOpen (ModuleCat.of (CommRingCat.of R) (R ⊗[k] V)) ⊤).hom ((1 : R) ⊗ₜ[k] v)) =
      g.val.app (op ⊤)
        ((tilde.toOpen (ModuleCat.of (CommRingCat.of R) (R ⊗[k] V)) ⊤).hom ((1 : R) ⊗ₜ[k] v))) :
    f = g := by
  apply (tilde.adjunction.homEquiv _ _).injective
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    have hbv : (b ⊗ₜ[k] v : R ⊗[k] V) = b • ((1 : R) ⊗ₜ[k] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hbv, map_smul, map_smul]
    congr 1
    exact h v
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- On an affine test scheme over `k`, the pulled-back functional of a constant covector `ℓ`,
read through a normalized identification of the pulled-back trivial sheaf with `(B ⊗ V)~`, is
`tilde` of the base change of `ℓ`. -/
private theorem pullback_constant_functional_affine {k B : Type u} [CommRing k] [CommRing B]
    [Algebra k B] {V : Type u} [AddCommGroup V] [Module k V]
    {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) (g : Spec (CommRingCat.of B) ⟶ X)
    (hg : g ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (eT : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback q).obj
        (tilde (ModuleCat.of (CommRingCat.of k) V))) ≅
      tilde (ModuleCat.of (CommRingCat.of B) (B ⊗[k] V)))
    (heT : ∀ v : V,
      eT.hom.app ⊤ (g.pullbackSectionsLE ((Scheme.Modules.pullback q).obj
          (tilde (ModuleCat.of (CommRingCat.of k) V))) (q ⁻¹ᵁ ⊤) ⊤ le_top
        (q.pullbackSections (tilde (ModuleCat.of (CommRingCat.of k) V)) ⊤
          ((tilde.toOpen (ModuleCat.of (CommRingCat.of k) V) ⊤).hom v))) =
        (tilde.toOpen (ModuleCat.of (CommRingCat.of B) (B ⊗[k] V)) ⊤).hom
          ((1 : B) ⊗ₜ[k] v))
    (ℓ : Module.Dual k V)
    (a : (Scheme.Modules.pullback q).obj (tilde (ModuleCat.of (CommRingCat.of k) V)) ⟶
      𝟙_ X.Modules)
    (ha : ∀ v : V,
      ((((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).trans
          (Scheme.Hom.tildeHomPushforwardEquiv q (ModuleCat.of (CommRingCat.of k) V))) a) v =
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appTop).hom) (ℓ v)) :
    eT.inv ≫ (Scheme.Modules.pullback g).map a ≫ (Scheme.Modules.pullbackObjUnitIso g).hom =
      tilde.map (ModuleCat.ofHom (Module.Dual.baseChange B ℓ) :
          ModuleCat.of (CommRingCat.of B) (B ⊗[k] V) ⟶ ModuleCat.of (CommRingCat.of B) (CommRingCat.of B)) ≫
        tildeSelf.hom := by
  refine tilde_baseChange_hom_ext _ _ (fun v ↦ ?_)
  have hring : ∀ c : k, (g.appLE (q ⁻¹ᵁ ⊤) ⊤ le_top)
      ((X.presheaf.map (homOfLE le_top : q ⁻¹ᵁ ⊤ ⟶ ⊤).op)
        ((((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appTop).hom) c)) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap k B c) := by
    intro c
    have h1 := Scheme.Hom.appLE_appLE_eq_app g q (U := ⊤) (V := q ⁻¹ᵁ ⊤) le_rfl le_top
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)
    have h2 := congrArg (fun φ => φ.hom c)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k B)))
    have h3 : (g ≫ q).appTop = (Spec.map (CommRingCat.ofHom (algebraMap k B))).appTop := by
      rw [hg]
    exact h1.trans ((congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))
      h3).trans h2.symm)
  have hR : (tilde.map (ModuleCat.ofHom (Module.Dual.baseChange B ℓ) :
          ModuleCat.of (CommRingCat.of B) (B ⊗[k] V) ⟶ ModuleCat.of (CommRingCat.of B) (CommRingCat.of B)) ≫
        tildeSelf.hom).val.app (op ⊤)
        ((tilde.toOpen (ModuleCat.of (CommRingCat.of B) (B ⊗[k] V)) ⊤).hom ((1 : B) ⊗ₜ[k] v)) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap k B (ℓ v)) := by
    refine (TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen _ ⊤ _).trans ?_
    show (tilde.toOpen (ModuleCat.of (CommRingCat.of B) (CommRingCat.of B)) ⊤).hom
      ((Module.Dual.baseChange B ℓ) ((1 : B) ⊗ₜ[k] v)) = _
    rw [Module.Dual.baseChange_apply_tmul,
      Stacks.Conormal.AffineModel.toOpen_top_eq_ΓSpecIso_inv, Algebra.algebraMap_eq_smul_one]
  have hS : eT.inv.app ⊤
      ((tilde.toOpen (ModuleCat.of (CommRingCat.of B) (B ⊗[k] V)) ⊤).hom ((1 : B) ⊗ₜ[k] v)) =
      g.pullbackSectionsLE ((Scheme.Modules.pullback q).obj
          (tilde (ModuleCat.of (CommRingCat.of k) V))) (q ⁻¹ᵁ ⊤) ⊤ le_top
        (q.pullbackSections (tilde (ModuleCat.of (CommRingCat.of k) V)) ⊤
          ((tilde.toOpen (ModuleCat.of (CommRingCat.of k) V) ⊤).hom v)) :=
    (congrArg (eT.inv.app ⊤) (heT v)).symm.trans congr($(eT.hom_inv_id).app ⊤
      (g.pullbackSectionsLE ((Scheme.Modules.pullback q).obj
          (tilde (ModuleCat.of (CommRingCat.of k) V))) (q ⁻¹ᵁ ⊤) ⊤ le_top
        (q.pullbackSections (tilde (ModuleCat.of (CommRingCat.of k) V)) ⊤
          ((tilde.toOpen (ModuleCat.of (CommRingCat.of k) V) ⊤).hom v))))
  have hN := Scheme.Hom.pullbackSectionsLE_naturality (g := g)
    (M := (Scheme.Modules.pullback q).obj (tilde (ModuleCat.of (CommRingCat.of k) V)))
    (U := q ⁻¹ᵁ ⊤) (V := ⊤) (hV := le_top) a
    (q.pullbackSections (tilde (ModuleCat.of (CommRingCat.of k) V)) ⊤
      ((tilde.toOpen (ModuleCat.of (CommRingCat.of k) V) ⊤).hom v))
  have hA : a.app (q ⁻¹ᵁ ⊤) (q.pullbackSections (tilde (ModuleCat.of (CommRingCat.of k) V)) ⊤
      ((tilde.toOpen (ModuleCat.of (CommRingCat.of k) V) ⊤).hom v)) =
      X.presheaf.map (homOfLE le_top : q ⁻¹ᵁ ⊤ ⟶ ⊤).op
        ((((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appTop).hom) (ℓ v)) := by
    have h := ha v
    rw [Equiv.trans_apply, Scheme.Hom.tildeHomPushforwardEquiv_apply] at h
    replace h := (Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv q).symm_apply_eq.mp h
    exact (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply q a ⊤
      ((tilde.toOpen (ModuleCat.of (CommRingCat.of k) V) ⊤).hom v)).symm.trans
      (h.trans ((Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_apply q _).trans
        (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply q ⊤ _)))
  have hU : ∀ r : Γ(X, q ⁻¹ᵁ ⊤),
      (Scheme.Modules.pullbackObjUnitIso g).hom.app ⊤
        (g.pullbackSectionsLE (𝟙_ X.Modules) (q ⁻¹ᵁ ⊤) ⊤ le_top r) =
      g.appLE (q ⁻¹ᵁ ⊤) ⊤ le_top r := by
    intro r
    have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε g (q ⁻¹ᵁ ⊤) r
    simp only [Scheme.Modules.sectionsFunctor_ε] at hε
    refine (congrArg (Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso g).hom ⊤)
      (Scheme.Hom.pullbackSectionsLE_apply g (𝟙_ X.Modules) (q ⁻¹ᵁ ⊤) ⊤ le_top r)).trans ?_
    exact (PresheafOfModules.naturality_apply (Scheme.Modules.pullbackObjUnitIso g).hom.val
      (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤ g ⁻¹ᵁ (q ⁻¹ᵁ ⊤))).op
      (g.pullbackSections (𝟙_ X.Modules) (q ⁻¹ᵁ ⊤) r)).trans
      (congrArg ((Spec (CommRingCat.of B)).presheaf.map
        (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤ g ⁻¹ᵁ (q ⁻¹ᵁ ⊤))).op) hε)
  have hL : (eT.inv ≫ (Scheme.Modules.pullback g).map a ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom).val.app (op ⊤)
        ((tilde.toOpen (ModuleCat.of (CommRingCat.of B) (B ⊗[k] V)) ⊤).hom ((1 : B) ⊗ₜ[k] v)) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap k B (ℓ v)) := by
    refine (congrArg ((Scheme.Modules.pullbackObjUnitIso g).hom.app ⊤)
      ((congrArg (((Scheme.Modules.pullback g).map a).app ⊤) hS).trans hN)).trans ?_
    rw [hA, hU, hring]
  exact hL.trans hR.symm

/-- Replacing a factor by an equal composite inside a composite of three morphisms. -/
private theorem comp_comp_eq_of_eq_comp {C : Type*} [Category C] {O A₁ A₂ A₃ A₃' : C}
    (i : O ⟶ A₁) (m : A₁ ⟶ A₂) {Φ : A₂ ⟶ A₃} {c : A₂ ⟶ A₃'} {η' : A₃' ⟶ A₃} {c₁ : O ⟶ A₃}
    (hΦ : Φ = c ≫ η') (h₁ : i ≫ m ≫ c ≫ η' = c₁) : i ≫ m ≫ Φ = c₁ := by
  rw [hΦ, h₁]

/-- Extending an identity of composites by two further factors. -/
private theorem comp_chain_eq {C : Type*} [Category C] {O A₁ A₂ A₃ A₄ A₅ : C}
    {i : O ⟶ A₁} {m : A₁ ⟶ A₂} {Φ : A₂ ⟶ A₃} {P : A₃ ⟶ A₄} {Q : A₄ ⟶ A₅}
    {c₁ : O ⟶ A₃} {c₂ : O ⟶ A₄} {r : O ⟶ A₅}
    (h₁ : i ≫ m ≫ Φ = c₁) (h₂ : c₁ ≫ P = c₂) (h₃ : c₂ ≫ Q = r) :
    i ≫ m ≫ Φ ≫ P ≫ Q = r := by
  rw [← h₃, ← h₂, ← h₁]
  simp only [Category.assoc]

/-- Transporting a functional along a commutative square of isomorphisms. -/
private theorem iso_square_comp {C : Type*} [Category C] {P₁ T₁ P₂ T₂ P₃ T₃ O : C}
    (eS : P₁ ≅ T₁) (eT : P₂ ≅ T₂) {s : T₁ ⟶ T₂} {mi : P₁ ⟶ P₂} {ma : P₂ ⟶ P₃} {u : P₃ ⟶ O}
    {b : T₂ ⟶ T₃} {t : T₃ ⟶ O} {l : T₁ ⟶ T₃}
    (hsq : eS.hom ≫ s = mi ≫ eT.hom) (hb : eT.inv ≫ ma ≫ u = b ≫ t) (hl : s ≫ b = l) :
    eS.inv ≫ (mi ≫ ma) ≫ u = l ≫ t := by
  have h : eS.inv ≫ mi = s ≫ eT.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hsq, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  calc eS.inv ≫ (mi ≫ ma) ≫ u = (eS.inv ≫ mi) ≫ ma ≫ u := by simp only [Category.assoc]
    _ = s ≫ eT.inv ≫ ma ≫ u := by rw [h, Category.assoc]
    _ = s ≫ b ≫ t := by rw [hb]
    _ = l ≫ t := by rw [← Category.assoc, hl]

/-- Sections of a composite of three morphisms of modules are computed one factor at a time. -/
private theorem app_comp_comp_apply {X : Scheme.{u}} {M₀ M₁ M₂ M₃ : X.Modules}
    (a : M₀ ⟶ M₁) (b : M₁ ⟶ M₂) (c : M₂ ⟶ M₃) (U : X.Opens) (y : Γ(M₀, U)) :
    Scheme.Modules.Hom.app (a ≫ b ≫ c) U y =
      Scheme.Modules.Hom.app c U (Scheme.Modules.Hom.app b U (Scheme.Modules.Hom.app a U y)) := by
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]

/-- Sections of a composite of four morphisms of modules are computed one factor at a time. -/
private theorem app_comp_comp_comp_apply {X : Scheme.{u}} {M₀ M₁ M₂ M₃ M₄ : X.Modules}
    (a : M₀ ⟶ M₁) (b : M₁ ⟶ M₂) (c : M₂ ⟶ M₃) (e : M₃ ⟶ M₄) (U : X.Opens) (y : Γ(M₀, U)) :
    Scheme.Modules.Hom.app (a ≫ b ≫ c ≫ e) U y =
      Scheme.Modules.Hom.app e U (Scheme.Modules.Hom.app c U
        (Scheme.Modules.Hom.app b U (Scheme.Modules.Hom.app a U y))) := by
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]

/-- The pulled-back symmetric-power comparison followed by three symmetric-power maps, on the
pullback of a sheafified symmetric tensor of global sections. -/
private theorem pullbackSymmetricPowerComparison_comp_map_pullbackSections_unit
    {X Y : Scheme.{u}} (g : Y ⟶ X) (d : ℕ) (N : X.Modules) {A₂ A₃ A₄ : Y.Modules}
    (Φ₁ : (Scheme.Modules.pullback g).obj N ⟶ A₂) (Φ₂ : A₂ ⟶ A₃) (Φ₃ : A₃ ⟶ A₄)
    (x : (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (op ⊤)).symmetricPower d) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackSymmetricPowerComparison g d).app N ≫
        (SheafOfModules.symmetricPower Y.sheaf d).map Φ₁ ≫
        (SheafOfModules.symmetricPower Y.sheaf d).map Φ₂ ≫
        (SheafOfModules.symmetricPower Y.sheaf d).map Φ₃) ⊤
        (g.pullbackSections ((SheafOfModules.symmetricPower X.sheaf d).obj N) ⊤
          (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
            (SheafOfModules.symmetricPowerUnit d N) (op ⊤) x)) =
      PresheafOfModules.Hom.app' (R := Y.sheaf.obj) (SheafOfModules.symmetricPowerUnit d A₄) (op ⊤)
        (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
          ((PresheafOfModulesOfCommRing.symmetricPower d).map Φ₃.val) (op ⊤)
          (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
            ((PresheafOfModulesOfCommRing.symmetricPower d).map Φ₂.val) (op ⊤)
            (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
              ((PresheafOfModulesOfCommRing.symmetricPower d).map Φ₁.val) (op ⊤)
              (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
                ((ModuleCat.semilinearMapAddEquiv
                  ((TauCeti.SheafOfModules.commRingCatHom g.toRingCatSheafHom).app (op ⊤)).hom
                  (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (op ⊤))
                  (PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) ((Scheme.Modules.pullback g).obj N).val
                    (op (g ⁻¹ᵁ ⊤)))).symm
                  (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op ⊤))) d x)))) := by
  refine (app_comp_comp_comp_apply _ _ _ _ ⊤ _).trans ?_
  have h₀ := pullbackSymmetricPowerComparison_pullbackSections_unit g d N x
  have h₁ := symmetricPower_map_app_symmetricPowerUnit d Φ₁ ⊤
    (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
        ((ModuleCat.semilinearMapAddEquiv
          ((TauCeti.SheafOfModules.commRingCatHom g.toRingCatSheafHom).app (op ⊤)).hom
          (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (op ⊤))
          (PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) ((Scheme.Modules.pullback g).obj N).val
            (op (g ⁻¹ᵁ ⊤)))).symm
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op ⊤))) d x)
  have h₂ := symmetricPower_map_app_symmetricPowerUnit d Φ₂ ⊤
    (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
      ((PresheafOfModulesOfCommRing.symmetricPower d).map Φ₁.val) (op ⊤)
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
        ((ModuleCat.semilinearMapAddEquiv
          ((TauCeti.SheafOfModules.commRingCatHom g.toRingCatSheafHom).app (op ⊤)).hom
          (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (op ⊤))
          (PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) ((Scheme.Modules.pullback g).obj N).val
            (op (g ⁻¹ᵁ ⊤)))).symm
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op ⊤))) d x))
  have h₃ := symmetricPower_map_app_symmetricPowerUnit d Φ₃ ⊤
    (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
      ((PresheafOfModulesOfCommRing.symmetricPower d).map Φ₂.val) (op ⊤)
      (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
        ((PresheafOfModulesOfCommRing.symmetricPower d).map Φ₁.val) (op ⊤)
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
        ((ModuleCat.semilinearMapAddEquiv
          ((TauCeti.SheafOfModules.commRingCatHom g.toRingCatSheafHom).app (op ⊤)).hom
          (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (op ⊤))
          (PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) ((Scheme.Modules.pullback g).obj N).val
            (op (g ⁻¹ᵁ ⊤)))).symm
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op ⊤))) d x)))
  have e₀ := congrArg (fun t ↦ Scheme.Modules.Hom.app
      ((SheafOfModules.symmetricPower Y.sheaf d).map Φ₁) ⊤ t) h₀
  have e₁ := congrArg (fun t ↦ Scheme.Modules.Hom.app
      ((SheafOfModules.symmetricPower Y.sheaf d).map Φ₂) ⊤ t) (e₀.trans h₁)
  have e₂ := congrArg (fun t ↦ Scheme.Modules.Hom.app
      ((SheafOfModules.symmetricPower Y.sheaf d).map Φ₃) ⊤ t) (e₁.trans h₂)
  exact e₂.trans h₃

/-- Affine evaluation of a pulled-back form section: for an affine test map
`g : Spec B ⟶ X` over `k`, with a normalized inclusion square identifying the
pullback of `S` with `tilde W` for a submodule `W` of `B ⊗[k] V`, the pullback
of `formSection`, transported through the symmetric-power pullback comparison,
the dual pullback comparison, the dual of the identification of `S`, and the
affine dual comparison, agrees at `1` with `tildeSymmetricPowerIso` applied to
the restricted form `SymmetricAlgebra.lift ... F` in `Sym B (Dual B W)`. -/
@[blueprint "affine_pullback_form_section_eval"]
theorem affinePullbackFormSectionEval
    {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [Module.Projective k V]
    {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k))
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X)
    (inc : E.obj ⟶ (Scheme.Modules.pullback q).obj
      (tilde (ModuleCat.of (CommRingCat.of k) V)))
    (d : ℕ) (F : SymmetricAlgebra k (Module.Dual k V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k V) d)
    (g : Spec (CommRingCat.of B) ⟶ X)
    (hg : g ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (W : Submodule B (B ⊗[k] V)) [Module.Finite B W] [Module.Projective B W]
    (eS : (Scheme.Modules.pullback g).obj E.obj ≅
      tilde (ModuleCat.of (CommRingCat.of B) W))
    (eT : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback q).obj
        (tilde (ModuleCat.of (CommRingCat.of k) V))) ≅
      tilde (ModuleCat.of (CommRingCat.of B) (B ⊗[k] V)))
    (hsq : eS.hom ≫ tilde.map (ModuleCat.ofHom W.subtype) =
      (Scheme.Modules.pullback g).map inc ≫ eT.hom)
    (heT : ∀ v : V,
      eT.hom.app ⊤ (g.pullbackSectionsLE ((Scheme.Modules.pullback q).obj
          (tilde (ModuleCat.of (CommRingCat.of k) V))) (q ⁻¹ᵁ ⊤) ⊤ le_top
        (q.pullbackSections (tilde (ModuleCat.of (CommRingCat.of k) V)) ⊤
          ((tilde.toOpen (ModuleCat.of (CommRingCat.of k) V) ⊤).hom v))) =
        (tilde.toOpen (ModuleCat.of (CommRingCat.of B) (B ⊗[k] V)) ⊤).hom
          ((1 : B) ⊗ₜ[k] v)) :
    let Wfp : (TauCeti.finiteProjectiveModules B).FullSubcategory :=
      ⟨ModuleCat.of (CommRingCat.of B) W,
        TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
    let DualW : ModuleCat.{u} (CommRingCat.of B) :=
      ModuleCat.of (CommRingCat.of B) (Module.Dual B W)
    let L : Module.Dual k V →ₗ[k] Module.Dual B W :=
      { toFun := fun ℓ => (Module.Dual.baseChange B ℓ).comp W.subtype
        map_add' := fun ℓ μ => by ext x; simp
        map_smul' := fun c ℓ => by
          ext x
          simp }
    (Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map (formSection q V E.obj inc d F hF) ≫
        (Scheme.Modules.pullbackSymmetricPowerComparison g d).app
          (SheafOfModules.dual (R := X.sheaf) E.obj) ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).map
          (eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
              g E.dual).symm ≫
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso g E).hom.hom ≫
            eqToHom (congrArg (SheafOfModules.dual (R := (Spec (CommRingCat.of B)).sheaf))
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E))) ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).map
          ((pre eS.inv).app (𝟙_ (Spec (CommRingCat.of B)).Modules)) ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).map
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso
            (CommRingCat.of B) Wfp).inv.hom
      =
    (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (tilde (DualW.symmetricPower d))).symm
        ((tilde.toOpen (DualW.symmetricPower d) ⊤).hom
          ⟨SymmetricAlgebra.lift (R := k)
            ((SymmetricAlgebra.ι B (Module.Dual B W)).restrictScalars k ∘ₗ L) F, by
            rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hF
            induction hF using Submodule.span_induction with
            | mem x hx =>
              obtain ⟨l, hl, rfl⟩ := hx
              rw [map_list_prod]
              subst hl
              simp only [List.map_map, Function.comp_def, SymmetricAlgebra.lift_ι_apply,
                LinearMap.comp_apply, LinearMap.restrictScalars_apply]
              have hmem := TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule B
                (Module.Dual B W) (l.map L)
              simpa only [List.map_map, Function.comp_def, List.length_map] using hmem
            | zero => simp
            | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
            | smul r x _ ih =>
              rw [map_smul]
              exact Submodule.smul_mem _ _ ih⟩) ≫
      (TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d DualW).hom := by
  intro Wfp DualW L
  -- The ring map on global sections induced by `g` is compatible with `k → B`.
  have hring : ∀ c : k, (g.app ⊤).hom
      ((((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appTop).hom) c) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap k B c) := by
    intro c
    have h1 := congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))
      (Scheme.Hom.comp_appTop g q)
    have h2 := congrArg (fun φ ↦ φ.hom c)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k B)))
    simp only [hg] at h1
    exact h1.symm.trans h2.symm
  let Φ₁ := eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
      g E.dual).symm ≫
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso g E).hom.hom ≫
    eqToHom (congrArg (SheafOfModules.dual (R := (Spec (CommRingCat.of B)).sheaf))
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g E))
  let Φ₂ := (pre eS.inv).app (𝟙_ (Spec (CommRingCat.of B)).Modules)
  let Φ₃ := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso
    (CommRingCat.of B) Wfp).inv.hom
  let f₀ := constantDualSection q V
  let f₁ := (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
    ((pre inc).app (𝟙_ X.Modules)).val (op ⊤)).hom
  let f₂ := (ModuleCat.semilinearMapAddEquiv
      ((TauCeti.SheafOfModules.commRingCatHom g.toRingCatSheafHom).app (op ⊤)).hom
      (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) (SheafOfModules.dual (R := X.sheaf) E.obj).val (op ⊤))
      (PresheafOfModulesOfCommRing.obj (R := (Spec (CommRingCat.of B)).sheaf.obj) ((Scheme.Modules.pullback g).obj (SheafOfModules.dual (R := X.sheaf) E.obj)).val
        (op (g ⁻¹ᵁ ⊤)))).symm
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (SheafOfModules.dual (R := X.sheaf) E.obj)).val.app (op ⊤))
  let f₃ := (PresheafOfModules.Hom.app' (R := (Spec (CommRingCat.of B)).sheaf.obj)
    Φ₁.val (op ⊤)).hom
  let f₄ := (PresheafOfModules.Hom.app' (R := (Spec (CommRingCat.of B)).sheaf.obj)
    Φ₂.val (op ⊤)).hom
  let f₅ := (PresheafOfModules.Hom.app' (R := (Spec (CommRingCat.of B)).sheaf.obj)
    Φ₃.val (op ⊤)).hom
  let Θ := (SymmetricAlgebra.mapₛₗ f₅).comp ((SymmetricAlgebra.mapₛₗ f₄).comp
    ((SymmetricAlgebra.mapₛₗ f₃).comp ((SymmetricAlgebra.mapₛₗ f₂).comp
      ((SymmetricAlgebra.mapₛₗ f₁).comp (SymmetricAlgebra.mapₛₗ f₀)))))
  -- The degree-one comparison, for morphisms out of the structure sheaf.
  have hdeg1 : ∀ ℓ : Module.Dual k V,
      ∀ a : (Scheme.Modules.pullback q).obj (tilde (ModuleCat.of (CommRingCat.of k) V)) ⟶
          𝟙_ X.Modules,
      (∀ v : V,
        ((((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).trans
            (Scheme.Hom.tildeHomPushforwardEquiv q (ModuleCat.of (CommRingCat.of k) V))) a) v =
          (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appTop).hom) (ℓ v)) →
      (Scheme.Modules.pullbackObjUnitIso g).inv ≫
          (Scheme.Modules.pullback g).map (curry ((ρ_ E.obj).hom ≫ inc ≫ a)) ≫ Φ₁ ≫ Φ₂ ≫ Φ₃ =
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            (tilde DualW)).symm ((tilde.toOpen DualW ⊤).hom (L ℓ)) := by
    intro ℓ a ha
    have hmap : tilde.map (ModuleCat.ofHom W.subtype) ≫
        tilde.map (ModuleCat.ofHom (Module.Dual.baseChange B ℓ) :
          ModuleCat.of (CommRingCat.of B) (B ⊗[k] V) ⟶
            ModuleCat.of (CommRingCat.of B) (CommRingCat.of B)) =
        tilde.map (ModuleCat.ofHom (L ℓ) : ModuleCat.of (CommRingCat.of B) W ⟶
          ModuleCat.of (CommRingCat.of B) (CommRingCat.of B)) :=
      ((tilde.functor (CommRingCat.of B)).map_comp _ _).symm
    have h₂ := iso_square_comp eS eT hsq
      (pullback_constant_functional_affine q g hg eT heT ℓ a ha) hmap
    have h₂' : eS.inv ≫ (Scheme.Modules.pullback g).map (inc ≫ a) ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom =
        tilde.map (ModuleCat.ofHom (L ℓ) : ModuleCat.of (CommRingCat.of B) W ⟶
          ModuleCat.of (CommRingCat.of B) (CommRingCat.of B)) ≫ tildeSelf.hom :=
      (congrArg (fun t ↦ eS.inv ≫ t ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
        ((Scheme.Modules.pullback g).map_comp inc a)).trans h₂
    have h₃ := (curry_rightUnitor_comp_pre_app eS.inv
      ((Scheme.Modules.pullback g).map (inc ≫ a) ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom)).trans
      (congrArg (fun t ↦ curry ((ρ_ (tilde (ModuleCat.of (CommRingCat.of B) W))).hom ≫ t)) h₂')
    have h₄ : curry ((ρ_ (tilde (ModuleCat.of (CommRingCat.of B) W))).hom ≫
          tilde.map (ModuleCat.ofHom (L ℓ) : ModuleCat.of (CommRingCat.of B) W ⟶
            ModuleCat.of (CommRingCat.of B) (CommRingCat.of B)) ≫ tildeSelf.hom) ≫ Φ₃ =
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          (tilde DualW)).symm ((tilde.toOpen DualW ⊤).hom (L ℓ)) :=
      curry_tilde_finiteProjectiveEquivDualIso (R := CommRingCat.of B)
        ⟨ModuleCat.of (CommRingCat.of B) W,
          TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩ (L ℓ)
    have h₁ := curry_rightUnitor_map_ihomComparison (Scheme.Modules.pullback g) (inc ≫ a)
    rw [Scheme.Modules.pullback_ε, Scheme.Modules.pullback_η] at h₁
    have hΦ := eqToHom_pullbackDualIso_eqToHom g E
    have k₁ : (Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map (curry ((ρ_ E.obj).hom ≫ inc ≫ a)) ≫ Φ₁ =
        curry ((ρ_ ((Scheme.Modules.pullback g).obj E.obj)).hom ≫
          (Scheme.Modules.pullback g).map (inc ≫ a) ≫
            (Scheme.Modules.pullbackObjUnitIso g).hom) :=
      comp_comp_eq_of_eq_comp _ _ hΦ h₁
    exact comp_chain_eq k₁ h₃ h₄
  -- The degree-one comparison on global sections.
  have hdeg : ∀ ℓ : Module.Dual k V,
      f₅ (f₄ (f₃ (f₂ (f₁ (f₀ ℓ))))) = (tilde.toOpen DualW ⊤).hom (L ℓ) := by
    intro ℓ
    obtain ⟨a, ha₁, ha₂⟩ := constantDualSection_exists_curry_apply q V ℓ
    have hX := (congrArg (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _)
      (curry_rightUnitor_comp_pre_app inc a).symm).trans
      ((Scheme.Modules.unitHomEquivTop_comp _ _ _).trans
        (congrArg (fun t ↦ Scheme.Modules.Hom.app ((pre inc).app (𝟙_ X.Modules)) ⊤ t)
          ((Scheme.Modules.unitHomEquivTop_apply _ _).trans ha₁)))
    have hm := (congrArg (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
      (tilde DualW)) (hdeg1 ℓ a ha₂)).trans (Equiv.apply_symm_apply _ _)
    refine Eq.trans ?_ hm
    refine Eq.symm ((congrArg (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
      (tilde DualW)) (Category.assoc _ _ _).symm).trans
      ((Scheme.Modules.unitHomEquivTop_comp _ _ _).trans ?_))
    let M : X.Modules := (ihom E.obj).obj (𝟙_ X.Modules)
    let f : 𝟙_ X.Modules ⟶ M := curry ((ρ_ E.obj).hom ≫ inc ≫ a)
    have hsec :
        AlgebraicGeometry.Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback g).obj M)
            ((Scheme.Modules.pullbackObjUnitIso g).inv ≫ (Scheme.Modules.pullback g).map f) =
          g.pullbackSections M ⊤ (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M f) := by
      refine (Equiv.eq_symm_apply _).mp ?_
      rw [AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_symm_pullbackSections]
      exact congrArg (fun t ↦ (Scheme.Modules.pullbackObjUnitIso g).inv ≫
          (Scheme.Modules.pullback g).map t)
        (Equiv.symm_apply_apply _ _).symm
    refine (congrArg (fun t ↦ Scheme.Modules.Hom.app (Φ₁ ≫ Φ₂ ≫ Φ₃) ⊤ t)
      (hsec.trans
        ((Scheme.Hom.pullbackSections_apply _ _ _ _).trans
          (congrArg (fun t ↦ Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) ⊤ t) hX)))).trans ?_
    refine (app_comp_comp_apply Φ₁ Φ₂ Φ₃ ⊤ _).trans ?_
    rfl
  have hι : ∀ p : Module.Dual k V, Θ (SymmetricAlgebra.ι k (Module.Dual k V) p) =
      SymmetricAlgebra.ι ((Spec (CommRingCat.of B)).presheaf.obj (op ⊤))
        (PresheafOfModulesOfCommRing.obj (R := (Spec (CommRingCat.of B)).presheaf)
          (tilde (ModuleCat.of (CommRingCat.of B) (Module.Dual B W))).val (op ⊤))
        (tilde.toOpen (ModuleCat.of (CommRingCat.of B) (Module.Dual B W)) ⊤ (L p)) := by
    intro p
    exact (congrArg (fun t ↦ SymmetricAlgebra.mapₛₗ f₅ (SymmetricAlgebra.mapₛₗ f₄
        (SymmetricAlgebra.mapₛₗ f₃ (SymmetricAlgebra.mapₛₗ f₂
          (SymmetricAlgebra.mapₛₗ f₁ t)))))
        (SymmetricAlgebra.mapₛₗ_ι f₀ p)).trans
      ((congrArg (fun t ↦ SymmetricAlgebra.mapₛₗ f₅ (SymmetricAlgebra.mapₛₗ f₄
        (SymmetricAlgebra.mapₛₗ f₃ (SymmetricAlgebra.mapₛₗ f₂ t))))
        (SymmetricAlgebra.mapₛₗ_ι f₁ _)).trans
      ((congrArg (fun t ↦ SymmetricAlgebra.mapₛₗ f₅ (SymmetricAlgebra.mapₛₗ f₄
        (SymmetricAlgebra.mapₛₗ f₃ t)))
        (SymmetricAlgebra.mapₛₗ_ι f₂ _)).trans
      ((congrArg (fun t ↦ SymmetricAlgebra.mapₛₗ f₅ (SymmetricAlgebra.mapₛₗ f₄ t))
        (SymmetricAlgebra.mapₛₗ_ι f₃ _)).trans
      ((congrArg (SymmetricAlgebra.mapₛₗ f₅)
        (SymmetricAlgebra.mapₛₗ_ι f₄ _)).trans
      ((SymmetricAlgebra.mapₛₗ_ι f₅ _).trans
        (congrArg (SymmetricAlgebra.ι _ _) (hdeg p)))))))
  have halg : ∀ c : k, Θ (algebraMap k _ c) =
      algebraMap ((Spec (CommRingCat.of B)).sheaf.obj.obj (op ⊤)) _
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap k B c)) := by
    intro c
    have e₂ := (congrArg (fun t ↦ SymmetricAlgebra.mapₛₗ f₂
        (SymmetricAlgebra.mapₛₗ f₁ t))
        (SymmetricAlgebra.mapₛₗ_algebraMap f₀ c)).trans
      ((congrArg (SymmetricAlgebra.mapₛₗ f₂)
        (SymmetricAlgebra.mapₛₗ_algebraMap f₁ _)).trans
        ((SymmetricAlgebra.mapₛₗ_algebraMap f₂ _).trans
          (congrArg (algebraMap _ _) (hring c))))
    exact (congrArg (fun t ↦ SymmetricAlgebra.mapₛₗ f₅ (SymmetricAlgebra.mapₛₗ f₄
        (SymmetricAlgebra.mapₛₗ f₃ t))) e₂).trans
      ((congrArg (fun t ↦ SymmetricAlgebra.mapₛₗ f₅ (SymmetricAlgebra.mapₛₗ f₄ t))
        (SymmetricAlgebra.mapₛₗ_algebraMap f₃ _)).trans
      ((congrArg (SymmetricAlgebra.mapₛₗ f₅)
        (SymmetricAlgebra.mapₛₗ_algebraMap f₄ _)).trans
        (SymmetricAlgebra.mapₛₗ_algebraMap f₅ _)))
  have hΘ : ∀ x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k V) d,
      Θ x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule _ _ d := fun x hx ↦
    TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule f₅
      (TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule f₄
        (TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule f₃
          (TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule f₂
            (TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule f₁
              (TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule f₀ hx)))))
  -- Reduce to global sections and compute.
  apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _).injective
  refine Eq.trans ?_ ((Scheme.Modules.unitHomEquivTop_comp _ _
      (TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d DualW).hom).trans
    (congrArg (fun t ↦ Scheme.Modules.Hom.app
        (TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d DualW).hom ⊤ t)
      (Equiv.apply_symm_apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (tilde (DualW.symmetricPower d))) _))).symm
  refine (congrArg (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _)
    (Category.assoc _ _ _).symm).trans ?_
  refine (Scheme.Modules.unitHomEquivTop_comp _ _ _).trans ?_
  let M : X.Modules :=
    (SheafOfModules.symmetricPower X.sheaf d).obj (SheafOfModules.dual (R := X.sheaf) E.obj)
  let f : 𝟙_ X.Modules ⟶ M := formSection q V E.obj inc d F hF
  have hsec2 :
      AlgebraicGeometry.Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback g).obj M)
          ((Scheme.Modules.pullbackObjUnitIso g).inv ≫ (Scheme.Modules.pullback g).map f) =
        g.pullbackSections M ⊤ (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M f) := by
    refine (Equiv.eq_symm_apply _).mp ?_
    rw [AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_symm_pullbackSections]
    exact congrArg (fun t ↦ (Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map t)
      (Equiv.symm_apply_apply _ _).symm
  refine (congrArg (fun t ↦ Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackSymmetricPowerComparison g d).app
          (SheafOfModules.dual (R := X.sheaf) E.obj) ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).map Φ₁ ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).map Φ₂ ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).map Φ₃) ⊤ t)
    (hsec2.trans
      (congrArg (fun t ↦ g.pullbackSections M ⊤ t)
        (formSection_unitHomEquivTop q V E.obj inc d F hF)))).trans ?_
  refine (pullbackSymmetricPowerComparison_comp_map_pullbackSections_unit g d
    (SheafOfModules.dual (R := X.sheaf) E.obj) Φ₁ Φ₂ Φ₃ _).trans ?_
  refine Eq.trans ?_ (symmetricPowerUnit_tilde_eq_lift L d Θ hι halg hΘ F hF)
  refine congrArg (fun z ↦ PresheafOfModules.Hom.app' (R := (Spec (CommRingCat.of B)).sheaf.obj)
    (SheafOfModules.symmetricPowerUnit d (tilde DualW)) (op ⊤) z) (Subtype.ext ?_)
  exact (coe_symmetricPower_map_app_val d _ _ _).trans (congrArg (SymmetricAlgebra.mapₛₗ f₅)
    ((coe_symmetricPower_map_app_val d _ _ _).trans (congrArg (SymmetricAlgebra.mapₛₗ f₄)
    ((coe_symmetricPower_map_app_val d _ _ _).trans (congrArg (SymmetricAlgebra.mapₛₗ f₃)
    ((TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ d _).trans
      (congrArg (SymmetricAlgebra.mapₛₗ f₂) (coe_symmetricPower_map_app_val d _ _ _))))))))

end

end HodgeAtoms
