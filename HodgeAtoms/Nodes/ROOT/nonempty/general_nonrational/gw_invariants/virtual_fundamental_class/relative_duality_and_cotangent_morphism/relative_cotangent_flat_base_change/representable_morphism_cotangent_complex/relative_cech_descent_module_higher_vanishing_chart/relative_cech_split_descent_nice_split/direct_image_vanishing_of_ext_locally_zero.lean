module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.ext_zero_of_contraction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.RelativeLeraySpectralSequenceLargeSite
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.Cohomology.SheafOfSets

namespace HodgeAtoms.Stack

universe w u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [HasExt.{w} (Sheaf J AddCommGrpCat.{u})]

/-- Positive-degree classes over the members of a family of sheaves of sets die after a covering
of the parameter. -/
private def ExtLocallyZero (L : D ⥤ Sheaf J (Type u)) (N : Sheaf J AddCommGrpCat.{u}) : Prop :=
  ∀ (W : D) (n : ℕ) (ξ : Ext.{w} (freeAbelianSheafOn J (L.obj W)) N (n + 1)),
    ∃ S ∈ K W, ∀ ⦃W' : D⦄ (g : W' ⟶ W), S g →
      (Ext.mk₀ (freeAbelianSheafOnMap J (L.map g))).comp ξ (zero_add _) = 0

/-- A class over the quotient of a short exact sequence whose connecting class vanishes comes from
the middle term. -/
private theorem exists_lift_of_locally_zero {S : ShortComplex (Sheaf J AddCommGrpCat.{u})}
    (hS : S.ShortExact) {A B : Sheaf J AddCommGrpCat.{u}} (z : B ⟶ A) {n : ℕ}
    (ξ : Ext.{w} A S.X₃ n)
    (h : (Ext.mk₀ z).comp (ξ.comp hS.extClass rfl) (zero_add (n + 1)) = 0) :
    ∃ x : Ext.{w} B S.X₂ n, x.comp (Ext.mk₀ S.g) (add_zero n) =
      (Ext.mk₀ z).comp ξ (zero_add n) := by
  refine Ext.covariant_sequence_exact₃ B hS ((Ext.mk₀ z).comp ξ (zero_add n)) rfl ?_
  rw [← h]
  exact Ext.comp_assoc _ _ _ _ _ (by lia)

private theorem extLocallyZero_quotient (L : D ⥤ Sheaf J (Type u))
    {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : S.ShortExact)
    (h₁ : ExtLocallyZero.{w} J K L S.X₁)
    (h₂ : Stacks.Cohomology.IsTotallyAcyclic.{w} J S.X₂) :
    ExtLocallyZero.{w} J K L S.X₃ := by
  intro W n ξ
  obtain ⟨T, hT, h⟩ := h₁ W (n + 1) (ξ.comp hS.extClass rfl)
  refine ⟨T, hT, fun W' g hg => ?_⟩
  obtain ⟨x, hx⟩ := exists_lift_of_locally_zero J hS _ ξ (h g hg)
  have hs : Subsingleton (Ext.{w} (freeAbelianSheafOn J (L.obj W')) S.X₂ (n + 1)) :=
    h₂ (L.obj W') (n + 1) (Nat.le_add_left 1 n)
  rw [← hx, hs.elim x 0, Ext.zero_comp]

private theorem exists_locally_lift (L : D ⥤ Sheaf J (Type u))
    {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : S.ShortExact)
    (h₁ : ExtLocallyZero.{w} J K L S.X₁) (W : D) (a : freeAbelianSheafOn J (L.obj W) ⟶ S.X₃) :
    ∃ T ∈ K W, ∀ ⦃W' : D⦄ (g : W' ⟶ W), T g →
      ∃ b : freeAbelianSheafOn J (L.obj W') ⟶ S.X₂,
        b ≫ S.g = freeAbelianSheafOnMap J (L.map g) ≫ a := by
  obtain ⟨T, hT, h⟩ := h₁ W 0 ((Ext.mk₀ a).comp hS.extClass rfl)
  refine ⟨T, hT, fun W' g hg => ?_⟩
  obtain ⟨x, hx⟩ := exists_lift_of_locally_zero J hS _ (Ext.mk₀ a) (h g hg)
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  refine ⟨b, (Ext.mk₀_bijective.{w} _ _).1 ?_⟩
  rw [← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀]
  exact hx

variable {R : Sheaf J RingCat.{u}} {R' : Sheaf K RingCat.{u}}

/-- Let `F` be a left exact functor from sheaves of modules on one site to sheaves of modules on
another whose sections over `W` are the maps out of the free abelian sheaf on a sheaf of sets
`L W`, naturally in the module and in `W`. If every positive-degree class over `L W` with values
in `M` dies after a covering of `W`, then the higher derived functors of `F` vanish on `M`. -/
theorem isZero_rightDerived_of_ext_locally_zero (L : D ⥤ Sheaf J (Type u))
    (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R') [F.Additive] [PreservesFiniteLimits F]
    (sec : ∀ (M : SheafOfModules.{u} R) (W : D),
      ↑(((SheafOfModules.toSheaf R').obj (F.obj M)).obj.obj (op W)) ≃
        (freeAbelianSheafOn J (L.obj W) ⟶ (SheafOfModules.toSheaf R).obj M))
    (sec_map : ∀ {M N : SheafOfModules.{u} R} (f : M ⟶ N) (W : D)
      (y : ↑(((SheafOfModules.toSheaf R').obj (F.obj M)).obj.obj (op W))),
      sec N W (((SheafOfModules.toSheaf R').map (F.map f)).hom.app (op W) y) =
        sec M W y ≫ (SheafOfModules.toSheaf R).map f)
    (sec_res : ∀ (M : SheafOfModules.{u} R) {W W' : D} (g : W' ⟶ W)
      (y : ↑(((SheafOfModules.toSheaf R').obj (F.obj M)).obj.obj (op W))),
      sec M W' (((SheafOfModules.toSheaf R').obj (F.obj M)).obj.map g.op y) =
        freeAbelianSheafOnMap J (L.map g) ≫ sec M W y)
    (M : SheafOfModules.{u} R)
    (hM : ∀ (W : D) (n : ℕ) (ξ : Ext.{w} (freeAbelianSheafOn J (L.obj W))
      ((SheafOfModules.toSheaf R).obj M) (n + 1)), ∃ S ∈ K W, ∀ ⦃W' : D⦄ (g : W' ⟶ W), S g →
        (Ext.mk₀ (freeAbelianSheafOnMap J (L.map g))).comp ξ (zero_add _) = 0) (n : ℕ) :
    IsZero ((F.rightDerived (n + 1)).obj M) := by
  refine Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_succ_of_effaceable F
    (fun M => ExtLocallyZero.{w} J K L ((SheafOfModules.toSheaf R).obj M)) ?_ n M hM
  intro X hX
  let S₀ : ShortComplex (SheafOfModules.{u} R) :=
    ShortComplex.mk (Injective.ι X) (cokernel.π (Injective.ι X)) (cokernel.condition _)
  have hS₀ : S₀.ShortExact :=
    { exact := ShortComplex.exact_cokernel (Injective.ι X)
      mono_f := inferInstanceAs (Mono (Injective.ι X))
      epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι X))) }
  have hS : (S₀.map (SheafOfModules.toSheaf R)).ShortExact :=
    hS₀.map_of_exact (SheafOfModules.toSheaf R)
  have hI : Injective S₀.X₂ := inferInstanceAs (Injective (Injective.under X))
  refine ⟨S₀, hS₀, hI, ⟨Iso.refl _⟩, ?_, ?_⟩
  · exact extLocallyZero_quotient J K L hS hX
      (Stacks.Cohomology.isTotallyAcyclic_of_injective_largeSite J R S₀.X₂)
  · refine Stacks.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {W} s => ?_⟩
    obtain ⟨T, hT, h⟩ := exists_locally_lift J K L hS hX W (sec _ W s)
    refine K.superset_covering (fun W' g hg => ?_) hT
    obtain ⟨b, hb⟩ := h g hg
    refine ⟨(sec S₀.X₂ W').symm b, (sec S₀.X₃ W').injective ?_⟩
    refine (sec_map S₀.g W' _).trans ?_
    rw [Equiv.apply_symm_apply]
    exact hb.trans (sec_res S₀.X₃ g s).symm

end HodgeAtoms.Stack
