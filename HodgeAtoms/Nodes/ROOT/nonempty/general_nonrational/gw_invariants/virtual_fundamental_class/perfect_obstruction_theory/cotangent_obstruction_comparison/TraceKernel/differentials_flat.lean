module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.quotient_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat
public import StacksFrontier.Cotangent.SheavesOfRings.InverseImageDerivations
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackFlatInverseImage
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteUpSheafificationPullback

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
universe u
set_option backward.isDefEq.respectTransparency false

/-- The two tensor conventions give the same flat modules by the local
single-relation criterion, transposing the factorization matrix. -/
theorem traceKernel_stacks_flat_iff
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (A : Sheaf J CommRingCat.{u}) (M : SheafOfModules.{u} (ringCatSheaf A)) :
    _root_.Flat.{u} A M ↔ Stacks.SheafOfModules.IsFlat (O := A) M := by
  rw [Stacks.SheafOfModules.isFlat_iff_hasLocalSingleRelationFactorizations_freeUniverse A M]
  constructor
  · intro h U n a s hs
    refine ⟨_, equationalFlat_of_flat A M h U n a s hs, ?_⟩
    rintro V f ⟨m, b, t, ht, hb⟩
    refine ⟨m, t, fun k i => b i k, ht, ?_⟩
    intro k j
    change ∑ i, b i k * A.obj.map f.op (a i) = 0
    simpa only [mul_comm] using hb k
  · intro h
    apply flat_of_equationalFlat
    intro U n a s hs
    obtain ⟨S, hS, hfac⟩ := h U n a s hs
    refine J.superset_covering ?_ hS
    intro V f hf
    obtain ⟨m, t, b, ht, hb⟩ := hfac f hf
    let b₀ : Fin m → Fin n → A.obj.obj (op V) := b
    refine ⟨m, fun i k => b₀ k i, t, ht, ?_⟩
    intro k
    have he : ∑ i, b₀ k i * A.obj.map f.op (a i) = 0 := hb k 0
    simpa only [mul_comm] using he

/-- Flatness of differentials passes to the map of inverse-image rings. -/
theorem traceKernel_inverse_differentials_flat
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [K.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [J.HasSheafCompose (forget RingCat.{u})] [K.HasSheafCompose (forget RingCat.{u})]
    [J.HasSheafCompose (forget AddCommGrpCat.{u})] [K.HasSheafCompose (forget AddCommGrpCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (f : Stacks.MorphismOfTopoi (Sheaf J (Type u)) (Sheaf K (Type u)))
    {R O : Sheaf K CommRingCat.{u}} (ψ : R ⟶ O)
    (h : _root_.Flat.{u} O (sheafDifferentialPair ψ).1) :
    _root_.Flat.{u} (f.inverseImageRing.obj O)
      (sheafDifferentialPair (f.inverseImageRing.map ψ)).1 := by
  have : f.inverseImage.IsLeftAdjoint := ⟨_, ⟨f.adj⟩⟩
  have : Limits.PreservesFiniteLimits f.inverseImage := f.preservesFiniteLimits
  have : f.inverseImage.PreservesEpimorphisms := Functor.preservesEpimorphisms_of_isLeftAdjoint _
  have h₁ := Stacks.ModuleUp.isFlat_of_iso_anySite (O := O)
    (traceKernel_differentials_iso ψ).choose.symm ((traceKernel_stacks_flat_iff O _).mp h)
  have h₂ := Stacks.Sheaves.ToposPullback.isFlat_pullbackModuleObj_of_isFlat
    f.inverseImage O _ h₁
  apply (traceKernel_stacks_flat_iff _ _).mpr
  exact Stacks.ModuleUp.isFlat_of_iso_anySite (O := f.inverseImageRing.obj O)
    (Stacks.Sheaves.RingedToposModules.inverseImageDifferentialsIso f ψ ≪≫
      (traceKernel_differentials_iso (f.inverseImageRing.map ψ)).choose) h₂

end HodgeAtoms.Stack
