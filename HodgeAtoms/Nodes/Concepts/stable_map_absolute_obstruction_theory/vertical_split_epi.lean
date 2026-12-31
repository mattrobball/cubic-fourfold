module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology.transfer
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_epi
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.homology_flat
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.geometric_stalks_detect_zero_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.surjective_endomorphism

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme
set_option backward.isDefEq.respectTransparency false

local notation "Oet(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "dm(" T ")" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

/-- An exact functor between abelian categories that detects zero objects detects isomorphisms. -/
theorem isIso_of_map_of_reflects_zero {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h0 : ∀ M : C, IsZero (F.obj M) → IsZero M) {A B : C} (s : A ⟶ B) (hs : IsIso (F.map s)) :
    IsIso s := by
  have : F.PreservesZeroMorphisms := by infer_instance
  have hk : IsZero (kernel s) :=
    h0 _ ((isZero_kernel_of_mono (F.map s)).of_iso (PreservesKernel.iso F s))
  have hc : IsZero (cokernel s) :=
    h0 _ ((isZero_cokernel_of_epi (F.map s)).of_iso (PreservesCokernel.iso F s))
  have : Mono s := Preadditive.mono_of_kernel_zero (hk.eq_zero_of_src _)
  have : Epi s := Preadditive.epi_of_cokernel_zero (hc.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi s

unseal dmModulePullback in
/-- A flat, smooth and surjective map of Deligne–Mumford stacks detects isomorphisms of modules. -/
theorem isIso_of_smoothSurjective_modulePullback {X Y : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p)
    (hp : SmoothSurjectiveDMStackHom hY hX p) {A B : DifferentialStackModules X} (s : A ⟶ B)
    (hs : IsIso ((dmModulePullback p hX hY).map s)) : IsIso s := by
  let φ := inducedEtaleRingedToposMorphism p hX hY
  let F := modulePullback Oet(X) Oet(Y) φ
  have hex := (modulePullback_preserves_flat _ _ φ).2
    (representableFlat_induces_ringedToposFlat _ hX hY hf)
  have : PreservesFiniteLimits F := hex.1
  have : PreservesFiniteColimits F := hex.2
  exact isIso_of_map_of_reflects_zero F (fun M hM => geometricStalks_detectZeroModule _
    (smoothSurjectivePullbackZero_allModules hX hY p hp M hM)) s hs

/-- Let `ψ : A ⟶ B` be a map of complexes on a Deligne–Mumford stack for which `H⁰(A)` is a vector bundle.
Let `A` and `B` become isomorphic, by any isomorphism, after a smooth surjective pullback, and let `H⁰(ψ)`
have a retraction on every chart of an étale cover. Then `H⁰(ψ)` is surjective. -/
theorem epi_homology_zero_of_chart_retraction {X N : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hN : IsDeligneMumford N) (n : StackInGroupoids.Hom N X)
    (hns : IsRepresentableWith (HoldsViaSome @Smooth) n)
    (hnj : IsRepresentableWith (HoldsViaSome @Surjective) n)
    {A B : DerivedCategory (DifferentialStackModules X)} (ψ : A ⟶ B)
    (V : DifferentialStackModules X)
    (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf Oet(X)) V)
    (hA : Nonempty (Hcoh(X,0).obj A ≅ V))
    (e : Nonempty ((dmStackDerivedPullback n hX hN).obj A ≅ (dmStackDerivedPullback n hX hN).obj B))
    {I : Type*} (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) X)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (hs : ∀ i, ∃ s : Hcoh(schemeStack (T i),0).obj ((dmStackDerivedPullback (t i) hX dm(T i)).obj B) ⟶
        Hcoh(schemeStack (T i),0).obj ((dmStackDerivedPullback (t i) hX dm(T i)).obj A),
      Hcoh(schemeStack (T i),0).map ((dmStackDerivedPullback (t i) hX dm(T i)).map ψ) ≫ s = 𝟙 _) :
    Epi (Hcoh(X,0).map ψ) := by
  refine epi_homology_of_etaleSchemeCover hX ψ 0 T t ht hcov fun i => ?_
  obtain ⟨s, hs⟩ := hs i
  obtain ⟨a⟩ := hA
  obtain ⟨e⟩ := e
  have hnr : IsRepresentableWith (fun _ _ _ => True) n := ⟨hns.1, hns.2.1, fun T t =>
    (hns.2.2 T t).imp fun _ _ => trivial⟩
  let P := twoFibreProductStack (t i) n
  have hP : IsDeligneMumford P := twoFibreProductStack_isDeligneMumford (t i) n dm(T i)
    hX.isAlgebraicStack hN.isAlgebraicStack hnr
  let p : StackInGroupoids.Hom P (schemeStack (T i)) := TauCeti.Stack.twoFiberProduct.fst.{1, 0} (t i) n
  let q : StackInGroupoids.Hom P N := TauCeti.Stack.twoFiberProduct.snd.{1, 0} (t i) n
  have hps : IsRepresentableWith (HoldsViaSome @Smooth) p :=
    twoFibreProductFst_isRepresentableWith (X' := schemeStack (T i)) (S' := X) (F' := N) (t i) n hns
  have hpj : IsRepresentableWith (HoldsViaSome @Surjective) p :=
    twoFibreProductFst_isRepresentableWith (X' := schemeStack (T i)) (S' := X) (F' := N) (t i) n hnj
  have hpr : IsRepresentableWith (fun _ _ _ => True) p :=
    twoFibreProductFst_isRepresentableWith (X' := schemeStack (T i)) (S' := X) (F' := N) (t i) n hnr
  have hpf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p := by
    refine ⟨hps.1, hps.2.1, fun U u => ?_⟩
    obtain ⟨P, π, hp⟩ := hps.2.2 U u
    let _ := hp
    exact ⟨P, π, inferInstance⟩
  have hpS : SmoothSurjectiveDMStackHom hP dm(T i) p :=
    (smoothSurjectiveDMStackHom_representable_agreement hP dm(T i) p hpr).mpr ⟨hpr, hps, hpj⟩
  let sq := dmDerivedPullbackSquareOfTwoCell (t i) p n q (twoFibreProductComm (t i) n) hX dm(T i) hN hP
  let F := dmModulePullback p dm(T i) hP
  obtain ⟨h, -⟩ := actionFlatHomologyIso dm(T i) hP p hpf 0
  have htf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (t i) := by
    refine ⟨(ht i).1, (ht i).2.1, fun U u => ?_⟩
    obtain ⟨P, π, hp⟩ := (ht i).2.2 U u
    let _ := hp
    exact ⟨P, π, inferInstance⟩
  obtain ⟨h', -⟩ := actionFlatHomologyIso hX dm(T i) (t i) htf 0
  let A' := Hcoh(schemeStack (T i),0).obj ((dmStackDerivedPullback (t i) hX dm(T i)).obj A)
  let B' := Hcoh(schemeStack (T i),0).obj ((dmStackDerivedPullback (t i) hX dm(T i)).obj B)
  let ε : F.obj A' ≅ F.obj B' := h.app _ ≪≫
    Hcoh(P,0).mapIso (sq.app A ≪≫ (dmStackDerivedPullback q hN hP).mapIso e ≪≫ (sq.app B).symm) ≪≫
    (h.app _).symm
  have hfree : SheafOfModules.isFiniteLocallyFree (ringCatSheaf Oet(P)) (F.obj A') :=
    (SheafOfModules.isFiniteLocallyFree (ringCatSheaf Oet(P))).prop_of_iso
      (F.mapIso ((dmModulePullback (t i) hX dm(T i)).mapIso a.symm ≪≫ h'.app A))
      (dmModulePullback_isFiniteLocallyFree p dm(T i) hP _
        (dmModulePullback_isFiniteLocallyFree (t i) hX dm(T i) V hV))
  have hsE : IsSplitEpi (F.map s) := ⟨⟨⟨F.map (Hcoh(schemeStack (T i),0).map
    ((dmStackDerivedPullback (t i) hX dm(T i)).map ψ)), by
      rw [← F.map_comp, hs, F.map_id]⟩⟩⟩
  have hfp : (F.obj A').IsFinitePresentation := hfree.2
  have hft : (F.obj A').IsFiniteType := inferInstance
  have hepi : Epi (ε.hom ≫ F.map s) := inferInstance
  have hiso : IsIso (ε.hom ≫ F.map s) := isIso_of_epi_finiteType_of_isDeligneMumford hP (F.obj A')
    (isQuasicoherent_of_isFiniteLocallyFree_dm _ hfree) hft _
  have hFs : IsIso (F.map s) := IsIso.of_isIso_comp_left ε.hom (F.map s)
  have hsI : IsIso s := isIso_of_smoothSurjective_modulePullback p dm(T i) hP hpf hpS s hFs
  exact @IsIso.epi_of_iso _ _ _ _ _ (IsIso.of_isIso_fac_right hs)

end HodgeAtoms.Stack
