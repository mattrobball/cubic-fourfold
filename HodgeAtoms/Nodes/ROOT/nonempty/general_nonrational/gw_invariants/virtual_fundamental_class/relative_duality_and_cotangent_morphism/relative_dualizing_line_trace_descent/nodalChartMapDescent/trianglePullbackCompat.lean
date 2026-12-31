module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreePullbackNaturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.structure_sheaf_pullback_paste
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" S "," T ";" m ")" => ringedToposTotalLeftPullback (Oet[S]) (Oet[T]) m
local notation "P(" S "," T ";" m ")" => modulePullback (Oet[S]) (Oet[T]) m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The derived triangle comparison pastes the single-complex pullback comparisons
compatibly with the ordinary module-pullback triangle comparison. -/
theorem dmEtaleTriangle_singlePullbackComparison {X S T : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom X S) (b : StackInGroupoids.Hom T X)
    (c : StackInGroupoids.Hom T S) (γ : Cell(T, S; b.vcomp a, c))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (M : Mod[S]) :
    let χ := dmEtaleDerivedTriangleComparison a b c γ hX hS hT
    let μ := (etaleModuleCompIso a b hS hX hT).symm ≪≫ etaleModuleTwoIso γ hS hT
    χ.hom.app ((Single[S]).obj M) ≫ ringedToposSinglePullbackComparison E[c, hS, hT] 0 M =
      (L(X, T; E[b, hX, hT])).map (ringedToposSinglePullbackComparison E[a, hS, hX] 0 M) ≫
        ringedToposSinglePullbackComparison E[b, hX, hT] 0 ((P(S, X; E[a, hS, hX])).obj M) ≫
        (Single[T]).map (μ.hom.app M) := by
  intro χ μ
  let Ea := E[a, hS, hX]
  let Eb := E[b, hX, hT]
  let Ec := E[c, hS, hT]
  let Eba := E[b.vcomp a, hS, hT]
  have : (P(S, X; Ea)).Additive := (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[X]) Ea).choose
  have : ((P(S, X; Ea)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[X]) Ea).choose_spec.2
  have : (P(X, T; Eb)).Additive := (modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[T]) Eb).choose
  have : ((P(X, T; Eb)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[T]) Eb).choose_spec.2
  have : (P(S, T; Ec)).Additive := (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T]) Ec).choose
  have : ((P(S, T; Ec)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T]) Ec).choose_spec.2
  have : (P(S, T; Eba)).Additive := (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T]) Eba).choose
  have : ((P(S, T; Eba)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T]) Eba).choose_spec.2
  have : (P(S, T; RingedToposMorphism.comp Ea Eb)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T])
      (RingedToposMorphism.comp Ea Eb)).choose
  have : ((P(S, T; RingedToposMorphism.comp Ea Eb)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T])
      (RingedToposMorphism.comp Ea Eb)).choose_spec.2
  have hχ : χ = (dmDerivedPullbackCompIso a b hS hX hT).symm ≪≫ dmEtaleDerivedTwoMorphism hS hT γ := by
    dsimp only [χ]
    rw [dmEtaleDerivedTriangleComparison_eq]
    have hcomp := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec.2.2.2.2.2.2.2 hS hX hT a b
    rw [hcomp]
  have h1 := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two
    (etaleRingedToposTwoCellIso hS hT γ) 0 M (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h1
  have h2 := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two
    (etaleRingedToposCompositionIso a b hS hX hT) 0 M (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h2
  have h3 : ringedToposSinglePullbackComparison (Ea.comp Eb) 0 M ≫
        (Single[T]).map ((modulePullbackCompIso Ea Eb).hom.app M) =
      (totalPullbackCompositionComparison Ea Eb).hom.app ((Single[S]).obj M) ≫
        (L(X, T; Eb)).map (ringedToposSinglePullbackComparison Ea 0 M) ≫
        ringedToposSinglePullbackComparison Eb 0 ((P(S, X; Ea)).obj M) := by
    have h3' := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_comp Ea Eb 0 M
      (𝟙 ((P(S, X; Ea) ⋙ P(X, T; Eb)).obj M))
    rw [Category.comp_id] at h3'
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h3'
    exact h3'
  -- From `h2` and `h3`:
  -- `(dmDerivedPullbackCompIso a b).hom.app (Single M) ≫ L(Eb)(s_a M) ≫ s_b (P_a M)`
  -- `= s_{ba} M ≫ Single ((etaleModuleCompIso a b).hom.app M)`.
  have hcomp_s :
      (dmDerivedPullbackCompIso a b hS hX hT).hom.app ((Single[S]).obj M) ≫
        (L(X, T; Eb)).map (ringedToposSinglePullbackComparison Ea 0 M) ≫
        ringedToposSinglePullbackComparison Eb 0 ((P(S, X; Ea)).obj M) =
      ringedToposSinglePullbackComparison Eba 0 M ≫
        (Single[T]).map ((etaleModuleCompIso a b hS hX hT).hom.app M) := by
    rw [dmDerivedPullbackCompIso_eq a b hS hX hT, etaleModuleCompIso_eq a b hS hX hT]
    simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc, Functor.map_comp]
    rw [← h3, ← Category.assoc, h2, Category.assoc, ← Functor.map_comp]
  -- Now cancel `(dmDerivedPullbackCompIso a b).hom.app _` on the left!
  apply (cancel_epi ((dmDerivedPullbackCompIso a b hS hX hT).hom.app ((Single[S]).obj M))).mp
  have hχ_eq : (dmDerivedPullbackCompIso a b hS hX hT).hom.app ((Single[S]).obj M) ≫
      χ.hom.app ((Single[S]).obj M) =
      (dmEtaleDerivedTwoMorphism hS hT γ).hom.app ((Single[S]).obj M) := by
    rw [hχ]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc, hχ_eq, dmEtaleDerivedTwoMorphism_eq hS hT γ, h1]
  rw [← Category.assoc ((L(X, T; E[b, hX, hT])).map _),
    ← Category.assoc ((dmDerivedPullbackCompIso a b hS hX hT).hom.app _),
    hcomp_s, Category.assoc, ← Functor.map_comp]
  congr 2
  dsimp only [μ]
  rw [etaleModuleTwoIso_eq γ hS hT]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Iso.hom_inv_id_app_assoc]

/-- For a representable étale morphism `a : T ⟶ S` of Deligne–Mumford stacks and a nonpositive
complex `K` on `S`, any derived morphism `L_a(K) ⟶ Unit[T]` corresponds uniquely to a module
morphism `P_a(H⁰ K) ⟶ P_a(O_S)`. -/
theorem etaleChartDerivedMap_existsUnique {S T : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (a : StackInGroupoids.Hom T S) (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (K : DerivedCategory (Mod[S])) (hle : K.IsLE 0)
    (α : (L(S, T; E[a, hS, hT])).obj K ⟶ Unit[T]) :
    letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[a, hS, hT]
    ∃! g : (P(S, T; E[a, hS, hT])).obj ((H₀[S]).obj K) ⟶
        (P(S, T; E[a, hS, hT])).obj (SheafOfModules.unit (ringCatSheaf (Oet[S]))),
      (L(S, T; E[a, hS, hT])).map (Stacks.AlgebraicGeometry.TopDegreeBaseChange.topDegreeSingleMap K 0 hle) ≫
        ringedToposSinglePullbackComparison E[a, hS, hT] 0 ((H₀[S]).obj K) ≫
        (Single[T]).map (g ≫ Functor.OplaxMonoidal.η (P(S, T; E[a, hS, hT]))) = α := by
  let := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[a, hS, hT]
  let Ea := E[a, hS, hT]
  let M := (H₀[S]).obj K
  let U₀ := SheafOfModules.unit (ringCatSheaf (Oet[S]))
  let UT := SheafOfModules.unit (ringCatSheaf (Oet[T]))
  let κ := Stacks.AlgebraicGeometry.TopDegreeBaseChange.topDegreeSingleMap K 0 hle
  let jS := DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[S]) 0
  let jT := DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0
  have hexact := HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective a hS hT ha
  have : PreservesFiniteLimits (P(S, T; Ea)) := hexact.1
  have : PreservesFiniteColimits (P(S, T; Ea)) := hexact.2.1
  have : (P(S, T; Ea)).Additive := Functor.additive_of_preserves_binary_products (P(S, T; Ea))
  have hStr := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures (Oet[S]) (Oet[T]) Ea
  have hLE_a : ((L(S, T; Ea)).obj K).IsLE 0 := hStr.2.1 0 K hle
  obtain ⟨hLiftIso, -⟩ := hStr.2.2
  let eLift : (P(S, T; Ea)).mapDerivedCategory ≅ L(S, T; Ea) := @asIso _ _ _ _ _ hLiftIso
  let eH : L(S, T; Ea) ⋙ H₀[T] ≅ H₀[S] ⋙ P(S, T; Ea) :=
    Functor.isoWhiskerRight eLift.symm _ ≪≫
      (Functor.mapDerivedCategoryCompHomologyFunctorIso (P(S, T; Ea))) 0
  have hκ_iso : IsIso ((H₀[T]).map ((L(S, T; Ea)).map κ)) := by
    have hnat := eH.hom.naturality κ
    change (H₀[T]).map ((L(S, T; Ea)).map κ) ≫ eH.hom.app ((Single[S]).obj M) =
      eH.hom.app K ≫ (P(S, T; Ea)).map ((H₀[S]).map κ) at hnat
    have hκH : (H₀[S]).map κ = jS.inv.app M :=
      Stacks.AlgebraicGeometry.TopDegreeBaseChange.homologyMap_topDegreeSingleMap K 0 hle
    have : IsIso ((P(S, T; Ea)).map ((H₀[S]).map κ)) := by rw [hκH]; infer_instance
    have : IsIso ((H₀[T]).map ((L(S, T; Ea)).map κ) ≫ eH.hom.app ((Single[S]).obj M)) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right _ (eH.hom.app ((Single[S]).obj M))
  have : IsIso (ringedToposSinglePullbackComparison Ea 0 M) :=
    isIso_singlePullbackComparison_of_exact Ea M
  let θ : (H₀[T]).obj ((L(S, T; Ea)).obj K) ⟶ (P(S, T; Ea)).obj M :=
    (H₀[T]).map ((L(S, T; Ea)).map κ ≫ ringedToposSinglePullbackComparison Ea 0 M) ≫
      jT.hom.app ((P(S, T; Ea)).obj M)
  have hθ_iso : IsIso θ := by
    dsimp only [θ]
    rw [Functor.map_comp]
    infer_instance
  let u : (P(S, T; Ea)).obj U₀ ⟶ UT := Functor.OplaxMonoidal.η (P(S, T; Ea))
  have : IsIso u := inferInstance
  let g₀ : (P(S, T; Ea)).obj M ⟶ (P(S, T; Ea)).obj U₀ :=
    (asIso θ).inv ≫ (H₀[T]).map α ≫ jT.hom.app UT ≫ (asIso u).inv
  have hH_eq : ∀ g : (P(S, T; Ea)).obj M ⟶ (P(S, T; Ea)).obj U₀,
      (H₀[T]).map ((L(S, T; Ea)).map κ ≫ ringedToposSinglePullbackComparison Ea 0 M ≫
        (Single[T]).map (g ≫ u)) ≫ jT.hom.app UT = θ ≫ g ≫ u := by
    intro g
    rw [← Category.assoc ((L(S, T; Ea)).map κ), Functor.map_comp, Category.assoc]
    have hnat := jT.hom.naturality (g ≫ u)
    change (H₀[T]).map ((L(S, T; Ea)).map κ ≫ ringedToposSinglePullbackComparison Ea 0 M) ≫
        ((Single[T] ⋙ H₀[T]).map (g ≫ u) ≫ jT.hom.app UT) = _
    rw [hnat, ← Category.assoc]
    rfl
  have : Epi θ := IsIso.epi_of_iso θ
  have : Mono u := IsIso.mono_of_iso u
  refine ⟨g₀, ?_, ?_⟩
  · refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.hom_ext_singleFunctor_of_isLE
      ((L(S, T; Ea)).obj K) 0 hLE_a UT ?_
    apply (cancel_mono (jT.hom.app UT)).mp
    rw [hH_eq g₀]
    dsimp only [g₀]
    simp only [Category.assoc, asIso_inv, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id,
      Category.comp_id]
  · intro g hg
    have h1 := congrArg (fun f => (H₀[T]).map f ≫ jT.hom.app UT) hg
    rw [hH_eq g] at h1
    apply (cancel_mono u).mp
    apply (cancel_epi θ).mp
    rw [h1]
    dsimp only [g₀]
    simp only [Category.assoc, asIso_inv, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id,
      Category.comp_id]

/-- For a representable étale triangle `a : X ⟶ S`, `b : T ⟶ X`, `c : T ⟶ S`, `γ : b.vcomp a ≅ c`,
if derived maps `αX` and `αT` agree along `hc`, then their corresponding module maps `gX` and `gT`
agree under the module pullback comparison `μ`. -/
theorem etaleChartDerivedMap_triangle_compat {X S T : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (a : StackInGroupoids.Hom X S) (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (b : StackInGroupoids.Hom T X) (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (c : StackInGroupoids.Hom T S) (γ : Cell(T, S; b.vcomp a, c))
    (K : DerivedCategory (Mod[S])) (hle : K.IsLE 0)
    (αX : (L(S, X; E[a, hS, hX])).obj K ⟶ Unit[X])
    (αT : (L(S, T; E[c, hS, hT])).obj K ⟶ Unit[T])
    (hc : (dmEtaleDerivedTriangleComparison a b c γ hX hS hT).inv.app K ≫
        (L(X, T; E[b, hX, hT])).map αX ≫ etaleStructureSheafPullback b hX hT = αT)
    (gX : (P(S, X; E[a, hS, hX])).obj ((H₀[S]).obj K) ⟶
        (P(S, X; E[a, hS, hX])).obj (SheafOfModules.unit (ringCatSheaf (Oet[S]))))
    (hgX : letI := modulePullbackMonoidal (Oet[S]) (Oet[X]) E[a, hS, hX]
      (L(S, X; E[a, hS, hX])).map (Stacks.AlgebraicGeometry.TopDegreeBaseChange.topDegreeSingleMap K 0 hle) ≫
        ringedToposSinglePullbackComparison E[a, hS, hX] 0 ((H₀[S]).obj K) ≫
        (Single[X]).map (gX ≫ Functor.OplaxMonoidal.η (P(S, X; E[a, hS, hX]))) = αX)
    (gT : (P(S, T; E[c, hS, hT])).obj ((H₀[S]).obj K) ⟶
        (P(S, T; E[c, hS, hT])).obj (SheafOfModules.unit (ringCatSheaf (Oet[S]))))
    (hgT : letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[c, hS, hT]
      (L(S, T; E[c, hS, hT])).map (Stacks.AlgebraicGeometry.TopDegreeBaseChange.topDegreeSingleMap K 0 hle) ≫
        ringedToposSinglePullbackComparison E[c, hS, hT] 0 ((H₀[S]).obj K) ≫
        (Single[T]).map (gT ≫ Functor.OplaxMonoidal.η (P(S, T; E[c, hS, hT]))) = αT) :
    let μ := (etaleModuleCompIso a b hS hX hT).symm ≪≫ etaleModuleTwoIso γ hS hT
    μ.inv.app ((H₀[S]).obj K) ≫ (P(X, T; E[b, hX, hT])).map gX ≫
        μ.hom.app (SheafOfModules.unit (ringCatSheaf (Oet[S]))) = gT := by
  intro μ
  have hc_et : IsRepresentableWith (HoldsViaSome @Etale) c :=
    isRepresentableWith_of_iso γ (compositionRepresentableEtale b a hb ha)
  let := modulePullbackMonoidal (Oet[S]) (Oet[X]) E[a, hS, hX]
  let := modulePullbackMonoidal (Oet[X]) (Oet[T]) E[b, hX, hT]
  let := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[c, hS, hT]
  let M := (H₀[S]).obj K
  let U₀ := SheafOfModules.unit (ringCatSheaf (Oet[S]))
  let κ := Stacks.AlgebraicGeometry.TopDegreeBaseChange.topDegreeSingleMap K 0 hle
  let χ := dmEtaleDerivedTriangleComparison a b c γ hX hS hT
  have hex_a := HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective a hS hX ha
  have hex_b := HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective b hX hT hb
  have : PreservesFiniteLimits (P(S, X; E[a, hS, hX])) := hex_a.1
  have : PreservesFiniteColimits (P(S, X; E[a, hS, hX])) := hex_a.2.1
  have : PreservesFiniteLimits (P(X, T; E[b, hX, hT])) := hex_b.1
  have : PreservesFiniteColimits (P(X, T; E[b, hX, hT])) := hex_b.2.1
  have hnat_η :
      (L(X, T; E[b, hX, hT])).map ((Single[X]).map
          (Functor.OplaxMonoidal.η (P(S, X; E[a, hS, hX])))) ≫
        ringedToposSinglePullbackComparison E[b, hX, hT] 0
          (SheafOfModules.unit (ringCatSheaf (Oet[X]))) =
      ringedToposSinglePullbackComparison E[b, hX, hT] 0 ((P(S, X; E[a, hS, hX])).obj U₀) ≫
        (Single[T]).map ((P(X, T; E[b, hX, hT])).map
          (Functor.OplaxMonoidal.η (P(S, X; E[a, hS, hX])))) :=
    ringedToposSinglePullbackComparison_naturality E[b, hX, hT] 0
      (Functor.OplaxMonoidal.η (P(S, X; E[a, hS, hX])))
  -- Step 1: Identify the unit comparison along `μ`:
  -- `μ.hom.app U₀ ≫ η_c = P_b(η_a) ≫ η_b`.
  have hunit : μ.hom.app U₀ ≫ Functor.OplaxMonoidal.η (P(S, T; E[c, hS, hT])) =
      (P(X, T; E[b, hX, hT])).map (Functor.OplaxMonoidal.η (P(S, X; E[a, hS, hX]))) ≫
        Functor.OplaxMonoidal.η (P(X, T; E[b, hX, hT])) := by
    have hpaste := etaleStructureSheafPullback_paste a b c γ hX hS hT
    rw [etaleStructureSheafPullback_def c hS hT, etaleStructureSheafPullback_def a hS hX,
      etaleStructureSheafPullback_def b hX hT] at hpaste
    simp only [Functor.map_comp, Category.assoc] at hpaste
    rw [← Category.assoc _ (ringedToposSinglePullbackComparison E[c, hS, hT] 0 U₀),
      dmEtaleTriangle_singlePullbackComparison a b c γ hX hS hT U₀] at hpaste
    rw [← Category.assoc ((L(X, T; E[b, hX, hT])).map ((Single[X]).map
      (Functor.OplaxMonoidal.η (P(S, X; E[a, hS, hX]))))), hnat_η] at hpaste
    simp only [Category.assoc, ← Functor.map_comp] at hpaste
    have : IsIso (ringedToposSinglePullbackComparison E[a, hS, hX] 0 U₀) :=
      isIso_singlePullbackComparison_of_exact E[a, hS, hX] U₀
    have : IsIso (ringedToposSinglePullbackComparison E[b, hX, hT] 0 ((P(S, X; E[a, hS, hX])).obj U₀)) :=
      isIso_singlePullbackComparison_of_exact E[b, hX, hT] ((P(S, X; E[a, hS, hX])).obj U₀)
    have hsingle := (cancel_epi (ringedToposSinglePullbackComparison E[b, hX, hT] 0
      ((P(S, X; E[a, hS, hX])).obj U₀))).mp ((cancel_epi ((L(X, T; E[b, hX, hT])).map
        (ringedToposSinglePullbackComparison E[a, hS, hX] 0 U₀))).mp hpaste)
    let jT := DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0
    have hH := congrArg (fun f => jT.inv.app _ ≫ (H₀[T]).map f ≫ jT.hom.app _) hsingle
    have hnat : ∀ {A B : Mod[T]} (φ : A ⟶ B),
        jT.inv.app A ≫ (H₀[T]).map ((Single[T]).map φ) ≫ jT.hom.app B = φ := by
      intro A B φ
      have hn := jT.hom.naturality φ
      change jT.inv.app A ≫ ((Single[T] ⋙ H₀[T]).map φ ≫ jT.hom.app B) = φ
      rw [hn, Iso.inv_hom_id_app_assoc]
      rfl
    rw [hnat, hnat] at hH
    exact hH
  -- Step 2: Check that `μ.inv.app M ≫ P_b(gX) ≫ μ.hom.app U₀` satisfies the unique equation for `gT`!
  obtain ⟨gT', -, hgT'_uniq⟩ := etaleChartDerivedMap_existsUnique hS hT c hc_et K hle αT
  have hEq1 : gT = gT' := hgT'_uniq gT hgT
  rw [hEq1]
  refine hgT'_uniq (μ.inv.app M ≫ (P(X, T; E[b, hX, hT])).map gX ≫ μ.hom.app U₀) ?_
  rw [← hc, ← hgX, etaleStructureSheafPullback_def b hX hT]
  simp only [Functor.map_comp, Category.assoc]
  have hnat_gX :
      (L(X, T; E[b, hX, hT])).map ((Single[X]).map gX) ≫
        ringedToposSinglePullbackComparison E[b, hX, hT] 0 ((P(S, X; E[a, hS, hX])).obj U₀) =
      ringedToposSinglePullbackComparison E[b, hX, hT] 0 ((P(S, X; E[a, hS, hX])).obj M) ≫
        (Single[T]).map ((P(X, T; E[b, hX, hT])).map gX) :=
    ringedToposSinglePullbackComparison_naturality E[b, hX, hT] 0 gX
  rw [← Category.assoc ((L(X, T; E[b, hX, hT])).map ((Single[X]).map
    (Functor.OplaxMonoidal.η (P(S, X; E[a, hS, hX]))))), hnat_η]
  simp only [Category.assoc]
  rw [← Category.assoc ((L(X, T; E[b, hX, hT])).map ((Single[X]).map gX)), hnat_gX]
  have hnat_χ : (L(S, T; E[c, hS, hT])).map κ =
      χ.inv.app K ≫ (L(X, T; E[b, hX, hT])).map ((L(S, X; E[a, hS, hX])).map κ) ≫
        χ.hom.app ((Single[S]).obj M) := by
    have hn := χ.inv.naturality κ
    change (L(S, T; E[c, hS, hT])).map κ ≫ χ.inv.app ((Single[S]).obj M) =
      χ.inv.app K ≫ (L(X, T; E[b, hX, hT])).map ((L(S, X; E[a, hS, hX])).map κ) at hn
    rw [← Category.assoc, ← hn, Category.assoc, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  rw [hnat_χ]
  simp only [Category.assoc]
  rw [← Category.assoc (χ.hom.app ((Single[S]).obj M)),
    dmEtaleTriangle_singlePullbackComparison a b c γ hX hS hT M]
  simp only [Category.assoc, ← Functor.map_comp]
  congr 4
  rw [Iso.hom_inv_id_app_assoc, hunit]

end HodgeAtoms
