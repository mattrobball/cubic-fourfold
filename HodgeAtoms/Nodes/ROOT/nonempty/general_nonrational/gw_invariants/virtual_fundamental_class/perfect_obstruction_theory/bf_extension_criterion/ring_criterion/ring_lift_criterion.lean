module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SeparatorUnivLE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cochain_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cocycle_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_map_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.injective_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.pointwise_lift

/-!
# The truncated cotangent map vanishes only if the ring map lifts

A square of sheaves of rings `A ⟶ B`, `A' ⟶ B'` along a morphism of ringed topoi, with `A' ⟶ B'`
locally surjective of square-zero kernel, has a diagonal `B ⟶ A'` as soon as the cotangent map of
the square vanishes after truncating the cotangent complex of `A' ⟶ B'` in degrees `≥ -1`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}

/-- **The ring lifting criterion.** Consider a square of sheaves of rings `A ⟶ B`, `A' ⟶ B'`
along a morphism `g` of ringed topoi, with `A' ⟶ B'` locally surjective of square-zero kernel `I`.
If the cotangent map `g^* L_{B/A} ⟶ L_{B'/A'}` becomes zero in `τ_{≥ -1} L_{B'/A'}`, there is a
map `s : g^{-1} B ⟶ A'` making both triangles of the square commute. -/
theorem exists_ringLift_of_cotangentMap_truncation_eq_zero (φ : A ⟶ B) (φ' : A' ⟶ B')
    (g : RingedToposMorphism B B') (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    (I : SheafOfModules.{w} (ringCatSheaf B'))
    (m : (SheafOfModules.restrictScalars
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ')).obj I ⟶
        SheafOfModules.unit (ringCatSheaf A'))
    (surj : Sheaf.IsLocallySurjective φ')
    (inj : ∀ U : D, Function.Injective (m.val.app (op U)))
    (ker : ∀ (U : D) (t : A'.obj.obj (op U)),
      φ'.hom.app (op U) t = 0 ↔ t ∈ Set.range (m.val.app (op U)))
    (sq : ∀ (U : D) (s t : I.val.obj (op U)),
      @Mul.mul (A'.obj.obj (op U)) inferInstance
        (m.val.app (op U) s) (m.val.app (op U) t) = 0)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (hz : ringedToposCotangentMap φ φ' g a comm ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ')) = 0) :
    ∃ s : (ringedInverseImage g.geometric).obj B ⟶ A',
      (ringedInverseImage g.geometric).map φ ≫ s = a ∧ s ≫ φ' = g.structureMap := by
  let F := modulePullback B B' g
  have : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
  let S := (AlgebraicTopology.alternatingFaceMapComplex
    (SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ)
  let T := (AlgebraicTopology.alternatingFaceMapComplex
    (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')
  obtain ⟨n, hn, hc⟩ := exists_cotangentMap_cochain_components φ φ' g a comm
  have hiso := isIso_pullbackCochainComparison_cotangent φ g
  have hz' : DerivedCategory.Q.map n ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (DerivedCategory.Q.obj (T.extend ComplexShape.embeddingDownNat)) = 0 := by
    have e := (congrArg (· ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ'))) hn).symm.trans hz
    refine (cancel_epi ((ringedToposPullbackCochainComparison B B' g).app
      (cotangentCochainComplexOfSheafMap.{w} φ))).1 ?_
    exact (Category.assoc _ _ _).symm.trans (e.trans comp_zero.symm)
  have : EnoughInjectives (SheafOfModules.{w} (ringCatSheaf B')) :=
    Stacks.SheafOfModules.enoughInjectives_of_univLE.{w} (ringCatSheaf B')
  obtain ⟨E, hE, κ, hκ, h, e₁, e₂⟩ := exists_nullhomotopy_of_truncGE_comp_eq_zero n hz'
  obtain ⟨γ, δ, H, hγe, hd, hγ, hH₁, hH₀⟩ := exists_transposed_nullhomotopy
    (modulePullbackDirectImageAdjunction B B' g) S T
    (fun i => (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
      (op (SimplexCategory.mk i))) rfl rfl n (hc 0 0 rfl) (hc 1 (-1) rfl) κ h e₁ e₂
  obtain ⟨e, he, -⟩ := cotangentConormalHomology_existsUnique φ' I m surj inj ker sq
  obtain ⟨ι, z, hι, hex, hπ⟩ := exists_kernel_embedding_of_quasiIsoAt κ e
  refine CocycleSections.exists_diagonal_of_nullhomotopy comm surj γ δ (E.d (-1) 0) H hγ hd hH₁
    hH₀ ι z hex (fun U t => m.val.app (op U) t) (fun U => map_zero (m.val.app (op U)).hom)
    (fun U t => (ker U _).2 ⟨t, rfl⟩) (fun U j hj => (ker U j).1 hj) (fun U t => ?_)
  obtain ⟨y, hy₁, hy₂⟩ := he U t
  have h₁ := (congrArg (ι.val.app (op U)) hy₂).symm
  have h₂ := congrArg (fun k => k.val.app (op U) y) hπ
  have h₃ := congrArg ((κ.f (-1)).val.app (op U)) hy₁
  have h₄ := congrArg (fun k => k.val.app (op U)
    (cotangentSheafGenerator φ' 1 U (MvPolynomial.X (MvPolynomial.C (m.val.app (op U) t))) -
      cotangentSheafGenerator φ' 1 U (MvPolynomial.X (MvPolynomial.C 0)))) hγe
  refine h₁.trans (h₂.trans (h₃.trans (h₄.symm.trans ?_)))
  refine (map_sub (γ.val.app (op U)).hom _ _).trans ?_
  exact congrArg₂ (· - ·) (CocycleSections.cocycleValue_eq γ U _).symm
    (CocycleSections.cocycleValue_eq γ U _).symm

end HodgeAtoms.Stack
