module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_base_motion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_cotangent_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_conormal_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.scheme_differential_pair_relative_differentials_spec_iso
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale.base_isZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_space_base_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
open Scheme.Modules
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "L" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option quotPrecheck false

/-- The ordinary cotangent of the base point over itself is zero. -/
theorem seidelBasePointZero :
    letI : (S).Over S := ⟨𝟙 _⟩
    Limits.IsZero ((S).relativeDifferentials ℂ) := by
  let : (S).Over S := ⟨𝟙 _⟩
  obtain ⟨e⟩ := schemeDifferentialPair_relativeDifferentials_specIso (R := ℂ) (Y := S)
  have : FormallyUnramified (S ↘ S) := inferInstanceAs (FormallyUnramified (𝟙 S))
  exact (schemeDifferentialPair_isZero_of_formallyUnramified (S ↘ S)).of_iso e.symm

/-- The conormal character at a marked endpoint is also its ordinary
cotangent character. -/
theorem seidelEndBaseCotangent (z : 𝟙_ (Over S) ⟶ L) [IsClosedImmersion z.left]
    (a : L ⟶ L) (ca : z.left ≫ a.left = 𝟙 _ ≫ z.left)
    (cb : z.left ≫ 𝟙 _ = 𝟙 _ ≫ z.left)
    (e : 𝟙_ (S).Modules ≅ z.left.conormal.obj) (x : Γ(S, ⊤))
    (he : conormalSquareMap ca = conormalSquareMap cb ≫ globalSectionsSmul _ x) :
    letI : (L).left.Over S := ⟨(L).hom⟩
    letI : a.left.IsOver S := ⟨a.w⟩
    ∃ f : 𝟙_ (S).Modules ≅ (pullback z.left).obj ((L).left.relativeDifferentials ℂ),
      f.hom ≫ pointedCotangentMap z.left z.left a.left (ca.trans (Category.id_comp _)) =
        globalSectionsSmul _ x ≫ f.hom := by
  let : (L).left.Over S := ⟨(L).hom⟩
  let : a.left.IsOver S := ⟨a.w⟩
  let : (S).Over S := ⟨𝟙 _⟩
  have : IsIntegral (L).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  have : SmoothOfRelativeDimension 1 (L).hom := projective_space_smooth_relative_dimension (T := S) 1
  have : Smooth (L).hom := SmoothOfRelativeDimension.smooth 1 _
  have : IsProjective (𝟙 S) := complexSpecIdentity_isProjective
  have : IsProjective (L).hom := by
    have hp := projectiveSpace_base_projective (𝟙 S) complexSpecIdentity_isProjective 1
    rw [Category.comp_id] at hp
    exact hp
  let Y : SmoothProjectiveComplexVariety := { scheme := (L).left, structureMap := (L).hom }
  let F : SmoothProjectiveComplexVariety := { scheme := S, structureMap := 𝟙 _ }
  let i : F.over ⟶ Y.over := Over.homMk z.left z.w
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion z.left)
  let g := conormalToPullbackDifferentialsMap S (L).left (L).hom z.left
  obtain ⟨_, hs, _⟩ := conormalSequence_fixedQuotient S (L).left (L).hom (𝟙 _) z.left z.w
  have : IsIso g := hs.isIso_f_iff.mpr seidelBasePointZero
  let d := pointedCotangentMap z.left z.left a.left (ca.trans (Category.id_comp _))
  have hd : g ≫ d = (pullbackId S).inv.app _ ≫ conormalSquareMap ca ≫ g := by
    unfold d
    rw [pointedCotangentMap_eq]
    exact bigJFixed_conormal_naturality Y F i (Over.homMk a.left a.w) ca
  have hid : g ≫ pointedCotangentMap z.left z.left (𝟙 (L).left) (Category.comp_id _) =
      (pullbackId S).inv.app _ ≫ conormalSquareMap cb ≫ g := by
    rw [pointedCotangentMap_eq]
    exact bigJFixed_conormal_naturality Y F i (𝟙 _) cb
  rw [pointedCotangentMap_id, Category.comp_id] at hid
  rw [he, Category.assoc, globalSectionsSmul_naturality, ← Category.assoc _ g, ← Category.assoc,
    ← hid] at hd
  refine ⟨e ≪≫ asIso g, ?_⟩
  change (e.hom ≫ g) ≫ d = globalSectionsSmul _ x ≫ e.hom ≫ g
  rw [Category.assoc, hd, ← Category.assoc, globalSectionsSmul_naturality, Category.assoc]

end HodgeAtoms
