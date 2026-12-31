module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiCartesianModuleFaces

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_mate
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_dm_mate

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_transport
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor X
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)

/-- A map of quotients that takes differential generators to their pullbacks
across a cartesian square is invertible. -/
theorem isIso_of_relative_quotient_generators
    {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y) (l : StackInGroupoids.Hom X' X)
    (hc : IsTwoCartesian g p' p l)
    {A B : SheafOfModules.{u+1} (ringCatSheaf (Ring Y))}
    {A' B' : SheafOfModules.{u+1} (ringCatSheaf (Ring Y'))}
    (q : A ⟶ B) (q' : A' ⟶ B')
    (u₀ : (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ≅ B)
    (v₀ : (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1 ≅ B')
    (x : ∀ V : Chart Y, (Ring Y).obj.obj (op V) → A.val.obj (op V))
    (y : ∀ U : Chart Y', (Ring Y').obj.obj (op U) → A'.val.obj (op U))
    (hx : ∀ (V : Chart Y) (b : (Ring Y).obj.obj (op V)), q.val.app (op V) (x V b) = u₀.hom.val.app (op V)
      ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d (X := op V) b))
    (hy : ∀ (U : Chart Y') (b : (Ring Y').obj.obj (op U)), q'.val.app (op U) (y U b) = v₀.hom.val.app (op U)
      ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d (X := op U) b)) :
    let r := inducedEtaleRingedToposMorphism g hY hY'
    let G := modulePullback (Ring Y) (Ring Y') r
    ∀ (f : G.obj A ⟶ A') (t : G.obj B ⟶ B'),
      G.map q ≫ t = f ≫ q' →
      (∀ (V : Chart Y) (U : Chart Y')
        (a : (r.geometric.L.obj ((presheafToSheaf (etaleTopology (Level Y)) (Type (u+1))).obj
          (yoneda.obj V))).obj.obj (op U)) (b : (Ring Y).obj.obj (op V)),
        f.val.app (op U) (modulePullbackPointValue r A a (x V b)) =
          y U (cotangentPulledBackRingSections r.geometric r.structureMap a b)) →
      IsIso t := by
  intro r G f t h hf
  have hval := dmRelativeDifferential_of_transportedMate
    hX hY
    hX' hY'
    p p' g u₀.hom v₀.inv t
  obtain ⟨z, hz⟩ := hval (fun V U a b => by
    rw [← modulePullbackPointValue_app, ← hx, ← modulePullbackPointValue_naturality]
    have hh := congrArg (fun k => k.val.app (op U) (modulePullbackPointValue r A a (x V b))) h
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] at hh
    rw [hh, hf, hy]
    exact congrArg (fun k => k.val.app (op U)
      ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d (X := op U)
        (cotangentPulledBackRingSections r.geometric r.structureMap a b))) v₀.hom_inv_id)
  obtain ⟨e, he, _⟩ := dmRelativeDifferentialBaseChange
    hX hY
    hX' hY'
    p p' l g hc
  obtain ⟨cell⟩ := IsTwoCartesian.twoCell hc
  have hu := dmRelativeDifferentialOnSquare
    hX hY
    hX' hY' p p'
    g l cell
  have hiso : IsIso (z.hom.app (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ≫ G.map u₀.hom ≫ t ≫ v₀.inv) := by
    rw [hu.unique hz he]
    infer_instance
  rw [isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff] at hiso
  exact hiso

end HodgeAtoms.Stack
