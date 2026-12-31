module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_extension
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_detection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import Mathlib.LinearAlgebra.TensorPower.Basic
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- Evaluating an adjoint map at a section of an inverse image is applying the
map to the evaluated unit section. -/
private theorem dmEvaluateAdjointUnit {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor))}
    (φ : (dmModulePullback g hY hY').obj
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ⟶ M) :
    ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U))
      (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose (etaleTopology Y'.toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})).obj M)
        (inducedEtaleRingedToposMorphism g hY hY').geometric a
        (((dmModulePullbackAdj g hY hY').homEquiv
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).1
          M φ).val.app
          (op V)
          ((sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b)) =
      φ.val.app (op U)
        (evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf _ ⋙
            sheafCompose (etaleTopology Y'.toSchPseudofunctor)
              (forget AddCommGrpCat.{u + 1})).obj
            ((dmModulePullback g hY hY').obj
              (sheafDifferentialPair
                (inducedEtaleRingedToposMorphism p hX hY).structureMap).1))
          (inducedEtaleRingedToposMorphism g hY hY').geometric a
          (((dmModulePullbackAdj g hY hY').unit.app
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.app
            (op V)
            ((sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b))) := by
  intro V U a b
  have hψ : (((dmModulePullbackAdj g hY hY').homEquiv _ M φ).val.app (op V)
        ((sheafDifferentialPair
          (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b))
      = (((inducedEtaleRingedToposMorphism g hY hY').geometric.R.map
          ((SheafOfModules.toSheaf _ ⋙
            sheafCompose (etaleTopology Y'.toSchPseudofunctor)
              (forget AddCommGrpCat.{u + 1})).map φ)).hom.app (op V)
        (((dmModulePullbackAdj g hY hY').unit.app _).val.app (op V)
          ((sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b))) := by
    rw [CategoryTheory.Adjunction.homEquiv_apply]
    rfl
  rw [hψ]
  exact evaluateDirectImageSection_map _ _ a _

/-- Base change of relative differentials on the small étale sites of DM stacks.
The comparison is characterized by its effect on the universal derivations. -/
@[blueprint "dm_relative_differential_base_change"]
theorem dmRelativeDifferentialBaseChange {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (f : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom Y' Y)
    (_cart : IsTwoCartesian g p' p f) :
    ∃! e : (dmModulePullback g hY hY').obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ≅
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1,
      DmRelativeDifferentialOnSections hX hY hX' hY' p p' g e.hom := by
  obtain ⟨cell⟩ := IsTwoCartesian.twoCell _cart
  obtain ⟨fwd, hfwd, hfwduniq⟩ :=
    dmRelativeDifferentialOnSquare hX hY hX' hY' p p' g f cell
  have hfwd' : ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U))
      (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose (etaleTopology Y'.toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})).obj
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1)
        (inducedEtaleRingedToposMorphism g hY hY').geometric a
        ((((dmModulePullbackAdj g hY hY').homEquiv
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p hX hY).structureMap).1
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1
            fwd).val.app (op V)
          ((sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b))) =
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
          (cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) :=
    (dmRelativeDifferentialOnSections_iff hX hY hX' hY' p p' g _).1 hfwd
  obtain ⟨D, hD⟩ := dmRelativeDerivationExtension hX hY hX' hY' p p' f g _cart
  obtain ⟨rev, hpostD⟩ :=
    (sheafDifferentialPair_universal
      (inducedEtaleRingedToposMorphism p' hX' hY').structureMap
      ((dmModulePullback g hY hY').obj
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism p hX hY).structureMap).1)).2 D
  have hrev : ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U))
      (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
      rev.val.app (op U)
        ((sheafDifferentialPair
          (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
          (cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap a b)) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose (etaleTopology Y'.toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback g hY hY').obj
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p hX hY).structureMap).1))
        (inducedEtaleRingedToposMorphism g hY hY').geometric a
        (((dmModulePullbackAdj g hY hY').unit.app
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.app
          (op V)
          ((sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b)) := by
    intro V U a b
    rw [← hD V U a b, ← hpostD]
    exact (PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply _ _ _).symm
  have comp1 : rev ≫ fwd = 𝟙 _ := by
    apply (sheafDifferentialPair_universal
      (inducedEtaleRingedToposMorphism p' hX' hY').structureMap _).1
    have hpost : (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.postcomp
        (SheafOfModules.Hom.val
          (𝟙 (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1)) =
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2 := by
      apply PresheafOfModulesOfCommRing.Derivation.ext
      funext W
      apply AddMonoidHom.ext
      intro x
      simp [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    simp only [hpost]
    apply dmRelativeDerivationDetection hX hY hX' hY' p p' f g _cart
    intro V U a b
    simp only [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    calc ((rev ≫ fwd).val.app (op U))
          ((sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
            (cotangentPulledBackRingSections
              (inducedEtaleRingedToposMorphism g hY hY').geometric
              (inducedEtaleRingedToposMorphism g hY hY').structureMap a b)) =
        fwd.val.app (op U)
          (rev.val.app (op U)
            ((sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
              (cotangentPulledBackRingSections
                (inducedEtaleRingedToposMorphism g hY hY').geometric
                (inducedEtaleRingedToposMorphism g hY hY').structureMap a b))) := rfl
      _ = fwd.val.app (op U)
          (evaluateDirectImageSection
            (F := (SheafOfModules.toSheaf _ ⋙
              sheafCompose (etaleTopology Y'.toSchPseudofunctor)
                (forget AddCommGrpCat.{u + 1})).obj
              ((dmModulePullback g hY hY').obj
                (sheafDifferentialPair
                  (inducedEtaleRingedToposMorphism p hX hY).structureMap).1))
            (inducedEtaleRingedToposMorphism g hY hY').geometric a
            (((dmModulePullbackAdj g hY hY').unit.app
              (sheafDifferentialPair
                (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.app
              (op V)
              ((sheafDifferentialPair
                (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b))) := by
        rw [hrev V U a b]
      _ = (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
            (cotangentPulledBackRingSections
              (inducedEtaleRingedToposMorphism g hY hY').geometric
              (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) := by
        rw [← dmEvaluateAdjointUnit hX hY hX' hY' p p' g fwd V U a b]
        exact hfwd' V U a b
  have comp2 : fwd ≫ rev = 𝟙 _ := by
    apply ((dmModulePullbackAdj g hY hY').homEquiv _ _).injective
    have hadj : (dmModulePullbackAdj g hY hY').homEquiv
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).1
          ((dmModulePullback g hY hY').obj
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p hX hY).structureMap).1)
          (𝟙 ((dmModulePullback g hY hY').obj
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p hX hY).structureMap).1)) =
        (dmModulePullbackAdj g hY hY').unit.app
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 := by
      simp [Adjunction.homEquiv_unit]
    rw [hadj]
    apply (sheafDifferentialPair_universal
      (inducedEtaleRingedToposMorphism p hX hY).structureMap _).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext W
    apply AddMonoidHom.ext
    intro b
    refine evaluateDirectImageSection_ext
      (inducedEtaleRingedToposMorphism g hY hY').geometric
      (F := (SheafOfModules.toSheaf _ ⋙
        sheafCompose (etaleTopology Y'.toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).obj
        ((dmModulePullback g hY hY').obj
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).1))
      (V := W.unop) ?_
    intro U a
    show evaluateDirectImageSection _ a _ = evaluateDirectImageSection _ a _
    simp only [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    rw [dmEvaluateAdjointUnit hX hY hX' hY' p p' g (fwd ≫ rev) W.unop U a b]
    have e2 : fwd.val.app (op U)
          (evaluateDirectImageSection
            (F := (SheafOfModules.toSheaf _ ⋙
              sheafCompose (etaleTopology Y'.toSchPseudofunctor)
                (forget AddCommGrpCat.{u + 1})).obj
              ((dmModulePullback g hY hY').obj
                (sheafDifferentialPair
                  (inducedEtaleRingedToposMorphism p hX hY).structureMap).1))
            (inducedEtaleRingedToposMorphism g hY hY').geometric a
            (((dmModulePullbackAdj g hY hY').unit.app
              (sheafDifferentialPair
                (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.app
              (op W.unop)
              ((sheafDifferentialPair
                (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b))) =
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
          (cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) := by
      rw [← dmEvaluateAdjointUnit hX hY hX' hY' p p' g fwd W.unop U a b]
      exact hfwd' W.unop U a b
    show rev.val.app (op U) (fwd.val.app (op U) _) = _
    rw [e2]
    exact hrev W.unop U a b
  refine ⟨⟨fwd, rev, comp2, comp1⟩, hfwd, ?_⟩
  intro e' he'
  apply Iso.ext
  exact hfwduniq e'.hom he'

end HodgeAtoms
