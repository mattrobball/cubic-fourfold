module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.Topology.Algebra.ProperAction.Basic


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.projection_formula
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.test_scheme_torsor
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.derived_transpose
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.projection_split
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso.higher_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- `f ≫ g = m` with a split monomorphism `m` gives a split monomorphism `f`. -/
theorem nonempty_splitMono_of_comp_eq {C : Type*} [Category C] {A B D : C}
    {f : A ⟶ B} {g : B ⟶ D} {m : A ⟶ D} (h : f ≫ g = m)
    (s : Nonempty (SplitMono m)) : Nonempty (SplitMono f) := by
  obtain ⟨t⟩ := s
  exact ⟨⟨g ≫ t.retraction, by rw [← Category.assoc, h, t.id]⟩⟩

theorem torusTorsor_split_of_module_epsilon {R : Type u} [CommRing R] (r : ℕ)
    {P Z : StackOver (Spec (CommRingCat.of R))} (q : StackOver.Hom P Z)
    (hP : IsDeligneMumford P.X) (hZ : IsDeligneMumford Z.X)
    (K : DerivedCategory (DifferentialStackModules Z.X)) (hK : IsDmSmallQcoh hZ K) :
    let S := Spec (CommRingCat.of R)
    let T := TauCeti.SplitTorus.groupScheme R (ULift (Fin r))
    let point := Over.mk (𝟙 S)
    let B := quotientStackOver T.X point
    ∀ (z : StackOver.Hom Z B) (e : StackOver.Hom (schemeOverStack point) B)
      (p : StackOver.Hom P (schemeOverStack point)),
      IsTwoCartesian q.left p.left z.left e.left →
      Nonempty (SplitMono (Sheaf.moduleDirectImageLaxMonoidalEpsilon
        (inducedEtaleRingedToposMorphism q.left hZ hP))) →
      Nonempty (SplitMono ((Sheaf.derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism q.left hZ hP)).derivedAdj.unit.app K)) := by
  intro S T point B z e p hcart hs
  let φ := inducedEtaleRingedToposMorphism q.left hZ hP
  let L := Sheaf.ringedToposTotalLeftPullback _ _ φ
  letI : L.Braided := Sheaf.pullback_symmetric_monoidal _ _ φ
  apply splitMono_unit_of_projection (L := L)
    (Sheaf.derivedPullbackDirectImageAdjunction _ _ φ).derivedAdj K
  · refine derivedTranspose_splitMono_of_unit φ (SheafOfModules.unit _)
      ?_ (etaleDerivedTensorUnitIso Z.X) (Functor.Monoidal.εIso L) ?_
    · refine directImage_single_homology_isZero_of_charts q.left hZ hP ?_ _
        (modulePullback_isQuasicoherent q.left hZ hP _ (structureSheafUnit_isQuasicoherent Z.X))
      intro V hV
      obtain ⟨U, hU, ⟨i⟩⟩ := (isAffineEtaleObject_iff V).mp hV
      obtain ⟨M, _⟩ := torusTorsor_testSchemeModel_exists r q z e p hcart U
        (ofPresheafHom i.inv.hom ≫ V.v)
      obtain ⟨w, hw, -, hW, s, -, h⟩ :=
        torusTorsor_affineEtaleChart_cartesian r q hP hZ z e p hcart V hV U hU i M
      exact ⟨_, s, hW, h⟩
    · obtain ⟨eps, heps⟩ := exists_modulePullbackUnitIso _ _ φ
      have result := nonempty_splitMono_of_comp_eq heps hs
      exact Eq.mp (congrArg (fun O => Nonempty (SplitMono
        ((Sheaf.modulePullbackDirectImageAdjunction _ _ φ).unit.app O)))
        (TauCeti.SheafOfModules.tensorUnit_eq
          (R := structureSheafCommRing Z.X.toSchPseudofunctor))) result
  · have hp := torusTorsor_derivedProjection_isIso r q hP hZ K hK z e p hcart
    exact (congrArg IsIso (congrFun (congrFun
      (Sheaf.canonicalProjectionMorphism _ _ φ).2.1
      (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules P.X)))) K)).mp hp

end HodgeAtoms.Stack
