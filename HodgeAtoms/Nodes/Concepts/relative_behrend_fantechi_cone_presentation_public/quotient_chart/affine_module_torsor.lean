module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
public import Mathlib.CategoryTheory.Sites.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_classes_small.affine_quasicoherent_torsor
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts
import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import StacksFrontier.CategoryTheory.FiberedCategory.FiberedInGroupoidsPseudofunctor
import StacksFrontier.CategoryTheory.Sites.Gerbe.Localization

/-! # Torsors under a finite locally free module have sections over affine points -/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The slice of the total category of a stack over a point is the category of schemes over the
base of the point. -/
theorem totalCategory_overPost_isEquivalence (X : StackInGroupoids.{0})
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    (Over.post (X := x) (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).IsEquivalence := by
  haveI : ∀ T : Scheme.{0}, IsGroupoid (X.toSchPseudofunctor.obj ⟨op T⟩) := X.isGroupoid
  have hfib : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids
      (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) :=
    (Stacks.CategoryTheory.Functor.isFiberedInGroupoids_iff_and_isStronglyCartesian_and_isGroupoid
      (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).1.2
      ((CategoryTheory.Functor.isFiberedInGroupoids_iff _).1 inferInstance)
  exact hfib.isEquivalence_overPost x

/-- Coverings of the slice of the big flat site of a stack over a point are the fppf coverings of
schemes over the base of the point. -/
theorem totalCategory_over_mem_iff (X : StackInGroupoids.{0})
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (W : Over x) (R : Sieve W) :
    R ∈ (((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology).over x) W ↔
      R.functorPushforward (Over.post (X := x)
          (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)) ∈
        (Scheme.fppfTopology.over ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj x))
          ((Over.post (X := x)
            (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).obj W) := by
  let p := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor
  have h : (R.functorPushforward (Over.forget x)).functorPushforward p =
      (R.functorPushforward (Over.post (X := x) p)).functorPushforward (Over.forget (p.obj x)) :=
    (Sieve.functorPushforward_comp (Over.forget x) p R).symm.trans
      (Sieve.functorPushforward_comp (Over.post (X := x) p) (Over.forget (p.obj x)) R)
  rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
    Sieve.overEquiv_apply]
  erw [Sieve.overEquiv_apply, ← h]
  exact ⟨fun hR => totalCategory_functorPushforward_mem (fun S => X.isGroupoid S.unop) _ hR,
    fun hR => Functor.mem_restrictedTopology_of_functorPushforward_mem hR⟩

/-- Over a point of a stack with affine base, a torsor under the sheaf of sections of a finite
locally free module has a section over every object of the slice. -/
theorem exists_module_torsor_section_of_isAffine {X : StackInGroupoids.{0}}
    (E : StackFiniteLocallyFreeModule X)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) [IsAffine x.base]
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf
      (((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology).over x)).obj
      (((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))).obj
          E.carrier).over x))) (t : Over x) :
    Nonempty (P.sheaf.obj.obj (op t)) := by
  let p := Over.post (X := x) (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
  haveI : p.IsEquivalence := totalCategory_overPost_isEquivalence X x
  let V : Scheme.{0} := (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj x
  haveI : IsAffine V := inferInstanceAs (IsAffine x.base)
  let M : V.Modules := (E.pullback x).obj
  haveI : M.IsQuasicoherent := inferInstanceAs ((E.pullback x).obj.IsQuasicoherent)
  obtain ⟨β⟩ := nonempty_quasiCoherentPresheafFunctor_iso M
  let bigAb : (Over V)ᵒᵖ ⥤ AddCommGrpCat.{0} :=
    (PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj).obj M.bigPresheaf
  let δ : (Over.forget x).op ⋙ E.carrier.val.presheaf ≅ p.op ⋙ bigAb :=
    (PresheafOfModules.toPresheaf _).mapIso (E.pullbackIso x)
  let u : 𝟭 AddCommGrpCat.{0} ≅ AddCommGrpCat.uliftFunctor.{0, 0} :=
    NatIso.ofComponents (fun A => AddEquiv.ulift.symm.toAddCommGrpIso) (fun f => by ext; rfl)
  exact exists_torsor_section_of_quasicoherent P p.asEquivalence
    (fun W R => totalCategory_over_mem_iff X x W R) M
    (Functor.isoWhiskerLeft _ u.symm ≪≫ β ≪≫
      Functor.isoWhiskerRight (NatIso.op p.asEquivalence.counitIso) bigAb ≪≫
      Functor.isoWhiskerLeft p.asEquivalence.inverse.op δ.symm) t

end HodgeAtoms.Stack
