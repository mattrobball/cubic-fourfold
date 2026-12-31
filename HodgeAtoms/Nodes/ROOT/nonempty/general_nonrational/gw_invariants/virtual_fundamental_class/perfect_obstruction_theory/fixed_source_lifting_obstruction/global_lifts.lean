module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import HodgeAtoms.Nodes.def.stack_layer.proper_space_hom
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Data.Nat.Upto
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.cech_affine_cover_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts.global_h0_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.coefficient_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.fixedSourceObstructionClass_eq_affineEtaleClass

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

variable {S T T' Y : Scheme.{u}}
    [IsAffine T] [IsAffine T'] (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q]
    {X X' : AlgSpace.{u}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (proper : IsProperHom π.hom)
    (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))

include hi square proper flat in
/-- The fixed-source lifting obstruction vanishes exactly when the morphism lifts globally.
If a global lift exists, the set of lifts carries the torsor structure under the degree-zero
cohomology of the coefficient sheaf induced by addition of coefficient sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts"]
theorem fixedSourceObstructionClass_eq_zero_iff_exists_global_lift :
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    let Lift := {g : X' ⟶ AlgSpace.ofScheme.obj Y //
      j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'}
    let p := AlgSpace.ofScheme.map q
    let X₀ := Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    let X₁ := Over.mk (π' ≫ AlgSpace.ofScheme.map b')
    let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
      change j ≫ π' ≫ AlgSpace.ofScheme.map b' = π ≫ AlgSpace.ofScheme.map (i ≫ b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
    let hj := squareZeroBaseChange_nilpotent i hi j π π' square
    let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
    let restrictLifts := Equiv.ofBijective _ (HodgeAtoms.sheaf_of_local_lifts p f₀ j₀ hj).2
    let asOver (g : Lift) : {g' : X₁ ⟶ Over.mk p // j₀ ≫ g' = f₀} :=
      ⟨Over.homMk g.val g.property.2, Over.OverMorphism.ext g.property.1⟩
    let F := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q (i ≫ b')
        ((Scheme.Modules.pullback i).obj i.ker.sheaf)
        (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
        X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)
    let toSections (D : Sheaf.H F 0) :=
      AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafΓAdj (Et X) AddCommGrpCat.{u + 1}).homEquiv _ F
          (Abelian.Ext.addEquiv₀ D))
    let P := canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf
    let e : P.sheaf = L := canonicalDerivationPseudoTorsor_sheaf i hi b' q j π π' square flat f hf
    (fixedSourceObstructionClass i hi b' q j π π' square flat f hf = 0 ↔
      Nonempty Lift) ∧
    ∀ _ : Lift, ∃ torsor : AddTorsor (Sheaf.H F 0) Lift,
      letI := torsor
      ∀ (g : Lift) (D : Sheaf.H F 0) (V : Charts X),
        let toLocal := Equiv.cast (congrArg
          (fun Q : Sheaf (Et X) (Type (u + 1)) => Q.obj.obj (op V)) e)
        let DV := F.ΓRes (op V) (toSections D)
        let a := abelianSheafToGrpSheafObjEquiv F (op V) (.ofAdd DV)
        (restrictLifts (asOver (D +ᵥ g))).val (op V) =
          toLocal (a • toLocal.symm ((restrictLifts (asOver g)).val (op V))) := by
  classical
  let _ : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  intro Lift p X₀ X₁ f₀ j₀ hj L restrictLifts asOver F toSections P e
  let overEquiv : Lift ≃ {g' : X₁ ⟶ Over.mk p // j₀ ≫ g' = f₀} :=
    { toFun := asOver
      invFun := fun g => ⟨g.val.left, congrArg Over.Hom.left g.property, g.val.w⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Over.OverMorphism.ext rfl) }
  let localEquiv : Lift ≃ L.obj.sections := overEquiv.trans restrictLifts
  let transport := Equiv.cast (congrArg
    (fun Q : Sheaf (Et X) (Type (u + 1)) => Q.obj.sections) e)
  let liftEquiv : Lift ≃ P.sheaf.obj.sections := localEquiv.trans transport.symm
  have vanishes : fixedSourceObstructionClass i hi b' q j π π' square flat f hf = 0 ↔
      Nonempty P.sheaf.obj.sections := by
    obtain ⟨V, hV, ⟨s⟩⟩ := existsSquareZeroAffineEtaleLocalLifts i hi b' q j π π' square f hf
    let t (k : V.I) : P.sheaf.obj.obj (op (V.obj k)) := (eqToHom e.symm).hom.app _ (s k)
    obtain ⟨products, comparison⟩ :=
      cech_affine_cover_cohomology T X π ((isProperHom_iff _).mp proper).1
    let _ : HasFiniteProducts (WithTerminal (Charts X)) := products
    have hqc := coefficientSheaf_isQuasicoherent q (i ≫ b')
      ((Scheme.Modules.pullback i).obj i.ker.sheaf)
      (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
      X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf
    let cmp := AddCommGrpCat.ofHom (siteCechToSheafCohomology.{u + 1, 0} V.obj hV.1 F 1)
    have : IsIso cmp := comparison.2.1 V hV _ hqc 1
    rw [fixedSourceObstructionClass_eq_affineEtaleClass i hi b' q j π π' square flat f hf V hV t]
    exact HodgeAtoms.PseudoTorsor.derivedCechClass_eq_zero_iff_of_injective.{u + 1, 0}
      P V.obj hV.1 t (ConcreteCategory.bijective_of_isIso cmp).1
  refine ⟨vanishes.trans liftEquiv.symm.nonempty_congr, ?_⟩
  intro g₀
  obtain ⟨torsor, ht⟩ := P.exists_globalH0Torsor liftEquiv g₀
  refine ⟨torsor, ?_⟩
  let _ := torsor
  intro g D V
  let loc := Equiv.cast (congrArg
    (fun Q : Sheaf (Et X) (Type (u + 1)) => Q.obj.obj (op V)) e)
  have cast_eval {Q R : Sheaf (Et X) (Type (u + 1))} (h : Q = R) (s : R.obj.sections) :
      ((Equiv.cast (congrArg (fun A : Sheaf (Et X) (Type (u + 1)) => A.obj.sections) h)).symm s).val
        (op V) = (Equiv.cast (congrArg (fun A : Sheaf (Et X) (Type (u + 1)) => A.obj.obj (op V)) h)).symm
          (s.val (op V)) := by
    subst R
    rfl
  have eval (k : Lift) : (liftEquiv k).val (op V) =
      loc.symm ((restrictLifts (asOver k)).val (op V)) := cast_eval e (localEquiv k)
  apply loc.symm.injective
  rw [loc.symm_apply_apply, ← eval, ← eval]
  exact ht g D (op V)

end HodgeAtoms.Stack
