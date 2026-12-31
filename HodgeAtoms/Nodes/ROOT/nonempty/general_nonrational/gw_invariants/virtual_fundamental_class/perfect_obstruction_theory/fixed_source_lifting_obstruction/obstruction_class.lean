module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_lifts_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.chart_finite_products
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxHeartbeats 100000

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

variable {S T T' Y : Scheme.{u}}
    (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q]
    {X X' : AlgSpace.{u}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))

local notation "coeff" => coefficientSheaf q (i ≫ b')
    ((Scheme.Modules.pullback i).obj i.ker.sheaf) (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
    X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf

include hi square flat in
/-- The fixed-source lifting obstruction over a scheme `S` in degree-one étale cohomology.
The base thickening is square-zero in the sense of `IsSquareZeroThickening`. Choose an
affine étale cover with lifts on the functorially lifted charts of the square-zero source
thickening. Transport these lifts to sections of the derivation pseudo-torsor, take
the Čech class of their first-minus-second differences, and apply the Čech-to-derived
comparison. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class"]
def fixedSourceObstructionClass :
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    Sheaf.H ((SheafOfModules.toSheaf (O X)).obj coeff) 1 := by
  letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  let M := coeff
  let P : HodgeAtoms.PseudoTorsor ((abelianSheafToGrpSheaf (Et X)).obj
      ((SheafOfModules.toSheaf (O X)).obj M)) := canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf
  have affineLifts : ∃ V : FormalCoproduct.{u + 1} (Charts X),
      ((Et X).CoversTop V.obj ∧ ∀ k, IsAffine (V.obj k).U) ∧
      Nonempty (∀ k, P.sheaf.obj.obj (op (V.obj k))) := by
    obtain ⟨V, hV, ⟨lifts⟩⟩ :=
      existsSquareZeroAffineEtaleLocalLifts i hi b' q j π π' square f hf
    let liftsToSections := eqToHom (canonicalDerivationPseudoTorsor_sheaf i hi b' q j π π' square flat f hf).symm
    exact ⟨V, hV, ⟨fun k => liftsToSections.hom.app (op (V.obj k)) (lifts k)⟩⟩
  letI : HasFiniteProducts (WithTerminal (Charts X)) :=
    schemeObjectSite_withTerminal_hasFiniteProducts X
  exact HodgeAtoms.PseudoTorsor.derivedCechClass.{u + 1, 0} P
    affineLifts.choose.obj affineLifts.choose_spec.1.1 affineLifts.choose_spec.2.some

end HodgeAtoms.Stack
