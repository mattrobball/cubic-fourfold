module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.scheme_conormal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.conormal_restrict.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ideal_model
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
local notation "Cell(" A "," B ";" a "," b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "R[" A "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The conormal map of a curve, pulled to a lifted chart, agrees with the coefficient
map on schemes after applying the chart comparison on the source. -/
theorem traceKernel_chart_conormal_restrict
    {T T' U V : Scheme.{0}} (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (k : U ⟶ V) (hk : IsSquareZeroThickening k)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (πP : StackInGroupoids.Hom P (schemeStack T))
    {X X' : AlgSpace.{0}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π))
    (f : StackInGroupoids.Hom (ofAlgSpace X') (schemeStack T'))
    (c : Cell(ofAlgSpace X, schemeStack T'; (r.vcomp πP).vcomp (schemeStackMap i), (algebraicSpaceStackMap j).vcomp f))
    (u : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X))
    (v : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace X'))
    (d : Cell(schemeStack U, ofAlgSpace X'; u.vcomp (algebraicSpaceStackMap j), (schemeStackMap k).vcomp v))
    (a : U ⟶ T) (b : V ⟶ T') (w : a ≫ i = k ≫ b)
    (p : Cell(schemeStack U, schemeStack T; u.vcomp (algebraicSpaceStackMap π), schemeStackMap a))
    (q : Cell(schemeStack V, schemeStack T'; schemeStackMap b, v.vcomp f)) :
    let hX := algebraicSpace_isDeligneMumford X
    let hX' := algebraicSpace_isDeligneMumford X'
    let jS := algebraicSpaceStackMap j
    let g := r.vcomp πP
    let I := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
    let J := inducedEtaleRingedToposMorphism jS hX' hX
    let K := inducedEtaleRingedToposMorphism (schemeStackMap k) (SDM V) (SDM U)
    let F := inducedEtaleRingedToposMorphism f (SDM T') hX'
    let G := inducedEtaleRingedToposMorphism g (SDM T) hX
    let H := inducedEtaleRingedToposMorphism u hX (SDM U)
    let L := inducedEtaleRingedToposMorphism v hX' (SDM V)
    let A := (I.squareBaseRingMap J F G (etaleRingedToposSquareIso (SDM T) (SDM T') hX hX' (schemeStackMap i) f g jS c)).1
    let B := (J.squareBaseRingMap K L H (etaleRingedToposSquareIso hX hX' (SDM U) (SDM V) jS v u (schemeStackMap k) d)).1
    ∀ μ, isConormalSectionMap I.structureMap J.structureMap G A μ →
    let n := chartPullbackComparisonHom hP πP X r π eπ (comparisonIdeal i) u a p
    let l := (etaleModuleCompIso πP r (SDM T) hP hX).inv.app (comparisonIdeal i) ≫ μ
    ∃ ψ, isConormalSectionMap J.structureMap K.structureMap H B ψ ∧
      n ≫ (modulePullback (R[ofAlgSpace X]) (R[schemeStack U]) H).map l ≫ ψ =
        squareZeroEtaleCoefficientMap hi hk w := by
  intro hX hX' jS g I J K F G H L A B μ hμ n l
  have hm := (traceKernel_conormal_canonical (SDM T) (SDM T') hX hX' (schemeStackMap i) f g jS c μ).mp hμ
  let p' := p.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u eπ.symm
  let e := (schemeStackMap_comp_eq a i).symm.trans
    ((congrArg schemeStackMap w).trans (schemeStackMap_comp_eq k b))
  have hg := traceKernel_conormal_restrict (T := T) (S := T') (SDM T) (SDM T') hX hX'
    (SDM U) (SDM V) (schemeStackMap i) f g jS v u (schemeStackMap k) c d (schemeStackMap a)
    (schemeStackMap b) (eqToIso e) p' q μ (squareZeroEtaleCoefficientMap hi hk w) hm
    (traceKernel_scheme_conormal hi hk w)
  refine hg.elim fun ψ hp => hp.elim fun hψ he => ?_
  refine ⟨ψ, (traceKernel_conormal_canonical hX hX' (SDM U) (SDM V) jS v u (schemeStackMap k) d ψ).mpr hψ, ?_⟩
  have cancel {C D : Type 2} [Category.{1} C] [Category.{1} D] (F : C ⥤ D) {X Y Z : D}
      {M N P : C} (a : X ⟶ Y) (b : Y ⟶ F.obj M) (e : M ≅ N) (v : M ⟶ P)
      (w : F.obj P ⟶ Z) : (a ≫ b ≫ F.map e.hom) ≫ F.map (e.inv ≫ v) ≫ w =
      a ≫ b ≫ F.map v ≫ w := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]
  refine Eq.trans (cancel (modulePullback (R[ofAlgSpace X]) (R[schemeStack U]) H)
    ((etaleModuleTwoIso p' (SDM T) (SDM U)).hom.app (comparisonIdeal i))
    ((etaleModuleCompIso g u (SDM T) hX (SDM U)).hom.app (comparisonIdeal i))
    ((etaleModuleCompIso πP r (SDM T) hP hX).app (comparisonIdeal i)) μ ψ) he

end HodgeAtoms.Stack
