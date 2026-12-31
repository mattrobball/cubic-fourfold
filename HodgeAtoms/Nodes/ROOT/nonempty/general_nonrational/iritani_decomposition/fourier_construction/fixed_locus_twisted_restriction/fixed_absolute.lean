module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
public import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent.api
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.linearization_squares
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.cotangent_equivariant
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.api
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.restricted_naturality
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.invariant_composite
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.invariant_aut
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.projector_absorb
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow_invariant
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
open HodgeAtoms.EquivariantFixedComponentData
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
variable {k : Type} [Field k] {r : ℕ}
local infixr:80 " ⋆ᵥ " => Pseudofunctor.StrongTrans.vcomp
variable {T : Grp (Over (Spec (CommRingCat.of k)))} {M : StackOver (Spec (CommRingCat.of k))} {F : FppfSliceStack (Spec (CommRingCat.of k))}
variable (hM : IsDeligneMumford M.X) (hF : IsDeligneMumford ((StackOver.ofSlice F.val F.property.1 F.property.2)).X)
    {act : DmStackGroupAction (G := T.X) M.X M.toBase}
    {baseAct : DmStackGroupAction (G := T.X) (((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))))).X (((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))))).toBase}
    (m : EquivariantDmStackMorphism M.X (((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))))).X M.toBase (((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))))).toBase M.toBase act baseAct)
    (hbase : baseAct.smul = groupSchemeActionProjectionPseudofunctor T.X ((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))))
    {flat : Flat T.X.hom}
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := ((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))))) m hM ((schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))).isAlgebraicStack
      (groupSchemeActionProduct_isDeligneMumford T M hM)
      (groupSchemeActionProduct_isDeligneMumford T ((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))) (schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))).isAlgebraicStack flat)
    (i : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2) M) (C : RelativeDmCotangentPresentation ((StackOver.ofSlice F.val F.property.1 F.property.2)).toBase)
    {ρ : ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X ⟶ T.X}
variable (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X hF (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) F) ((dmStackDerivedPullback (X := M.X) (X' := ((StackOver.ofSlice F.val F.property.1 F.property.2)).X) i.left hM hF).obj (DerivedCategory.Q.obj E.underlying.resolution))
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (StackOver.ofSlice F.val F.property.1 F.property.2) hF) (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (StackOver.ofSlice F.val F.property.1 F.property.2) hF) (smallEtaleHasDerivedCategory _))
    (hres : IsRestrictedActionGroupoidIso (F := ((StackOver.ofSlice F.val F.property.1 F.property.2)).X) (X := M.X) (TF := (groupSchemeActionProduct ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X (StackOver.ofSlice F.val F.property.1 F.property.2)).X) (TX := (groupSchemeActionProduct T.X M).X) i.left (schemeStackMap ρ.left)
      (actFst (G := T.X) M.toBase) (actFst (G := ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X) ((StackOver.ofSlice F.val F.property.1 F.property.2)).toBase) (groupSchemeActionProjectionPseudofunctor T.X M) act.smul (groupSchemeActionProjectionPseudofunctor ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X (StackOver.ofSlice F.val F.property.1 F.property.2)) ((trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) F)).smul
      hM hF (groupSchemeActionProduct_isDeligneMumford T M hM)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (StackOver.ofSlice F.val F.property.1 F.property.2) hF) (DerivedCategory.Q.obj E.underlying.resolution) E.sourceDescent.descentIso desc.descentIso)
local notation "S₀" => Spec (CommRingCat.of k)
local notation "WTor" => splitTorusOver S₀ (ULift.{0} (Fin r))
local notation "Base" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
local notation "Z" => StackOver.ofSlice F.val F.property.1 F.property.2
local notation "π" => groupSchemeActionProjectionPseudofunctor T.X M
local notation "π₀" => groupSchemeActionProjectionPseudofunctor (WTor).X Z
local notation "act₀" => trivialDmStackGroupAction WTor F
local notation "h₀" => schemeStack_isDeligneMumford S₀
local notation "K₀" => DerivedCategory.Q.obj E.underlying.resolution
local notation "J₀" => (dmStackDerivedPullback (X := M.X) (X' := (Z).X) i.left hM hF).obj K₀
include hbase hres
/-- Restriction of the absolute obstruction arrow factors through weight zero. -/
theorem bigJFixed_fixed_absolute
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (Z).X.toSchPseudofunctor) (G := (Base).X.toSchPseudofunctor))
      (i.left ⋆ᵥ M.toBase) ((Z).toBase ⋆ᵥ (Base).toBase)) :
    let hS := schemeStack_isDeligneMumford (Spec (CommRingCat.of k))
    let δ := (RelativeDmCotangentDescent hM hF
      hS.isAlgebraicStack hS.isAlgebraicStack M.toBase (Z).toBase
      i.left (Base).toBase cell E.underlying.presentation C).val
    let c := (dmStackDerivedPullback i.left hM hF).map
      E.underlying.morphism ≫ δ
    derivedWeightProjector r F hF J₀
      desc 1 ≫ c = c := by
  intro hS δ c
  have hqc := (isDmSmallQcoh_iff hF
    (C.cotangentObject hF hS.isAlgebraicStack)).mpr
    (relativeDmCotangent_cohomology_isQuasicoherent C hF hS.isAlgebraicStack)
  exact derivedWeightProjector_one_absorb r F hF
    desc hqc c (bigJFixed_fixed_arrow_invariant hM hF m hbase E i C desc hres cell)

end HodgeAtoms.Stack
