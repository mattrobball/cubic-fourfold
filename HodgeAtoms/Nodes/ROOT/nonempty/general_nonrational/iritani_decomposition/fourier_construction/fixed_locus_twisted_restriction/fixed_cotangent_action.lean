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
    (A : RelativeDmCotangentPresentation M.toBase)
    (i : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2) M) (C : RelativeDmCotangentPresentation ((StackOver.ofSlice F.val F.property.1 F.property.2)).toBase)
    {ρ : ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X ⟶ T.X}
variable (H : StackInGroupoids.Hom (groupSchemeActionProduct ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X (StackOver.ofSlice F.val F.property.1 F.property.2)).X (groupSchemeActionProduct T.X M).X)
variable (hj : H.vcomp (actFst (G := T.X) M.toBase) = (actFst (G := ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X) ((StackOver.ofSlice F.val F.property.1 F.property.2)).toBase).vcomp (schemeStackMap ρ.left))
variable (before : ((groupSchemeActionProjectionPseudofunctor ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X (StackOver.ofSlice F.val F.property.1 F.property.2)) ≫ i.left : (groupSchemeActionProduct ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X (StackOver.ofSlice F.val F.property.1 F.property.2)).X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅ H ≫ (groupSchemeActionProjectionPseudofunctor T.X M))
variable (after : (((trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) F)).smul ≫ i.left : (groupSchemeActionProduct ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X (StackOver.ofSlice F.val F.property.1 F.property.2)).X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅ H ≫ act.smul)
local notation "S₀" => Spec (CommRingCat.of k)
local notation "WTor" => splitTorusOver S₀ (ULift.{0} (Fin r))
local notation "Base" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
local notation "Z" => StackOver.ofSlice F.val F.property.1 F.property.2
local notation "π" => groupSchemeActionProjectionPseudofunctor T.X M
local notation "π₀" => groupSchemeActionProjectionPseudofunctor (WTor).X Z
local notation "act₀" => trivialDmStackGroupAction WTor F
local notation "h₀" => schemeStack_isDeligneMumford S₀
include hbase hj flat

/-- The two action squares restrict the absolute cotangent comparison to
the trivial action of the fixed component. -/
theorem bigJFixed_fixed_cotangent_action
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (Z).X.toSchPseudofunctor) (G := (Base).X.toSchPseudofunctor))
      (i.left ⋆ᵥ M.toBase) ((Z).toBase ⋆ᵥ (Base).toBase))
    (CX : RelativeDmCotangentPresentation m.onProduct) :
    let hS := schemeStack_isDeligneMumford (Spec (CommRingCat.of k))
    let δ := (RelativeDmCotangentDescent hM hF
      hS.isAlgebraicStack hS.isAlgebraicStack M.toBase (Z).toBase
      i.left (Base).toBase cell A C).val
    let hTX := groupSchemeActionProduct_isDeligneMumford T M
      hM
    let hTF := groupSchemeActionProduct_isDeligneMumford WTor (Z)
      hF
    let hTS := groupSchemeActionProduct_isDeligneMumford T Base hS
    let oL := dmCotangentTorusLinearization (G := T.X) (X := M) (Y := Base) m hM
      hS.isAlgebraicStack hTX hTS.isAlgebraicStack A CX
      flat
    (fixedObstructionDescentIso (F := (Z).X) (X := M.X) (TF := (groupSchemeActionProduct (WTor).X Z).X) (TX := (groupSchemeActionProduct T.X M).X) i.left H
      π act.smul π₀ (act₀).smul
      before after hM hF hTX hTF (A.cotangentObject hM hS.isAlgebraicStack)
      oL).hom ≫
        (dmStackDerivedPullback (X := (Z).X) (X' := (groupSchemeActionProduct (WTor).X Z).X) (act₀).smul hF hTF).map δ =
      (dmStackDerivedPullback (X := (Z).X) (X' := (groupSchemeActionProduct (WTor).X Z).X) π₀ hF hTF).map δ ≫
        (dmCotangentTorusLinearization (G := (WTor).X) (X := Z) (Y := Base)
          (trivialCotangentEquivariantMorphism r F)
          hF hS.isAlgebraicStack hTF
          (groupSchemeActionProduct_isDeligneMumford WTor Base hS).isAlgebraicStack
          C
          (trivialCotangentProductPresentation r F hF)
          (splitTorusOver_flat (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).hom := by
  intro hS δ hTX hTF hTS oL
  let hWS := groupSchemeActionProduct_isDeligneMumford WTor Base hS
  let n := trivialCotangentEquivariantMorphism r F
  let CF := trivialCotangentProductPresentation r F hF
  have fh := splitTorusOver_flat (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
  have eh := trivialSchemeStackGroupAction_smul_eq_proj (G := (WTor).X)
  obtain ⟨ec⟩ := actionProduct_changeGroup_baseCell
    ρ
    H m.onProduct n.onProduct
    (actFst (G := T.X) M.toBase)
    (actFst (G := (WTor).X) (Z).toBase)
    m.onProduct_fst n.onProduct_fst hj
  have bp := groupSchemeActionProductChangeGroup_snd
    ρ Base
  have ba : (groupSchemeActionProductChangeGroup
        ρ Base).vcomp
        baseAct.smul =
      (trivialSchemeStackGroupAction (S := Spec (CommRingCat.of k)) (G := (WTor).X)).smul := by
    rw [hbase]
    exact bp.trans eh.symm
  have hg := dmCotangentTorusLinearization_hom_comp (X := M) (Y := Base)
    m hM hS.isAlgebraicStack hTX hTS.isAlgebraicStack
    A CX flat
  have hh := dmCotangentTorusLinearization_hom_comp (X := (Z)) (Y := Base)
    n hF hS.isAlgebraicStack hTF hWS.isAlgebraicStack C CF fh
  have hi := (dmCotangentActionSquareIsos (X := (Z)) (Y := Base)
    n hF hS.isAlgebraicStack hTF hWS.isAlgebraicStack C CF fh).2
  apply cotangent_linearization_of_squares (S := Spec (CommRingCat.of k))
    hF hM hTF hTX hS.isAlgebraicStack hTS.isAlgebraicStack
    hWS.isAlgebraicStack
  · exact ec
  · exact Pseudofunctor.StrongTrans.rightUnitor
      (groupSchemeActionProjectionPseudofunctor (WTor).X Base) ≪≫ eqToIso bp.symm
  · exact Pseudofunctor.StrongTrans.rightUnitor
      (trivialSchemeStackGroupAction (S := Spec (CommRingCat.of k)) (G := (WTor).X)).smul ≪≫
      eqToIso ba.symm
  · exact hg
  · exact hh
  · exact hi

end HodgeAtoms.Stack
