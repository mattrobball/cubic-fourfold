module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.common_target_unit
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_counit_eval
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_detection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.orthogonal_unit_law
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.face_cocycle

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.face_scalars
public noncomputable section
open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback inducedEtaleRingedToposMorphism

open scoped Classical in
/-- Orthogonal idempotent coefficients of an invertible map on the pullback
force the cocycle law for the trivial torus action. -/
theorem splitTorus_cocycleLaw_of_orthogonal {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hH : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)) H)
    (e : TauCeti.SplitTorus.characterGroup (Fin r) → (H ⟶ H))
    (ho : ∀ i k, e i ≫ e k = if i = k then e i else 0) :
    ∀ (l : ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).obj H) ≅ (dmModulePullback (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).obj H),
      (∀ i, e i = dmModuleWeightProjectorOfProjFormula r (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
        (splitTorusProjectionFormula r ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) H hH (l.hom ≫
          (dmModulePullbackCongr hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) (trivialDmStackGroupAction_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))) Y)).hom.app H) i) →
      twoTermCocycleLaw S (splitTorusOver S (ULift.{u} (Fin r))).X hY (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) l := by
  intro l he
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let Z₀ := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Z : StackOver S := ⟨Z₀.X, Z₀.toBase⟩
  let act := trivialDmStackGroupAction T Y
  let P := (groupSchemeActionProduct T.X Z).X
  let p : StackInGroupoids.Hom P Z.X := groupSchemeActionProjectionPseudofunctor T.X Z
  let hP := groupSchemeActionProduct_isDeligneMumford T Z hY
  let hD := groupSchemeActionTriple_isDeligneMumford T Z hY
  let L := dmModulePullback p hY hP
  let N := L.obj H
  have hs : act.smul = p := trivialDmStackGroupAction_smul_eq_proj T Y
  let α : N ≅ N := l ≪≫ (dmModulePullbackCongr hY hP hs).app H
  have h := splitTorus_weight_detection r Z hY H hH e ho α he
  dsimp only at h
  obtain ⟨ha, hd⟩ := h
  let m := act.mulWhisker
  let b := act.assoc ≫ₛ act.actWhisker
  let d := act.faceDrop
  let σ (k : StackInGroupoids.Hom (tripDom (G := T.X) Z.toBase) P) (i : TauCeti.SplitTorus.characterGroup (Fin r)) :=
    dmMonomialEndo (S := S) (r := r) (R := tripDom (G := T.X) Z.toBase) (k ≫ₛ actFst (G := T.X) Z.toBase) (i : Fin r → ℤ)
  refine twoTermCocycleLaw_of_scalar_faces (G := T.X) (toBase := Z.toBase) (H := H) hY act hP hD (p := p) rfl hs
    (m := m) (b := b) (r := d) rfl rfl rfl l α
    (dmModulePullback_iso_trans_inv_heq hY hP hs H l) e
    (fun i => splitTorusMonomialMultiplication Z i) (σ d) (σ b) ha (hd hD d)
    (fun i => dmModulePullback_map_splitTorusMonomial Z hP hD d i N)
    (fun i => dmModulePullback_map_splitTorusMonomial Z hP hD b i N) ?_
  intro i
  refine (dmModulePullback_map_splitTorusMonomial Z hP hD m i N).trans ?_
  exact congrArg (fun f : 𝟙_ (DifferentialStackModules (tripDom (G := T.X) Z.toBase)) ⟶ 𝟙_ (DifferentialStackModules (tripDom (G := T.X) Z.toBase)) => (λ_ ((dmModulePullback m hP hD).obj N)).inv ≫
    (f ▷ (dmModulePullback m hP hD).obj N) ≫ (λ_ ((dmModulePullback m hP hD).obj N)).hom)
    (dmMonomialEndo_trivialAction_mul r Y i)


end HodgeAtoms
