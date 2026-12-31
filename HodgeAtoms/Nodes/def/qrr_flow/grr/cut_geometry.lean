module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.normalized_resolution
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_character
import HodgeAtoms.Nodes.«def».qrr_flow.symmetry
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».qrr_flow.grr.universal_atlas
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.etale_target_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_finite
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_pullback
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_sections
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.Stack

namespace HodgeAtoms
open HodgeAtoms.Stack


open Stack SchemeEtaleZariski
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
set_option backward.isDefEq.respectTransparency false
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option cleanup.letToHave false


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
set_option backward.isDefEq.respectTransparency false

/-- The glued family over the matching stack admits branch and node maps
with the normalization square for the structure sheaf. -/
theorem qrrFlowGRRCutGeometry (Y : SmoothProjectiveComplexVariety)
    {nG nL nR : ℕ} {βG βL βR : H₂(Y)}
    {Q : StackOver (Spec (.of ℂ))} (hQ : IsSeparatedDMFiniteType Q)
    (fL : StackOver.Hom Q (stableMapDMRealization Y nL βL))
    (fR : StackOver.Hom Q (stableMapDMRealization Y nR βR))
    (fG : StackOver.Hom Q (stableMapDMRealization Y nG βG))
    {i : Fin nL} {j : Fin nR} {e : OneNodeMarks i j ≃ Fin nG}
    (cut : OneNodeCutGluing Y i j e fL fR fG)
    (UG : StableMapUniversalCurve Y nG βG)
    (UL : StableMapUniversalCurve Y nL βL)
    (UR : StableMapUniversalCurve Y nR βR) :
    ∃ (C : StackOver (Spec (.of ℂ))) (L R : StackInGroupoids.{0})
    (π : StackOver.Hom C Q) (hC : IsDeligneMumford C.X)
    (data : StackAcyclicPushforwardData π hC hQ.1)
    (hL : IsDeligneMumford L) (hR : IsDeligneMumford R)
    (l : StackInGroupoids.Hom L C.X) (r : StackInGroupoids.Hom R C.X)
    (σ : StackInGroupoids.Hom Q.X C.X)
    (πL : StackInGroupoids.Hom L Q.X) (πR : StackInGroupoids.Hom R Q.X)
    (el : Cell(L,Q.X; πL,l.vcomp π.left)) (er : Cell(R,Q.X; πR,r.vcomp π.left))
    (es : Cell(Q.X,Q.X; Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor,σ.vcomp π.left))
    (ev : StackInGroupoids.Hom C.X (schemeStack Y.scheme))
    (uG : StackInGroupoids.Hom C.X UG.curve)
    (sqG : TwoCartesianSquareAt (Y := C.X.toSchPseudofunctor) UG.proj fG.left uG π.left)
    (cG : Cell(C.X,schemeStack Y.scheme; uG.vcomp UG.f,ev))
    (uL : StackInGroupoids.Hom L UL.curve)
    (sqL : TwoCartesianSquareAt (Y := L.toSchPseudofunctor) UL.proj fL.left uL πL)
    (cL : Cell(L,schemeStack Y.scheme; uL.vcomp UL.f,l.vcomp ev))
    (uR : StackInGroupoids.Hom R UR.curve)
    (sqR : TwoCartesianSquareAt (Y := R.toSchPseudofunctor) UR.proj fR.left uR πR)
    (cR : Cell(R,schemeStack Y.scheme; uR.vcomp UR.f,r.vcomp ev))
    (_ : Cell(Q.X,schemeStack Y.scheme; fR.left.vcomp
      ((evaluationProductMorphism Y nR βR).left.vcomp
        (schemeStackMap (WidePullback.π (fun _ : Fin nR => Y.over.hom) j))),σ.vcomp ev)),
    let A := inducedEtaleRingedToposMorphism l hC hL
    let B := inducedEtaleRingedToposMorphism r hC hR
    let Z := inducedEtaleRingedToposMorphism σ hC hQ.1
    let left := (Sheaf.moduleDirectImage A).obj (𝟙_ (ModEt[L]))
    let right := (Sheaf.moduleDirectImage B).obj (𝟙_ (ModEt[R]))
    let node := (Sheaf.moduleDirectImage Z).obj (𝟙_ (ModEt[Q.X]))
    ∃ (a : 𝟙_ (ModEt[C.X]) ⟶ left) (b : 𝟙_ (ModEt[C.X]) ⟶ right)
      (f : left ⟶ node) (g : right ⟶ node), IsPullback a b f g ∧ Epi f := by
  obtain ⟨hC, ⟨data⟩, ⟨sqG⟩⟩ := qrrFlowGRRCutPullback hQ.1 fG UG
  obtain ⟨hL, -, ⟨sqL⟩⟩ := qrrFlowGRRCutPullback hQ.1 fL UL
  obtain ⟨hR, -, ⟨sqR⟩⟩ := qrrFlowGRRCutPullback hQ.1 fR UR
  obtain ⟨l, r, s, ⟨eL⟩, ⟨eR⟩, ⟨e₀⟩, vL, vR, vS, f, g, -, -, hp, hf⟩ :=
    qrrFlowGRRCutSections hQ.1 cut UG UL UR hC hL hR
  exact ⟨_, _, _, _, hC, data, hL, hR, l, r, s, _, _, eL.symm, eR.symm, e₀.symm, _, _, sqG, Iso.refl _,
    _, sqL, eqToIso vL, _, sqR, eqToIso vR, eqToIso vS, _, _, f, g, hp, hf⟩

end HodgeAtoms
