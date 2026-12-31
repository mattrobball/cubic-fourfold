module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_lift_laws.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_lift_laws.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_affine_sections.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_independence
import Mathlib.Tactic.Choose

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_coordinates.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cell_change.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cell_change.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_sections.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

attribute [local instance] FrameTestSystem.act

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {z : X.toSchPseudofunctor ⟶ B} {e : (schemeStack S).toSchPseudofunctor ⟶ B}
    {H : Grp (Over S)} {Y : StackInGroupoids.{0}}
    (F : FrameTestSystem z e H (FrameAffineTest.U (X := X)) FrameAffineTest.v)

local notation "base(" V ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U V) (FrameSchemeChart.v V) (FrameSchemeChart.aff V))
local notation "along(" W "," g ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U W) (Pseudofunctor.StrongTrans.vcomp (FrameSchemeChart.v W) g) (FrameSchemeChart.aff W))

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

variable {Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (i : StackInGroupoids.Hom Y X) (k : StackInGroupoids.Hom Z Y)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison scheme map of a pasted pair is the composite of the individual lifts. -/
theorem framePairLiftComposite
    (U : FrameSchemeChart X) (V : FrameSchemeChart Y) (W : FrameSchemeChart Z)
    (s : (sectionPairPresheaf i U.obj hX hY).obj (op V.obj))
    (t : (sectionPairPresheaf k V.obj hY hZ).obj (op W.obj))
    {f : F.W along(V,i) ⟶ F.W base(U)} {u : F.W along(W,k.vcomp i) ⟶ F.W along(V,i)}
    (hf : FramePairLift F hX hY i U V s f) (hu : FrameCompositeLift F hY hZ k i V W t u) :
    FramePairLift F hX hZ (k.vcomp i) U W
      (etaleCompositeSectionPair i k hX hY hZ U.obj V.obj W.obj s t) (u ≫ f) := by
  unfold FramePairLift at hf ⊢
  unfold FrameCompositeLift at hu
  have h := etaleCompositeSectionPair_fst i k hX hY hZ U.obj V.obj W.obj s t
  refine frameTestArrowCongr (frameTestArrowComp hu hf)
    (congrArg (fun a => a.hom) h.symm) ?_
  intro T p
  rw [← Functor.map_comp]
  let r := etaleCompositeSectionPair i k hX hY hZ U.obj V.obj W.obj s t
  let R := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r.2 ⟨op T⟩)).app ⟨⟨p⟩⟩
  let S₀ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s.2 ⟨op T⟩)).app
    ⟨⟨t.1.hom.app (op T) p⟩⟩
  let T₀ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t.2 ⟨op T⟩)).app ⟨⟨p⟩⟩
  have hr : R = S₀ ≪≫ (i.app ⟨op T⟩).toFunctor.mapIso T₀ := by
    apply Iso.ext
    simp only [R,S₀,T₀,r,Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom,Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom]
    exact etaleCompositeSectionPair_snd_app i k hX hY hZ U.obj V.obj W.obj s t ⟨op T⟩ ⟨⟨p⟩⟩
  have he := congrArg Iso.inv hr
  simp only [R,S₀,T₀,r,Iso.trans_inv,Functor.mapIso_inv,Iso.app_inv,Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_inv] at he
  exact (congrArg (z.app ⟨op T⟩).toFunctor.map he.symm).heq

set_option backward.isDefEq.respectTransparency false in
/-- The iterated section map, including the canonical composition isomorphism, is additive. -/
theorem frameSectionIteratedAdd
    (M : DifferentialStackModules X) (V : FrameSchemeChart Y) (W : FrameSchemeChart Z)
    (t : (sectionPairPresheaf k V.obj hY hZ).obj (op W.obj))
    (x y : ((dmModulePullback i hX hY).obj M).val.obj (op V.obj)) :
    frameSectionIterated hX hY hZ i k M V W t (x + y) =
      frameSectionIterated hX hY hZ i k M V W t x +
        frameSectionIterated hX hY hZ i k M V W t y := by
  unfold frameSectionIterated
  rw [etaleSectionPullbackPub_add,map_add]

set_option backward.isDefEq.respectTransparency false in
/-- The iterated section map respects multiplication by pulled functions. -/
theorem frameSectionIteratedScalar
    (M : DifferentialStackModules X) (V : FrameSchemeChart Y) (W : FrameSchemeChart Z)
    (t : (sectionPairPresheaf k V.obj hY hZ).obj (op W.obj))
    (c : globalFunctions V.obj.V.obj) (x : ((dmModulePullback i hX hY).obj M).val.obj (op V.obj)) :
    frameSectionIterated hX hY hZ i k M V W t (chartRingSection Y V.obj c • x) =
      chartRingSection Z W.obj (globalFunctionsMap t.1.hom c) •
        frameSectionIterated hX hY hZ i k M V W t x := by
  unfold frameSectionIterated
  rw [etaleSectionPullbackPub_smul,map_smul]

variable {F} {M : DifferentialStackModules X} {C : FrameAtlasCoordinates F M}

set_option backward.isDefEq.respectTransparency false in
/-- Iterated section pullback in the coordinates of a quasi-coherent atlas is pullback of functions by the lift of the second pair to the comparison schemes. -/
theorem framePullCoordinatesIterated
    (hM : M.IsQuasicoherent)
    (P : FramePullCoordinates C hX hY i) (Q : FramePullCoordinates C hX hZ (k.vcomp i))
    (V : FrameSchemeChart Y) (W : FrameSchemeChart Z)
    (hV : frameHasSectionPair hX hY i V) (hW : frameHasSectionPair hX hZ (k.vcomp i) W)
    (t : (sectionPairPresheaf k V.obj hY hZ).obj (op W.obj))
    (u : F.W along(W,k.vcomp i) ⟶ F.W along(V,i))
    (hu : FrameCompositeLift F hY hZ k i V W t u)
    (hover : u.left ≫ (F.π along(V,i)).left =
      (F.π along(W,k.vcomp i)).left ≫ framePairMap hY hZ k V W t) :
    ∀ x, Q.E W hW (frameSectionIterated hX hY hZ i k M V W t x) =
      u.left.appTop.hom (P.E V hV x) := by
  obtain ⟨U,⟨s⟩⟩ := (show ∃ U : FrameSchemeChart X,
    Nonempty ((sectionPairPresheaf i U.obj hX hY).obj (op V.obj)) from hV)
  let π := (F.π along(V,i)).left
  let ρ := (F.π along(W,k.vcomp i)).left
  refine frameSectionCoordinateExt hX hY i M hM U V s
    (u.left.appTop.hom.comp (π.appTop.hom.comp (frameChartEvaluation V).toRingHom))
    (fun x => Q.E W hW (frameSectionIterated hX hY hZ i k M V W t x))
    (fun x => u.left.appTop.hom (P.E V hV x))
    (by intros; rw [frameSectionIteratedAdd,map_add]) (by intros; rw [map_add,map_add])
    ?_ (by intros; rw [P.smul,map_mul]; rfl) ?_
  · intro c x
    rw [frameSectionIteratedScalar,Q.smul]
    congr 1
    have ht : t.1.hom = yoneda.map (framePairMap hY hZ k V W t) :=
      (yoneda.map_preimage (X := W.U) (Y := V.U) t.1.hom).symm
    rw [ht]
    refine (congrArg ρ.appTop.hom (representedGlobalSectionsEvaluation_map V.U W.U
      (framePairMap hY hZ k V W t) c).symm).trans ?_
    exact congrArg (fun l : (F.W along(W,k.vcomp i)).left ⟶ V.U =>
      l.appTop.hom (frameChartEvaluation V c)) hover.symm
  · intro x
    obtain ⟨f,_,_,hf⟩ := framePairLiftExists F hX hY i U V s
    rw [frameSectionPullbackComp,Q.gen W hW U _ _ (framePairLiftComposite F hX hY hZ i k
      U V W s t hf hu),P.gen V hV U s f hf]
    rfl

end HodgeAtoms
