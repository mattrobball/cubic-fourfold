module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_reverse_square
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_shrink_inverse
import all HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
import all HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api



public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry Limits MarkedCurveSections TorsorCoconeDescent
local notation "S" => Spec (CommRingCat.of ℂ)
theorem contact_witness_projection
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over)) :
    letI := degreeStableMapProperty_isClosed X n β
    let A := degreeStableMapCoherentAction X T hT n β
    let c := stableMapLabelledCurveForgettingWitness X T hT n β
    ∀ {a b : Grothendieck (deloopedPresheaf (yonedaGrp.obj T))}
      (z : A.action.obj ⟨a⟩) (w : A.action.obj ⟨b⟩) (u : a ⟶ b)
      (v : (A.action.map u.toLoc).toFunctor.obj z ⟶ w),
      let k := (c.naturality u.toLoc).inv.toNatTrans.app z ≫ (c.app ⟨b⟩).toFunctor.map v
      ∀ [hk : IsIso k],
      HEq (familyHom (n := n) (T := b.base.unop.left) (inv k)).left.hom
        (yoneda.map v.hom.iso.inv.hom.curve.hom ≫
          (PreservesPullback.iso yoneda z.obj.of.obj.curve.toBase u.base.unop.left).hom) := by
  intro A c a b z w u v k hk
  apply heq_of_eq
  dsimp only [k, c, stableMapLabelledCurveForgettingWitness,
    stableMapLabelledCurveForgettingNaturality, stableMapLabelledCurveForgettingApp,
    Cat.Hom.isoMk_inv, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_inv_app,
    Functor.mapIso_inv, Functor.toCatHom_toFunctor]
  erw [contact_shrink_inverse (n := n) (T := b.base.unop.left)]
  rfl

end HodgeAtoms.Stack
