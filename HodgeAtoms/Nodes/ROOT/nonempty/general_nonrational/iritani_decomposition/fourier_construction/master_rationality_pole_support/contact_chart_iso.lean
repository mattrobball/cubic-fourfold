module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_map
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.hom_ext

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_chart_iso {U : Scheme.{0}} {n : ℕ} (P : PointedPrestableFamily U n)
    {F : MarkedCurveFamily U n} (e : F.space.left.obj ≅ yoneda.obj P.total)
    (hb : e.hom ≫ yoneda.map P.toBase = F.space.hom.hom)
    (hm : ∀ i, yoneda.map (P.marking i) ≫ e.inv = (F.marking i).hom) :
    ∃ i : MarkedCurveFamily.ofPointed P ≅ F, i.hom.1.left.hom = e.inv ∧
      i.inv.1.left.hom = e.hom := by
  exact ⟨{ hom := MarkedCurveFamily.homMk e.inv ((Iso.inv_comp_eq e).2 hb.symm) hm
           inv := MarkedCurveFamily.homMk e.hom hb (fun j => (Iso.comp_inv_eq e.symm).2 (hm j).symm)
           hom_inv_id := MarkedCurveFamily.hom_ext e.inv_hom_id
           inv_hom_id := MarkedCurveFamily.hom_ext e.hom_inv_id }, rfl, rfl⟩

end HodgeAtoms.Stack
