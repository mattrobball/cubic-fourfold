module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.BundleTwistVanishing

public section

open CategoryTheory Opposite
open PresheafOfModulesOfCommRing

universe u v w

namespace HodgeAtoms

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {S R : Sheaf J CommRingCat.{u}}

/-- Transport of sectionwise generation by a relative derivation along an
isomorphism of site objects. -/
@[blueprint "stack_relative_differential_sheaf_span_range_d_of_iso"]
theorem sheafDifferentialPair_span_range_d_eq_top_of_iso
    {M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
    {α : S ⟶ R} (d : Derivation' M.val α.hom)
    {U V : C} (i : U ≅ V)
    (h : Submodule.span (↑(R.obj.obj (op U)))
        (Set.range fun a : ↑(R.obj.obj (op U)) => d.d a) = ⊤) :
    Submodule.span (↑(R.obj.obj (op V)))
        (Set.range fun a : ↑(R.obj.obj (op V)) => d.d a) = ⊤ := by
  have hcomp : i.hom.op ≫ i.inv.op = 𝟙 (op V) := congrArg Opposite.op i.inv_hom_id
  have hF := Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.span_range_eq_top_of_semilinear_surjective
    (fun a : ↑(R.obj.obj (op U)) => R.obj.map i.inv.op a)
    (fun m : ↑(M.val.obj (op U)) => M.val.map i.inv.op m)
    (by simp)
    (fun a b => map_add _ _ _)
    (fun r m => PresheafOfModules.map_smul M.val i.inv.op r m)
    (fun y => ⟨M.val.map i.hom.op y, by
      have key : ∀ z : ↑(M.val.obj (op V)),
          (M.val.map i.inv.op) ((M.val.map i.hom.op) z) = z := by
        intro z
        rw [← PresheafOfModules.map_comp_apply, hcomp, PresheafOfModules.map_id]
        rfl
      exact key y⟩)
    (fun a : ↑(R.obj.obj (op U)) => d.d a) h
  have hle : Submodule.span (↑(R.obj.obj (op V)))
        (Set.range fun a : ↑(R.obj.obj (op U)) => M.val.map i.inv.op (d.d a)) ≤
      Submodule.span (↑(R.obj.obj (op V)))
        (Set.range fun a : ↑(R.obj.obj (op V)) => d.d a) := by
    apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨R.obj.map i.inv.op a, Derivation.d_map d i.inv.op a⟩
  exact eq_top_iff.mpr (hF.ge.trans hle)

end HodgeAtoms
