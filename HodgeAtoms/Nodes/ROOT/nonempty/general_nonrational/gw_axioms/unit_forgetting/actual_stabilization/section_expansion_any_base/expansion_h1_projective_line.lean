module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import StacksFrontier.AlgebraicGeometry.SchemeIsoStructureSheafCohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_h1

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Replacing a rational point of a prestable curve by a projective line
preserves the vanishing of first cohomology of the structure sheaf. -/
theorem expansion_subsingleton_cohomology_one_of_projectiveLine
    {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (q : X ⟶ Spec (.of K)) [PrestableFamily q]
    (p : Y ⟶ Spec (.of K)) [PrestableFamily p]
    (r : X ⟶ Y) (hr : r ≫ p = q)
    (δ : Spec (.of K) ⟶ Y) (hδ : δ ≫ p = 𝟙 _)
    {j : projectiveLine K ⟶ X}
    (hp : IsPullback j (projectiveLine K ↘ Spec (.of K)) r δ)
    (hy : IsClosed ({δ (IsLocalRing.closedPoint K)} : Set Y))
    (hu : IsIso (r ∣_ (⟨{δ (IsLocalRing.closedPoint K)}ᶜ, hy.isOpen_compl⟩ : Y.Opens)))
    (hY : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit Y.ringCatSheaf) 1)) :
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit X.ringCatSheaf) 1) := by
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  have hconn : _root_.IsConnected (r ⁻¹' ({δ pt} : Set Y)) := by
    have heq : Set.range δ = {δ pt} :=
      Set.range_eq_singleton fun x => congrArg δ (Subsingleton.elim x _)
    rw [← heq, ← Scheme.Pullback.range_fst_of_isPullback hp, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image j j.continuous.continuousOn).isConnected
  have hO := expansion_unit_iso q p r hr hy hu hconn
  refine expansion_subsingleton_cohomology_one K q p r hr hO hy hu ?_ hY
  let i := (Spec (.of K)).fromSpecResidueField pt
  have : IsIso i := AlgebraicGeometry.Spec.isIso_fromSpecResidueField pt
  have : IsIso (δ.residueFieldMap pt) := isIso_residueFieldMap_section hδ pt
  let v := inv i ≫ Spec.map (δ.residueFieldMap pt)
  have hv : v ≫ Y.fromSpecResidueField (δ pt) = δ := by
    dsimp only [v]
    rw [Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact IsIso.inv_hom_id_assoc i δ
  have : IsIso v := by unfold v; infer_instance
  have hpb : IsPullback j ((projectiveLine K ↘ Spec (.of K)) ≫ v)
      r (Y.fromSpecResidueField (δ pt)) :=
    hp.of_iso (Iso.refl _) (Iso.refl _) (asIso v) (Iso.refl _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans hv.symm)
  let e : projectiveLine K ≅ r.fiber (δ pt) := hpb.isoPullback
  have hP : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit (projectiveLine K).ringCatSheaf) 1) :=
    (AlgebraicGeometry.Scheme.Modules.trivialCohomologyBaseLinearEquiv
      K (projectiveLine K) 1).toEquiv.symm.subsingleton
  have hzero := Stacks.Cohomology.SchemeIso.eq_zero_sheafH_of_iso e 1
    (fun a => hP.elim a 0)
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end HodgeAtoms.Stack
