module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.dual_number_germ_basicOpen
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped DualNumber MonoidalCategory

/-- Local frame criterion: if `i(u • e)` pulls back to `ε` along a dual-number
test map and `i(e)` has zero constant term, while the reduced point lies in the
nonvanishing locus of the frame `e`, then that point lies in the nonvanishing
locus of `u • e`. -/
@[blueprint "invertible_ideal_local_frame_nonvanishing"]
theorem invertibleIdealLocalFrame_nonvanishing
    {k : Type u} [Field k] {X : Scheme.{u}}
    (M : X.Modules) [SheafOfModules.isInvertible X M]
    (i : M ⟶ 𝟙_ X.Modules)
    (φ : Spec (CommRingCat.of (DualNumber k)) ⟶ X)
    {U : X.Opens}
    (hU : (⊤ : (Spec (CommRingCat.of (DualNumber k))).Opens) ≤ φ ⁻¹ᵁ U)
    (u : Γ(X, U))
    (e : Γ(M, U))
    (he_nv :
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ φ).base
          (default : Spec (CommRingCat.of k)) ∈ M.nonvanishingLocus e)
    (hprod :
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
        ((φ.appLE U ⊤ hU).hom (i.app U (u • e))) = (ε : DualNumber k))
    (he_fst :
      ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
        ((φ.appLE U ⊤ hU).hom (i.app U e))).fst = 0) :
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ φ).base
        (default : Spec (CommRingCat.of k)) ∈ M.nonvanishingLocus (u • e) := by
  set x :=
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ φ).base
      (default : Spec (CommRingCat.of k))
  have happ : i.app U (u • e) = u * (show Γ(X, U) from i.app U e) := by
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.unit_smul_eq_mul]
  have hprod' :
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
        ((φ.appLE U ⊤ hU).hom (u * (show Γ(X, U) from i.app U e))) = (ε : DualNumber k) := by
    rwa [← happ]
  have hbasic : x ∈ X.basicOpen u :=
    dualNumberGerm_mem_basicOpen φ hU u (show Γ(X, U) from i.app U e) hprod' he_fst
  rw [Scheme.Modules.nonvanishingLocus_smul]
  exact ⟨hbasic, he_nv⟩

end HodgeAtoms
