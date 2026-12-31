module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.self_etale_cotangent
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_sections_etale
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct

universe u

namespace HodgeAtoms

/-- On identity charts the square of affine cotangent coordinates follows
from the change of coordinates of the pulled-back differential generators. -/
theorem self_cotangent_square_of_generators
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    {M N : (Spec (CommRingCat.of L)).Modules} (t : M ⟶ N)
    (E : M ≅ (tilde.functor (CommRingCat.of L)).obj
      (ModuleCat.of L (L ⊗[K] (Algebra.Extension.self R K).CotangentSpace)))
    (e : N ≅ (tilde.functor (CommRingCat.of L)).obj
      (ModuleCat.of L (Algebra.Extension.self R L).CotangentSpace))
    (a : K → Γ(M, ⊤)) (b : L → Γ(N, ⊤))
    (ha : ∀ x, E.hom.app ⊤ (a x) = tilde.toOpen (R := CommRingCat.of L)
      (ModuleCat.of L (L ⊗[K] (Algebra.Extension.self R K).CotangentSpace)) ⊤
        ((1 : L) ⊗ₜ[K] (((1 : K) ⊗ₜ[K] (KaehlerDifferential.D R K x : Ω[K⁄R])) :
          K ⊗[K] Ω[K⁄R])))
    (hb : ∀ y, e.hom.app ⊤ (b y) = tilde.toOpen (R := CommRingCat.of L)
      (ModuleCat.of L (Algebra.Extension.self R L).CotangentSpace) ⊤
        (((1 : L) ⊗ₜ[L] (KaehlerDifferential.D R L y : Ω[L⁄R])) : L ⊗[L] Ω[L⁄R]))
    (ht : ∀ x, t.app ⊤ (a x) = b (algebraMap K L x)) :
    t ≫ e.hom = E.hom ≫ (tilde.functor (CommRingCat.of L)).map (ModuleCat.ofHom
      ((Algebra.Extension.CotangentSpace.map
        (self_extension_map (R := R) (K := K) (L := L))).liftBaseChange L)) := by
  apply (cancel_epi E.inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply tilde_baseChange_cotangentSpace_hom_ext (Algebra.Extension.self R K)
  intro x
  have hi := (congrArg (E.inv.app ⊤) (ha x)).symm.trans
    (Stacks.SheafOfModules.iso_inv_hom_app_apply E (op ⊤) (a x))
  have hmap := (LinearMap.liftBaseChange_one_tmul L
    (Algebra.Extension.CotangentSpace.map
      (self_extension_map (R := R) (K := K) (L := L)))
    (((1 : K) ⊗ₜ[K] (KaehlerDifferential.D R K x : Ω[K⁄R])) : K ⊗[K] Ω[K⁄R])).trans
    (self_extension_map_cotangentSpace_generator (R := R) (K := K) (L := L) x)
  exact (congrArg (fun z => e.hom.app ⊤ (t.app ⊤ z)) hi).trans
    ((congrArg (e.hom.app ⊤) (ht x)).trans ((hb _).trans
      (congrArg (tilde.toOpen (R := CommRingCat.of L)
        (ModuleCat.of L (Algebra.Extension.self R L).CotangentSpace) ⊤) hmap.symm)))

end HodgeAtoms
