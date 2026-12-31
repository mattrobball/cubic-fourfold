module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.fibre_cartesian
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If a morphism is isomorphic to a zero section over a given map, the isomorphism
can be chosen to induce any prescribed comparison of the projections. -/
theorem coneSpecialization_zeroCell {W Z : StackInGroupoids.{u}} {hW : IsDeligneMumford W}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule W}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW r Q)
    (π : StackInGroupoids.Hom Z W) (b : StackInGroupoids.Hom Z D.total)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := D.total.toSchPseudofunctor)) (π.vcomp D.zero) b)
    (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := W.toSchPseudofunctor))
      ((π.vcomp D.zero).vcomp D.proj) (b.vcomp D.proj)) :
    ∃ γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := D.total.toSchPseudofunctor)) (π.vcomp D.zero) b,
      ∀ (T : Scheme.{u}) (y : Z.toSchPseudofunctor.obj ⟨op T⟩),
        (D.proj.app ⟨op T⟩).toFunctor.map (cellAt γ.hom ⟨op T⟩ y) =
          cellAt θ.hom ⟨op T⟩ y := by
  apply exists_iso_of_bundleTotal_universal_eq_withCell hW Q D _ _ θ
  intro y
  let a := π.vcomp D.zero
  have ha : D.universal.1 (op ((map a).obj y)) =
      (0 : Q.carrier.val.obj (op ((map D.proj).obj ((map a).obj y)))) :=
    D.zero_universal ((map π).obj y)
  let f := (coGrothendieckMapIso e).inv.app y
  have hb : D.universal.1 (op ((map b).obj y)) =
      (0 : Q.carrier.val.obj (op ((map D.proj).obj ((map b).obj y)))) := by
    refine (D.universal.2 f.op).symm.trans ?_
    change Q.carrier.val.map ((map D.proj).map f).op (D.universal.1 (op ((map a).obj y))) = _
    rw [ha]
    exact map_zero _
  rw [ha, hb]
  exact (map_zero (Q.carrier.val.map ((coGrothendieckMapIso θ).hom.app y).op).hom).symm

end HodgeAtoms.Stack
