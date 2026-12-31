module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrameSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineSections
import StacksFrontier.AlgebraicGeometry.SectionsColimit.PullbackComp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pushforward)
open Stacks.AlgebraicGeometry.SectionsColimit

namespace HodgeAtoms

universe u

/-- Two ways of restricting the sheaf of a module along a commutative square of affine schemes
agree if they agree on the sections that come from the module. -/
theorem affineSquare_of_sections {A B A' B' : CommRingCat.{u}} {i : Spec B ⟶ Spec A}
    {j : Spec A' ⟶ Spec A} {k : Spec B' ⟶ Spec B} {i' : Spec B' ⟶ Spec A'} (w : k ≫ i = i' ≫ j)
    {M : ModuleCat.{u} A} {N : (Spec B).Modules} {M' : (Spec A').Modules}
    {N' : (Spec B').Modules} (ε : (pullback i).obj ((tilde.functor A).obj M) ≅ N)
    (d : (pullback k).obj N ≅ N') (g : (pullback j).obj ((tilde.functor A).obj M) ≅ M')
    (ε' : (pullback i').obj M' ≅ N')
    (s : M → moduleSpecΓFunctor.obj N) (t : M → moduleSpecΓFunctor.obj M')
    (s' : M → moduleSpecΓFunctor.obj N')
    (hs : ∀ m, (moduleSpecΓFunctor.map ε.hom).hom ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app _)).hom
          ((tilde.toTildeΓNatIso.hom.app M).hom m)) = s m)
    (hd : ∀ m, (moduleSpecΓFunctor.map d.hom).hom ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app _)).hom (s m)) = s' m)
    (hg : ∀ m, (moduleSpecΓFunctor.map g.hom).hom ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _)).hom
          ((tilde.toTildeΓNatIso.hom.app M).hom m)) = t m)
    (hs' : ∀ m, (moduleSpecΓFunctor.map ε'.hom).hom ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction i').unit.app _)).hom (t m)) = s' m) :
    (Scheme.Modules.pullbackCongr w.symm).app _ ≪≫ ((Scheme.Modules.pullbackComp k i).app _).symm ≪≫
        (pullback k).mapIso ε ≪≫ d =
      ((Scheme.Modules.pullbackComp i' j).app _).symm ≪≫ (pullback i').mapIso g ≪≫ ε' := by
  apply Iso.ext
  refine pullback_tilde_hom_ext (i' ≫ j) fun m ↦ ?_
  refine Eq.trans (b := s' m) ?_ (Eq.symm ?_)
  · refine specSections_comp_three _ _ _ _ (moduleSpecΓ_map_pullbackCongr_unit_apply w.symm _ _)
      (moduleSpecΓ_map_pullbackComp_inv_unit_apply _ _ _ _) ?_
    exact specSections_comp_two _ _ _ ((moduleSpecΓ_map_pullback_map_unit_apply k ε.hom _).trans
      (congrArg _ (hs m))) (hd m)
  · exact specSections_comp_three _ _ _ _ (moduleSpecΓ_map_pullbackComp_inv_unit_apply _ _ _ _)
      ((moduleSpecΓ_map_pullback_map_unit_apply i' g.hom _).trans (congrArg _ (hg m))) (hs' m)

/-- The two ways of restricting the sheaf of `A ⧸ I`, seen on the closed subscheme, to the closed
subscheme of a second affine scheme agree. -/
theorem affineSquare_sheaf {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (hI : I ≤ I'.comap φ)
    {i : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of A)}
    {i' : Spec (CommRingCat.of (A' ⧸ I')) ⟶ Spec (CommRingCat.of A')}
    {k : Spec (CommRingCat.of (A' ⧸ I')) ⟶ Spec (CommRingCat.of (A ⧸ I))}
    {j : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A)}
    (hk : k = Spec.map (CommRingCat.ofHom (Ideal.quotientMap I' φ hI)))
    (w : k ≫ i = i' ≫ j)
    (ε : (pullback i).obj ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (ULift.{u} (A ⧸ I)))) ≅
      tilde (R := CommRingCat.of (A ⧸ I)) (ModuleCat.of (A ⧸ I) (ULift.{u} (A ⧸ I))))
    (ε' : (pullback i').obj
        ((tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' (ULift.{u} (A' ⧸ I')))) ≅
      tilde (R := CommRingCat.of (A' ⧸ I')) (ModuleCat.of (A' ⧸ I') (ULift.{u} (A' ⧸ I'))))
    (g : (pullback j).obj
        ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (ULift.{u} (A ⧸ I)))) ≅
      (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' (ULift.{u} (A' ⧸ I'))))
    (hε : ∀ m : ULift.{u} (A ⧸ I), (moduleSpecΓFunctor.map ε.hom).hom ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app _)).hom
          (((tilde.toTildeΓNatIso (R := CommRingCat.of A)).hom.app
            (ModuleCat.of A (ULift.{u} (A ⧸ I)))).hom m)) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of (A ⧸ I))).hom.app
        (ModuleCat.of (A ⧸ I) (ULift.{u} (A ⧸ I)))).hom m)
    (hε' : ∀ m : ULift.{u} (A' ⧸ I'), (moduleSpecΓFunctor.map ε'.hom).hom ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction i').unit.app _)).hom
          (((tilde.toTildeΓNatIso (R := CommRingCat.of A')).hom.app
            (ModuleCat.of A' (ULift.{u} (A' ⧸ I')))).hom m)) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of (A' ⧸ I'))).hom.app
        (ModuleCat.of (A' ⧸ I') (ULift.{u} (A' ⧸ I')))).hom m)
    (hg : ∀ m : ULift.{u} (A ⧸ I), (moduleSpecΓFunctor.map g.hom).hom ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _)).hom
          (((tilde.toTildeΓNatIso (R := CommRingCat.of A)).hom.app
            (ModuleCat.of A (ULift.{u} (A ⧸ I)))).hom m)) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of A')).hom.app
        (ModuleCat.of A' (ULift.{u} (A' ⧸ I')))).hom (ULift.up (Ideal.quotientMap I' φ hI m.down))) :
    (Scheme.Modules.pullbackCongr w.symm).app _ ≪≫ ((Scheme.Modules.pullbackComp k i).app _).symm ≪≫
        (pullback k).mapIso ε ≪≫ affineUnitFrame k =
      ((Scheme.Modules.pullbackComp i' j).app _).symm ≪≫ (pullback i').mapIso g ≪≫ ε' := by
  refine affineSquare_of_sections w ε (affineUnitFrame k) g ε' _ _ _ hε (fun m ↦ ?_) hg
    (fun m ↦ hε' _)
  subst hk
  exact affineUnitFrame_section (Ideal.quotientMap I' φ hI) m

end HodgeAtoms
