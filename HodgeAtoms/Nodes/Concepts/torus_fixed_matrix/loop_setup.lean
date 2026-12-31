module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.affine_points
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_split
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonObj Obj

universe u

namespace HodgeAtoms

/-- Over an affine base, the points of the source torus of a reparametrization are the points of
the spectrum of the group algebra of a finite-rank free group. -/
theorem torusReparametrization_affineSetup {S : Scheme.{u}} {T : Grp (Over S)}
    (i : TorusReparametrizations T) {A : Type u} [CommRing A]
    (b : Spec (CommRingCat.of A) ⟶ S) :
    ∃ (I : Type u) (_ : Finite I) (_ : IsCommMonObj (torusSpec A I).X)
      (pts : ∀ D : Over (Spec (CommRingCat.of A)),
        (D ⟶ (torusSpec A I).X) ≃* i.presheaf.obj (op ((Over.map b).obj D))),
      (∀ {D E : Over (Spec (CommRingCat.of A))} (f : E ⟶ D) (a : D ⟶ (torusSpec A I).X),
        pts E (f ≫ a) = (i.presheaf.map ((Over.map b).map f).op).hom (pts D a)) ∧
      (∀ (W : Over S) (s t : i.presheaf.obj (op W)), s * t = t * s) := by
  obtain ⟨H, I, hι, ⟨eH⟩, pts, hnat, hcomm⟩ := torusReparametrization_baseChange_splitSetup i b
  let e : H ≅ torusSpec A I := eH ≪≫ splitTorusOverSpecIso A I ≪≫
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def A (TauCeti.SplitTorus.characterGroup I))
  let c (D : Over (Spec (CommRingCat.of A))) : (D ⟶ (torusSpec A I).X) ≃* (D ⟶ H.X) :=
    { toFun := fun a => a ≫ e.inv.hom.hom
      invFun := fun a => a ≫ e.hom.hom.hom
      left_inv := fun a => by
        have h : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ :=
          congrArg (fun k => k.hom.hom) e.inv_hom_id
        exact (Category.assoc a _ _).trans ((congrArg (a ≫ ·) h).trans (Category.comp_id a))
      right_inv := fun a => by
        have h : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ :=
          congrArg (fun k => k.hom.hom) e.hom_inv_id
        exact (Category.assoc a _ _).trans ((congrArg (a ≫ ·) h).trans (Category.comp_id a))
      map_mul' := fun a a' => MonObj.mul_comp a a' e.inv.hom.hom }
  refine ⟨I, hι, inferInstance, fun D => (c D).trans (pts D), fun f a => ?_, hcomm⟩
  exact (congrArg (pts _) (Category.assoc _ _ _)).trans (hnat f (c _ a))

end HodgeAtoms
